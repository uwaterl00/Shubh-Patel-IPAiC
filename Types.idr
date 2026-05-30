||| ═══════════════════════════════════════════════════════════════════════════
||| IPAIC.Core.Types
||| ═══════════════════════════════════════════════════════════════════════════
|||
||| Domain types for the Infection Prevention and AI Control system.
||| Every type is designed so that *illegal states are unrepresentable* —
||| like a physical lab where a sample cannot simultaneously be marked
||| "positive" and "no culture taken".
|||
||| Concept author : Shubh Patel (IPAiC)
||| Maintainer     : m26steph@uwaterloo.ca
||| %default total is set globally: the compiler checks every function
||| terminates and covers every case.

module IPAIC.Core.Types

import Data.List
import Data.List.Elem    -- membership proofs
import Data.Vect         -- fixed-size vectors for bounded collections
import Data.String
import Decidable.Equality

%default total   -- Every definition in this file must be total.

-- ─────────────────────────────────────────────────────────────────────────────
-- § 1  Primitive identifiers
--      Think of these like hospital wristbands: each patient gets one,
--      and two wristbands with the same number identify the same patient.
-- ─────────────────────────────────────────────────────────────────────────────

||| A patient identifier — wraps a String but is a distinct type so
||| we cannot accidentally compare a patient ID to a room number.
public export
record PatientId where
  constructor MkPatientId
  -- The underlying string, kept private so callers must use the
  -- smart constructor below.
  unPatientId : String

||| Two PatientIds are equal iff their underlying strings are equal.
export
Eq PatientId where
  (==) (MkPatientId a) (MkPatientId b) = a == b

export
Show PatientId where
  show (MkPatientId s) = "PatientId(" ++ s ++ ")"

||| DecidableEquality lets us write proofs that reason about whether
||| two patient IDs are the same — used in the surveillance map later.
export
DecEq PatientId where
  decEq (MkPatientId a) (MkPatientId b) =
    -- cong : if a = b then f(a) = f(b).  We use it to lift String DecEq.
    case decEq a b of
      Yes prf  => Yes (cong MkPatientId prf)
      No  neq  => No  (\eq => neq (cong unPatientId eq))

-- ─────────────────────────────────────────────────────────────────────────────
-- § 2  Pathogen — the "what infection are we dealing with?"
--      Represented as a *closed* enumeration so the compiler can tell us
--      if we forget a case (like a checklist that highlights missed boxes).
-- ─────────────────────────────────────────────────────────────────────────────

||| Every pathogen the system can reason about.
||| Being a closed enum means pattern matches are exhaustively checked.
public export
data Pathogen
  = MRSA          -- Methicillin-resistant Staphylococcus aureus
  | VRE           -- Vancomycin-resistant Enterococcus
  | CDiff         -- Clostridioides difficile
  | CRE           -- Carbapenem-resistant Enterobacteriaceae
  | Norovirus     -- Norovirus (gastroenteritis outbreak)
  | Influenza     -- Seasonal / pandemic influenza
  | COVID19       -- SARS-CoV-2
  | ESBL          -- Extended-spectrum beta-lactamase producers
  | UnknownPathogen -- Pending lab identification

export
Eq Pathogen where
  (==) MRSA           MRSA           = True
  (==) VRE            VRE            = True
  (==) CDiff          CDiff          = True
  (==) CRE            CRE            = True
  (==) Norovirus      Norovirus      = True
  (==) Influenza      Influenza      = True
  (==) COVID19        COVID19        = True
  (==) ESBL           ESBL           = True
  (==) UnknownPathogen UnknownPathogen = True
  (==) _              _              = False

export
Show Pathogen where
  show MRSA           = "MRSA"
  show VRE            = "VRE"
  show CDiff          = "C. difficile"
  show CRE            = "CRE"
  show Norovirus      = "Norovirus"
  show Influenza      = "Influenza"
  show COVID19        = "COVID-19"
  show ESBL           = "ESBL"
  show UnknownPathogen = "Unknown Pathogen"

-- ─────────────────────────────────────────────────────────────────────────────
-- § 3  IsolationLevel — the "how much do we contain this?"
--      Ordered by increasing restrictiveness.  We give it a natural ordering
--      so we can prove "upgrading isolation is always safe".
-- ─────────────────────────────────────────────────────────────────────────────

||| Isolation levels, from least to most restrictive.
||| Like concentric security fences: each level adds more barriers.
public export
data IsolationLevel
  = NoIsolation        -- Standard precautions only
  | ContactPrecautions -- Gloves + gown; dedicated equipment
  | DropletPrecautions -- Plus surgical mask within 1 m
  | AirbornePrecautions -- Negative-pressure room, N95 respirator
  | StrictIsolation     -- Full PPE + anteroom + dedicated team

export
Eq IsolationLevel where
  (==) NoIsolation         NoIsolation         = True
  (==) ContactPrecautions  ContactPrecautions  = True
  (==) DropletPrecautions  DropletPrecautions  = True
  (==) AirbornePrecautions AirbornePrecautions = True
  (==) StrictIsolation     StrictIsolation     = True
  (==) _                   _                   = False

export
Show IsolationLevel where
  show NoIsolation         = "No Isolation"
  show ContactPrecautions  = "Contact Precautions"
  show DropletPrecautions  = "Droplet Precautions"
  show AirbornePrecautions = "Airborne Precautions"
  show StrictIsolation     = "Strict Isolation"

||| Natural order on IsolationLevel (NoIsolation = 0, Strict = 4).
||| We encode it as a Nat so we can use Nat's ordering proofs.
export
isolationOrd : IsolationLevel -> Nat
isolationOrd NoIsolation         = 0
isolationOrd ContactPrecautions  = 1
isolationOrd DropletPrecautions  = 2
isolationOrd AirbornePrecautions = 3
isolationOrd StrictIsolation     = 4

||| "a is at least as restrictive as b" — a safe predicate.
||| Analogy: "room A's containment is at least as good as room B's".
public export
atLeastAsRestrictive : IsolationLevel -> IsolationLevel -> Bool
atLeastAsRestrictive a b = isolationOrd b `lte` isolationOrd a
  -- lte : Nat -> Nat -> Bool (standard library)

-- ─────────────────────────────────────────────────────────────────────────────
-- § 4  TransmissionRoute
-- ─────────────────────────────────────────────────────────────────────────────

||| How a pathogen spreads.  A pathogen can spread via multiple routes;
||| we represent the *set* of routes as a List (deduplication not needed
||| for correctness here).
public export
data TransmissionRoute
  = Contact   -- Touch / fomite
  | Droplet   -- Large respiratory droplets (< 1–2 m)
  | Airborne  -- Aerosol (persists in air)
  | Fecal     -- Faecal-oral (C. diff, Norovirus)
  | Vector    -- Insect / arthropod vector (not currently used)

export
Eq TransmissionRoute where
  (==) Contact  Contact  = True
  (==) Droplet  Droplet  = True
  (==) Airborne Airborne = True
  (==) Fecal    Fecal    = True
  (==) Vector   Vector   = True
  (==) _        _        = False

export
Show TransmissionRoute where
  show Contact  = "Contact"
  show Droplet  = "Droplet"
  show Airborne = "Airborne"
  show Fecal    = "Fecal-oral"
  show Vector   = "Vector"

-- ─────────────────────────────────────────────────────────────────────────────
-- § 5  RiskScore — a bounded natural number [0, 100]
--      We carry the proof so that the score cannot exceed 100 by
--      construction.  Like a thermometer that physically can't read above
--      100°C.
-- ─────────────────────────────────────────────────────────────────────────────

||| A risk score between 0 and 100 inclusive.
||| The proof `bounded` witnesses that `score <= 100`.
public export
record RiskScore where
  constructor MkRiskScore
  score   : Nat
  bounded : score `LTE` 100

||| Smart constructor — clamps to [0, 100].
||| Totality: both branches of `isLTE` are handled.
export
mkRiskScore : Nat -> RiskScore
mkRiskScore n =
  -- isLTE checks whether n <= 100 and returns a proof either way.
  case isLTE n 100 of
    Yes prf => MkRiskScore n prf          -- n is fine as-is
    No  _   => MkRiskScore 100 (lteRefl) -- clamp to 100

export
Eq RiskScore where
  (==) (MkRiskScore a _) (MkRiskScore b _) = a == b

export
Show RiskScore where
  show (MkRiskScore s _) = show s ++ "/100"

||| Add two risk scores, saturating at 100.
||| Analogy: adding weights to a scale that maxes out at 100 kg.
export
addRiskScore : RiskScore -> RiskScore -> RiskScore
addRiskScore (MkRiskScore a _) (MkRiskScore b _) = mkRiskScore (a + b)

-- ─────────────────────────────────────────────────────────────────────────────
-- § 6  Patient — the central domain object
-- ─────────────────────────────────────────────────────────────────────────────

||| A patient under surveillance.
||| We do not store PII beyond what is needed for clinical decision-making;
||| the ID is a pseudonymous hospital number.
public export
record Patient where
  constructor MkPatient
  patientId      : PatientId
  roomNumber     : String
  -- Suspected or confirmed pathogens (may be empty = no infection flags)
  suspectedOrgs  : List Pathogen
  -- Current isolation level in place
  currentIsolation : IsolationLevel
  -- Number of days in current isolation (used for de-escalation logic)
  daysInIsolation : Nat
  -- Whether the patient has been flagged for outbreak investigation
  outbreakFlag   : Bool

export
Show Patient where
  show p = "Patient " ++ show p.patientId
        ++ " Room:" ++ p.roomNumber
        ++ " Orgs:" ++ show (map show p.suspectedOrgs)
        ++ " Isolation:" ++ show p.currentIsolation

-- ─────────────────────────────────────────────────────────────────────────────
-- § 7  Alert — something the ICP needs to act on
--      Modelled as a state machine; transitions are proved safe separately.
-- ─────────────────────────────────────────────────────────────────────────────

||| Severity of an alert — affects routing and SLA.
public export
data AlertSeverity
  = Low      -- Informational; review within 24 h
  | Medium   -- Action within 4 h
  | High     -- Immediate response required
  | Critical -- Escalate to CMO; potential outbreak

export
Eq AlertSeverity where
  (==) Low      Low      = True
  (==) Medium   Medium   = True
  (==) High     High     = True
  (==) Critical Critical = True
  (==) _        _        = False

export
Show AlertSeverity where
  show Low      = "LOW"
  show Medium   = "MEDIUM"
  show High     = "HIGH"
  show Critical = "CRITICAL"

||| Alert lifecycle state.
public export
data AlertStatus
  = Pending       -- Generated, not yet acknowledged
  | Acknowledged  -- ICP has seen it
  | InProgress    -- Intervention under way
  | Resolved      -- Closed with outcome
  | Dismissed     -- Closed without action (with reason)

export
Eq AlertStatus where
  (==) Pending       Pending       = True
  (==) Acknowledged  Acknowledged  = True
  (==) InProgress    InProgress    = True
  (==) Resolved      Resolved      = True
  (==) Dismissed     Dismissed     = True
  (==) _             _             = False

export
Show AlertStatus where
  show Pending       = "PENDING"
  show Acknowledged  = "ACKNOWLEDGED"
  show InProgress    = "IN_PROGRESS"
  show Resolved      = "RESOLVED"
  show Dismissed     = "DISMISSED"

||| An IPAC alert generated by the surveillance engine.
public export
record Alert where
  constructor MkAlert
  alertId   : String          -- UUID-style identifier
  patient   : PatientId       -- Which patient triggered this
  pathogen  : Pathogen        -- Which organism
  severity  : AlertSeverity
  status    : AlertStatus
  -- The reason text is never empty — an alert without a reason is useless.
  -- We carry a NonEmpty proof on the character list.
  reasonText : String
  reasonNonEmpty : NonEmpty (unpack reasonText)
  -- Recommended isolation level from the policy engine
  recommendedIsolation : IsolationLevel
  -- AI-generated summary (may be empty before LLM responds)
  aiSummary : Maybe String

||| Smart constructor for Alert — ensures reasonText is non-empty.
export
mkAlert
  : (alertId : String)
  -> (patient : PatientId)
  -> (pathogen : Pathogen)
  -> (severity : AlertSeverity)
  -> (reasonText : String)
  -> (recommended : IsolationLevel)
  -> Maybe Alert
mkAlert aid pid path sev reason rec =
  -- Pattern-match on the character list to extract the NonEmpty proof.
  case unpack reason of
    []         => Nothing  -- empty reason → no alert (garbage-in prevention)
    (c :: cs)  =>
      Just $ MkAlert
        { alertId             = aid
        , patient             = pid
        , pathogen            = path
        , severity            = sev
        , status              = Pending
        , reasonText          = reason
        , reasonNonEmpty      = IsNonEmpty
        , recommendedIsolation = rec
        , aiSummary           = Nothing
        }

-- ─────────────────────────────────────────────────────────────────────────────
-- § 8  PolicyRule — what the ICP manual says to do for a given pathogen
-- ─────────────────────────────────────────────────────────────────────────────

||| A single IPAC policy rule, equivalent to one entry in the hospital's
||| "Organism-Based Isolation Precautions" table.
public export
record PolicyRule where
  constructor MkPolicyRule
  rulePathogen      : Pathogen
  requiredIsolation : IsolationLevel
  routes            : List TransmissionRoute
  -- Minimum number of *negative* cultures needed before de-escalating.
  -- Zero means no culture clearance required.
  clearanceCultures : Nat
  -- Free-text notes for the ICP (may be empty).
  notes             : String

export
Show PolicyRule where
  show r = show r.rulePathogen ++ " → " ++ show r.requiredIsolation

-- ─────────────────────────────────────────────────────────────────────────────
-- § 9  SurveillanceFlag — one row from the EMR flag feed
-- ─────────────────────────────────────────────────────────────────────────────

||| A flag raised by the EMR or manual entry indicating a patient may
||| have a notifiable organism.  Like a sticky note on a patient's door.
public export
record SurveillanceFlag where
  constructor MkSurveillanceFlag
  flagPatient  : PatientId
  flagPathogen : Pathogen
  -- True = lab-confirmed; False = clinical suspicion
  labConfirmed : Bool
  -- Source of the flag (EMR system name, lab system, manual)
  source       : String

export
Show SurveillanceFlag where
  show f = "Flag[" ++ show f.flagPatient ++ " " ++ show f.flagPathogen
        ++ (if f.labConfirmed then " CONFIRMED" else " SUSPECTED") ++ "]"
