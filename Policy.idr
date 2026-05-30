||| ═══════════════════════════════════════════════════════════════════════════
||| IPAIC.Core.Policy
||| ═══════════════════════════════════════════════════════════════════════════
|||
||| The IPAC policy engine.  Every pathogen in the Pathogen enum maps to
||| exactly one PolicyRule.  We prove this *at the type level*: the
||| function `lookupPolicy` returns `PolicyRule` (not `Maybe PolicyRule`),
||| because exhaustiveness of the case match is checked by the compiler.
|||
||| Analogy: a complete filing cabinet where every labelled folder has a
||| document inside — the filing system itself guarantees nothing is missing.
|||
||| Concept author : Shubh Patel (IPAiC)
||| Maintainer     : m26steph@uwaterloo.ca

module IPAIC.Core.Policy

import IPAIC.Core.Types
import Data.List

%default total

-- ─────────────────────────────────────────────────────────────────────────────
-- § 1  The Policy Table
--      One PolicyRule per Pathogen constructor.
--      If you add a new Pathogen and forget to add a rule here,
--      the compiler will refuse to compile (incomplete pattern match).
-- ─────────────────────────────────────────────────────────────────────────────

||| Look up the IPAC policy for a given pathogen.
||| This is a *total* function — every Pathogen has a rule.
||| No `Maybe`, no runtime "not found" errors.
|||
||| The rules encode IPAC Canada / PIDAC guidelines (simplified for
||| demonstration purposes — always defer to your institution's policy).
export
lookupPolicy : Pathogen -> PolicyRule
lookupPolicy MRSA =
  -- MRSA: contact precautions + dedicated equipment.
  -- Clearance requires 3 negative swabs (nares, axilla, groin) taken
  -- 48 h apart.  Think of each negative swab as one rung climbed down
  -- a ladder back to standard precautions.
  MkPolicyRule
    { rulePathogen      = MRSA
    , requiredIsolation = ContactPrecautions
    , routes            = [Contact]
    , clearanceCultures = 3
    , notes             = "Screen close contacts. Dedicated BP cuff/stethoscope. "
                       ++ "Chlorhexidine bathing daily."
    }

lookupPolicy VRE =
  -- VRE: contact precautions; hard to eradicate from environment.
  -- Clearance: 3 negative rectal swabs at least 1 week apart.
  MkPolicyRule
    { rulePathogen      = VRE
    , requiredIsolation = ContactPrecautions
    , routes            = [Contact, Fecal]
    , clearanceCultures = 3
    , notes             = "Enhanced environmental cleaning. "
                       ++ "Avoid shared commodes."
    }

lookupPolicy CDiff =
  -- C. diff: contact + enteric precautions.
  -- SOAP AND WATER (not alcohol gel) for hand hygiene — spores survive alcohol.
  -- Zero clearance cultures needed; resolution = 48 h of formed stools.
  MkPolicyRule
    { rulePathogen      = CDiff
    , requiredIsolation = ContactPrecautions
    , routes            = [Contact, Fecal]
    , clearanceCultures = 0   -- clinical, not culture-based clearance
    , notes             = "SOAP AND WATER hand hygiene only — alcohol ineffective. "
                       ++ "Dedicated toilet. Bleach-based environmental cleaning."
    }

lookupPolicy CRE =
  -- CRE: contact precautions; highest AMR concern.
  -- Notify Public Health immediately on confirmation.
  -- Clearance: 3 negative rectal swabs 1 week apart.
  MkPolicyRule
    { rulePathogen      = CRE
    , requiredIsolation = ContactPrecautions
    , routes            = [Contact, Fecal]
    , clearanceCultures = 3
    , notes             = "MANDATORY public health notification. "
                       ++ "Enhanced environmental cleaning. Screen unit contacts."
    }

lookupPolicy Norovirus =
  -- Norovirus: contact + enteric; highly contagious.
  -- Cohort cases if single rooms unavailable.
  MkPolicyRule
    { rulePathogen      = Norovirus
    , requiredIsolation = ContactPrecautions
    , routes            = [Contact, Fecal, Droplet]
    , clearanceCultures = 0   -- 48 h symptom-free clearance
    , notes             = "Exclude symptomatic staff. "
                       ++ "Cohort patients if possible. Enhanced cleaning."
    }

lookupPolicy Influenza =
  -- Influenza: droplet + contact precautions.
  -- N95 required for aerosol-generating procedures (intubation, bronchoscopy).
  MkPolicyRule
    { rulePathogen      = Influenza
    , requiredIsolation = DropletPrecautions
    , routes            = [Droplet, Contact]
    , clearanceCultures = 0   -- 5 days from symptom onset or 24h afebrile
    , notes             = "N95 for AGPs. Antiviral prophylaxis per pharmacy protocol."
    }

lookupPolicy COVID19 =
  -- COVID-19: airborne precautions (aerosol-transmissible).
  -- Negative-pressure room where available.
  MkPolicyRule
    { rulePathogen      = COVID19
    , requiredIsolation = AirbornePrecautions
    , routes            = [Airborne, Droplet, Contact]
    , clearanceCultures = 0  -- 10 days from symptom onset per current guidance
    , notes             = "Negative-pressure room. N95 fit-tested. "
                       ++ "Eye protection mandatory."
    }

lookupPolicy ESBL =
  -- ESBL: contact precautions; lower transmission risk than CRE.
  MkPolicyRule
    { rulePathogen      = ESBL
    , requiredIsolation = ContactPrecautions
    , routes            = [Contact, Fecal]
    , clearanceCultures = 2
    , notes             = "Antibiotic stewardship review recommended."
    }

lookupPolicy UnknownPathogen =
  -- Unknown: default to contact precautions until identified.
  -- Like treating a mystery package as hazardous until confirmed safe.
  MkPolicyRule
    { rulePathogen      = UnknownPathogen
    , requiredIsolation = ContactPrecautions
    , routes            = [Contact]
    , clearanceCultures = 0
    , notes             = "Escalate to senior ICP. Await lab identification."
    }

-- ─────────────────────────────────────────────────────────────────────────────
-- § 2  Derived policy queries
-- ─────────────────────────────────────────────────────────────────────────────

||| Does the policy for this pathogen require airborne precautions?
||| Pure predicate — no IO, terminates immediately.
export
requiresAirborne : Pathogen -> Bool
requiresAirborne p =
  -- Retrieve the rule (guaranteed to exist) then check isolation level.
  let rule = lookupPolicy p  -- total: always returns a rule
  in rule.requiredIsolation == AirbornePrecautions
  || rule.requiredIsolation == StrictIsolation

||| Does the policy require a public-health notification?
||| Currently: CRE always requires it.
export
requiresPublicHealthNotification : Pathogen -> Bool
requiresPublicHealthNotification CRE = True
requiresPublicHealthNotification _   = False

||| The highest isolation level required across a *list* of pathogens.
||| Analogy: if you have three threats in one room, you use the
||| precautions that contain all of them.
||| Totality: `foldr` on a finite List is structurally recursive.
export
maxIsolationFor : List Pathogen -> IsolationLevel
maxIsolationFor pathogens =
  -- Start at NoIsolation and fold upward.
  foldr higher NoIsolation pathogens
  where
    -- `higher a b` returns whichever of a, b is more restrictive.
    higher : Pathogen -> IsolationLevel -> IsolationLevel
    higher p current =
      let required = (lookupPolicy p).requiredIsolation
      in if isolationOrd required > isolationOrd current
           then required
           else current

-- ─────────────────────────────────────────────────────────────────────────────
-- § 3  Completeness theorem
--      We prove that `lookupPolicy` truly covers every Pathogen.
--      This is a *compile-time* guarantee, not a unit test.
--
--      Analogy: a building inspector signing off that every room has
--      a fire extinguisher — the sign-off is the proof.
-- ─────────────────────────────────────────────────────────────────────────────

||| For any pathogen p, the rule returned by lookupPolicy has the same
||| pathogen as its rulePathogen.  I.e. the table is self-consistent.
||| Proof: by cases.  Every branch is structurally checked by the totality
||| checker.  No `believe_me` anywhere.
export
lookupPolicyConsistent : (p : Pathogen) -> (lookupPolicy p).rulePathogen = p
lookupPolicyConsistent MRSA           = Refl  -- MkPolicyRule { rulePathogen = MRSA, ... }.rulePathogen reduces to MRSA
lookupPolicyConsistent VRE            = Refl
lookupPolicyConsistent CDiff          = Refl
lookupPolicyConsistent CRE            = Refl
lookupPolicyConsistent Norovirus      = Refl
lookupPolicyConsistent Influenza      = Refl
lookupPolicyConsistent COVID19        = Refl
lookupPolicyConsistent ESBL           = Refl
lookupPolicyConsistent UnknownPathogen = Refl
-- Each `Refl` succeeds because both sides of `=` reduce to the same value
-- under Idris2's definitional equality — no proof steps needed.

||| For every pathogen, the policy's required isolation is at least
||| ContactPrecautions (we never recommend *no* isolation for a flagged org).
|||
||| Proof: check all 9 cases. Each reduces to `True` by computation.
export
policyAlwaysIsolates : (p : Pathogen)
  -> atLeastAsRestrictive (lookupPolicy p).requiredIsolation ContactPrecautions = True
policyAlwaysIsolates MRSA            = Refl  -- isolationOrd ContactPrecautions = 1 <= 1
policyAlwaysIsolates VRE             = Refl
policyAlwaysIsolates CDiff           = Refl
policyAlwaysIsolates CRE             = Refl
policyAlwaysIsolates Norovirus       = Refl
policyAlwaysIsolates Influenza       = Refl  -- DropletPrecautions ord=2 >= 1
policyAlwaysIsolates COVID19         = Refl  -- AirbornePrecautions ord=3 >= 1
policyAlwaysIsolates ESBL            = Refl
policyAlwaysIsolates UnknownPathogen = Refl
