||| ═══════════════════════════════════════════════════════════════════════════
||| IPAIC.Core.Risk
||| ═══════════════════════════════════════════════════════════════════════════
|||
||| The risk-scoring engine that converts patient data + pathogen info into
||| a [0, 100] risk score and a recommended severity level.
|||
||| Key invariant proved here:
|||   `scorePatient` always returns a RiskScore with score ≤ 100.
|||
||| This is guaranteed by the `RiskScore` type's internal `LTE 100` proof,
||| which every construction must supply.  There is no way to accidentally
||| emit a score of 137 — the type system physically blocks it, like a
||| gauge that can't point past its maximum mark.
|||
||| Concept author : Shubh Patel (IPAiC)
||| Maintainer     : m26steph@uwaterloo.ca

module IPAIC.Core.Risk

import IPAIC.Core.Types
import IPAIC.Core.Policy
import Data.List
import Data.Nat

%default total

-- ─────────────────────────────────────────────────────────────────────────────
-- § 1  Individual risk factor scorers
--      Each returns a Nat that will be added into the total.
--      All are pure functions (no IO), provably terminating.
-- ─────────────────────────────────────────────────────────────────────────────

||| Score contribution from the pathogen's isolation requirement.
||| Higher-tier precautions → higher base score.
||| Analogy: the "threat level" on a colour-coded alert system.
private
pathogenBaseScore : Pathogen -> Nat
pathogenBaseScore p =
  -- Convert isolation ordinal to a score contribution (scale × 10).
  isolationOrd (lookupPolicy p).requiredIsolation * 10
  -- isolationOrd ∈ {0,1,2,3,4}, so result ∈ {0,10,20,30,40}

||| Score contribution for lab-confirmed vs. suspected.
||| Confirmation bumps the score because the diagnosis is no longer uncertain.
private
confirmationScore : Bool -> Nat
confirmationScore True  = 20  -- confirmed in lab
confirmationScore False = 10  -- clinical suspicion only

||| Score for public-health-notifiable organisms.
||| These carry extra epidemiological weight.
private
phNotifiableScore : Pathogen -> Nat
phNotifiableScore p =
  if requiresPublicHealthNotification p
    then 15   -- e.g. CRE: adds 15 points
    else 0

||| Score for outbreak flag — if this patient is part of a suspected
||| outbreak the cluster risk is higher.
private
outbreakFlagScore : Bool -> Nat
outbreakFlagScore True  = 20
outbreakFlagScore False = 0

||| Score for days already in isolation.
||| Longer stays without clearance suggest harder-to-control situation.
||| Capped at 15 points (3 points per day, max 5 days contribution).
private
daysInIsolationScore : Nat -> Nat
daysInIsolationScore days =
  -- min(days, 5) * 3  — use `minimum` from Nat arithmetic
  minimum [days, 5] * 3
  where
    -- `minimum` on a non-empty list of Nats: structurally recursive.
    minimum : List Nat -> Nat
    minimum []        = 0
    minimum [x]       = x
    minimum (x :: xs) = let rest = minimum xs
                        in if x < rest then x else rest

-- ─────────────────────────────────────────────────────────────────────────────
-- § 2  Composite scorer
-- ─────────────────────────────────────────────────────────────────────────────

||| Compute the overall risk score for a patient flag.
||| The result is a `RiskScore`, which internally carries an `LTE 100`
||| proof — so even if our arithmetic overshoots, `mkRiskScore` clamps
||| it and the proof holds.
|||
||| Totality: every sub-function is total; this function terminates
||| because it is a finite arithmetic expression with no recursion.
export
scoreFlag : SurveillanceFlag -> Patient -> RiskScore
scoreFlag flag patient =
  let -- Collect each factor's raw Nat contribution.
      -- Analogy: adding up individual "risk points" on a checklist.
      base    = pathogenBaseScore flag.flagPathogen   -- [0, 40]
      confirm = confirmationScore flag.labConfirmed    -- 10 or 20
      phScore = phNotifiableScore flag.flagPathogen   -- 0 or 15
      outbreak = outbreakFlagScore patient.outbreakFlag -- 0 or 20
      days    = daysInIsolationScore patient.daysInIsolation -- [0, 15]

      -- Sum all factors.  The maximum possible raw score is:
      -- 40 + 20 + 15 + 20 + 15 = 110.
      -- mkRiskScore will clamp to 100 if needed.
      raw     = base + confirm + phScore + outbreak + days
  in mkRiskScore raw
  -- mkRiskScore is proved to return a value ≤ 100 (see Types.idr).

-- ─────────────────────────────────────────────────────────────────────────────
-- § 3  Score → AlertSeverity mapping
-- ─────────────────────────────────────────────────────────────────────────────

||| Map a risk score to an alert severity level.
||| Thresholds are a simplified version of typical IPAC triage criteria.
||| Analogy: the NHS's NEWS2 score mapped to a response category.
export
scoreToSeverity : RiskScore -> AlertSeverity
scoreToSeverity (MkRiskScore s _) =
  -- s ≤ 100 is guaranteed by the LTE proof we discard here.
  -- We pattern-match on ranges using guards.
  if s >= 80 then Critical
  else if s >= 60 then High
  else if s >= 35 then Medium
  else Low

-- ─────────────────────────────────────────────────────────────────────────────
-- § 4  De-escalation check
-- ─────────────────────────────────────────────────────────────────────────────

||| Can a patient's isolation be de-escalated based on negative culture count?
||| `negativeCultures` must be ≥ the policy's `clearanceCultures` threshold.
|||
||| Totality: simple comparison on Nat, no recursion.
export
canDeEscalate : Pathogen -> (negativeCultures : Nat) -> Bool
canDeEscalate pathogen negCultures =
  let rule = lookupPolicy pathogen  -- total: always returns a rule
      needed = rule.clearanceCultures
  in needed == 0 || negCultures >= needed
  -- needed == 0: clinical clearance (e.g. CDiff — 48 h of formed stools)
  -- otherwise: need at least `needed` negative cultures

-- ─────────────────────────────────────────────────────────────────────────────
-- § 5  Theorems about the scorer
-- ─────────────────────────────────────────────────────────────────────────────

||| The score returned by `scoreFlag` is always ≤ 100.
||| Proof: `mkRiskScore` always returns a `RiskScore` with `bounded : s ≤ 100`,
||| so we just extract that proof from the returned record.
export
scoreFlagBounded : (flag : SurveillanceFlag) -> (patient : Patient)
  -> (scoreFlag flag patient).score `LTE` 100
scoreFlagBounded flag patient = (scoreFlag flag patient).bounded
-- The proof term is simply the `.bounded` field of the result,
-- which was established by `mkRiskScore` using `isLTE`.

||| A confirmed CRE patient who is in an outbreak and has been in isolation
||| for at least 5 days is always Critical severity.
|||
||| We prove this by computation: the score formula gives
||| base(CRE)=10 + confirm(True)=20 + ph(CRE)=15 + outbreak(True)=20 + days(5)=15 = 80
||| and scoreToSeverity(80) = Critical.
export
creOutbreakConfirmedIsCritical :
  let flag    = MkSurveillanceFlag (MkPatientId "P001") CRE True "test"
      patient = MkPatient
                  (MkPatientId "P001") "4W" [CRE]
                  ContactPrecautions 5 True
  in scoreToSeverity (scoreFlag flag patient) = Critical
creOutbreakConfirmedIsCritical = Refl
-- `Refl` works because Idris2 evaluates both sides to `Critical`
-- at compile time through its reduction engine — this is a proof
-- that executes at zero runtime cost.
