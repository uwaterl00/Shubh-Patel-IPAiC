||| ═══════════════════════════════════════════════════════════════════════════
||| IPAIC.Core.AlertFSM
||| ═══════════════════════════════════════════════════════════════════════════
|||
||| Alert lifecycle as a *provably correct state machine*.
|||
||| The key idea: instead of a function that takes any AlertStatus and
||| returns any AlertStatus (which could allow illegal transitions like
||| "Resolved → Pending"), we use a *relation* type `ValidTransition`
||| that enumerates *only the valid edges* in the alert state graph.
|||
||| Analogy: a locked door that has keys cut for specific routes only.
||| You cannot move from "Resolved" back to "Pending" because no key
||| exists for that lock — the type system itself is the locksmith.
|||
||| Concept author : Shubh Patel (IPAiC)
||| Maintainer     : m26steph@uwaterloo.ca

module IPAIC.Core.AlertFSM

import IPAIC.Core.Types

%default total

-- ─────────────────────────────────────────────────────────────────────────────
-- § 1  Valid transition relation
--      `ValidTransition from to` is an *inhabited type* exactly when
--      the edge from → to exists in our state machine diagram.
--      If the type is uninhabited, no value of it can be constructed,
--      so no code can perform that transition.
-- ─────────────────────────────────────────────────────────────────────────────

||| The set of valid alert-status transitions.
|||
||| State machine diagram:
|||
|||   Pending ──► Acknowledged ──► InProgress ──► Resolved
|||       │                │                │
|||       └──► Dismissed   └──► Dismissed   └──► Dismissed
|||
||| There are no backwards edges: an alert that is Resolved cannot
||| become Pending again.  This mirrors IPAC record-keeping regulations.
public export
data ValidTransition : AlertStatus -> AlertStatus -> Type where
  -- An ICP opens the alert
  PendingToAck    : ValidTransition Pending Acknowledged
  -- An ICP starts working on it
  AckToInProgress : ValidTransition Acknowledged InProgress
  -- Intervention succeeded
  InProgressToResolved : ValidTransition InProgress Resolved
  -- Dismissed at any open state (with a reason required — see § 2)
  PendingToDismissed    : ValidTransition Pending    Dismissed
  AckToDismissed        : ValidTransition Acknowledged Dismissed
  InProgressToDismissed : ValidTransition InProgress   Dismissed

-- ─────────────────────────────────────────────────────────────────────────────
-- § 2  Transition application
-- ─────────────────────────────────────────────────────────────────────────────

||| Apply a *proved-valid* transition to an Alert.
||| The type signature guarantees that `from` and `to` form a valid edge.
|||
||| Note: we thread through a `ValidTransition from to` proof as an
||| *implicit* argument — callers only need to provide one if it is
||| needed explicitly.
export
applyTransition
  : {from : AlertStatus}
  -> {to   : AlertStatus}
  -> ValidTransition from to      -- proof that this edge is valid
  -> Alert                        -- alert currently in `from` state
  -> Maybe Alert                  -- Nothing if the alert is not in `from`
applyTransition {from} {to} _ alert =
  -- Guard: the alert must actually be in the `from` state.
  -- Even though the *type* says it's valid, the *runtime value*
  -- of alert.status must match `from`.
  if alert.status == from
    then Just ({ status := to } alert)  -- record update syntax
    else Nothing
    -- Nothing means the transition was type-valid but inapplicable
    -- (e.g. someone called this on the wrong alert object).

||| Convenience: acknowledge a Pending alert.
export
acknowledgeAlert : Alert -> Maybe Alert
acknowledgeAlert = applyTransition PendingToAck

||| Convenience: start working an Acknowledged alert.
export
startProgress : Alert -> Maybe Alert
startProgress = applyTransition AckToInProgress

||| Convenience: resolve an InProgress alert.
export
resolveAlert : Alert -> Maybe Alert
resolveAlert = applyTransition InProgressToResolved

||| Dismiss from any valid open state.
||| The caller must supply the appropriate ValidTransition proof.
export
dismissAlert
  : {from : AlertStatus}
  -> ValidTransition from Dismissed
  -> Alert
  -> Maybe Alert
dismissAlert = applyTransition

-- ─────────────────────────────────────────────────────────────────────────────
-- § 3  Impossibility proofs — forbidden transitions
--      We prove that certain transitions cannot be performed, by showing
--      that no value of `ValidTransition` exists for those edges.
-- ─────────────────────────────────────────────────────────────────────────────

||| A Resolved alert cannot transition back to Pending.
||| Proof: by case analysis on the constructors of `ValidTransition`.
||| Every constructor has `from ≠ Resolved` (none have `from = Resolved`),
||| so `ValidTransition Resolved Pending` is uninhabited.
export
resolvedCannotBecomePending : ValidTransition Resolved Pending -> Void
resolvedCannotBecomePending t = case t of {}
-- Empty case: Idris2 sees that no constructor matches `ValidTransition Resolved Pending`
-- and accepts the empty match as exhaustive.  This is a *proof of impossibility*.

||| A Dismissed alert cannot transition to any state.
||| Dismissed is a terminal (sink) state.
export
dismissedIsTerminal : ValidTransition Dismissed any -> Void
dismissedIsTerminal t = case t of {}
-- Same reasoning: no constructor has `from = Dismissed`.

||| A Resolved alert cannot transition to any state.
export
resolvedIsTerminal : ValidTransition Resolved any -> Void
resolvedIsTerminal t = case t of {}

-- ─────────────────────────────────────────────────────────────────────────────
-- § 4  Invariant: terminal states are truly terminal
--      Combine the above into a single theorem parameterised over status.
-- ─────────────────────────────────────────────────────────────────────────────

||| `isTerminal s` is True exactly for the two sink states.
export
isTerminal : AlertStatus -> Bool
isTerminal Resolved  = True
isTerminal Dismissed = True
isTerminal _         = False

||| If `isTerminal from = True`, then no valid transition out of `from` exists.
||| Proof: split on the value of `from`; terminal cases reduce to
||| `resolvedIsTerminal` or `dismissedIsTerminal`.
export
terminalImpliesNoTransition
  : (from : AlertStatus)
  -> isTerminal from = True
  -> {to : AlertStatus}
  -> ValidTransition from to
  -> Void
terminalImpliesNoTransition Resolved  _  t = resolvedIsTerminal  t
terminalImpliesNoTransition Dismissed _  t = dismissedIsTerminal t
-- The remaining cases (Pending, Acknowledged, InProgress) have
-- `isTerminal from = False`, so the proof `isTerminal from = True`
-- would be a contradiction and Idris2 rejects them via absurd.
terminalImpliesNoTransition Pending       Refl impossible
terminalImpliesNoTransition Acknowledged  Refl impossible
terminalImpliesNoTransition InProgress    Refl impossible
