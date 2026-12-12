import Lean

/-- States are represented by predicates over the type of configurations. -/
abbrev State (α : Type) := α → Prop

/-- The symmetric difference of two states. -/
def symmetricDelta {α : Type} (S E : State α) : State α :=
  fun x => (S x ∧ ¬ E x) ∨ (E x ∧ ¬ S x)

/-- Two states drift away when their modification times are strictly ordered. -/
def driftsAway {α : Type} (mtime : State α → Nat) (S E : State α) : Prop :=
  mtime S < mtime E ∨ mtime E < mtime S

theorem symmetricDelta_nonempty_iff_ne {α : Type} {S E : State α} :
    (∃ x, symmetricDelta S E x) ↔ S ≠ E := by
  classical
  constructor
  · rintro ⟨x, hx⟩ hSE
    subst E
    rcases hx with ⟨hxS, hxNotS⟩ | ⟨hxS, hxNotS⟩
    · exact hxNotS hxS
    · exact hxNotS hxS
  · intro hSE
    classical
    by_cases hDelta : ∃ x, symmetricDelta S E x
    · exact hDelta
    · have hEq : S = E := by
        funext x
        apply propext
        constructor
        · intro hxS
          by_cases hxE : E x
          · exact hxE
          · exact False.elim (hDelta ⟨x, Or.inl ⟨hxS, hxE⟩⟩)
        · intro hxE
          by_cases hxS : S x
          · exact hxS
          · exact False.elim (hDelta ⟨x, Or.inr ⟨hxE, hxS⟩⟩)
      exact False.elim (hSE hEq)

/--
A symmetric delta implies drift only when distinct states have distinct mtimes.
The paper's definitions do not provide this additional property.
-/
theorem theorem_3_7
    {α : Type} (S E : State α) (mtime : State α → Nat)
    (mtime_injective : Function.Injective mtime)
    (delta_nonempty : ∃ x, symmetricDelta S E x) :
    driftsAway mtime S E := by
  have states_ne : S ≠ E := symmetricDelta_nonempty_iff_ne.mp delta_nonempty
  have times_ne : mtime S ≠ mtime E := by
    intro times_eq
    exact states_ne (mtime_injective times_eq)
  exact Nat.lt_or_gt_of_ne times_ne

private def unchangedMtime (_ : State Nat) : Nat := 0
private def changedState : State Nat := fun x => x = 0
private def unchangedState : State Nat := fun _ => False

theorem theorem_3_7_counterexample :
    (∃ x, symmetricDelta changedState unchangedState x) ∧
      ¬ driftsAway unchangedMtime changedState unchangedState := by
  constructor
  · exact ⟨0, by simp [symmetricDelta, changedState, unchangedState]⟩
  · simp [driftsAway, unchangedMtime]

theorem theorem_3_7_as_written_is_false :
    ¬ ∀ (S E : State Nat) (mtime : State Nat → Nat),
      (∃ x, symmetricDelta S E x) → driftsAway mtime S E := by
  intro h
  exact theorem_3_7_counterexample.2
    (h changedState unchangedState unchangedMtime theorem_3_7_counterexample.1)
