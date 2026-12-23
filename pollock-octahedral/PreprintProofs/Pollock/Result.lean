module

public import PreprintProofs.Pollock.Cover
public import PreprintProofs.Pollock.Bits

@[expose] public section


/-! Two implications for Pollock's conjecture with different, explicit hypotheses.
The optional file PollockFinite.lean discharges the finite premise of
the second and part of the four-term premise of the first. -/
namespace Pollock

/-- The nonnegative integers and exactly seven possibly zero indices. -/
def Statement : Prop :=
  ∀ N : ℕ, ∃ f : Fin 7 → ℕ, N = ∑ i, (2*(f i)^3 + f i)/3

theorem statement_iff : Statement ↔ ∀ N, Rep 7 N := Iff.rfl

theorem draft_prefix (four : Band 4 65285684 999999999999) : Band 7 0 endpoint :=
  Bits.finish (t:=707084) (u:=343278662) (v:=3672058468875)
    four (by decide) (by decide) (by decide)

theorem by_grid {H : ℤ} {choices : List Choice} (four : Band 4 65285684 999999999999)
    (grid : Grid H choices) (reg : ∀ q ∈ choices, q.row.B.Regular) : Statement := by
  apply statement_iff.mpr
  intro N
  rcases le_or_gt N endpoint with h | h
  · exact draft_prefix four _ (Nat.zero_le _) h
  · exact tail grid reg h

theorem oct_eq (n : ℕ) : Octahedral.octahedral n = oct n :=
  Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    ((Octahedral.oct_scale n).trans (three_oct n).symm)

/-- Alternative arithmetic tail from Chen's independent covering problem.
Its hypotheses concern 95 forms and a bounded grid specific to that paper. -/
theorem by_chen (small : Band 7 0 8286989108196812066915704)
    (reg : Octahedral.JonesPall) (cover : Octahedral.H3) : Statement := by
  apply statement_iff.mpr
  intro n
  by_cases h : n ≤ 8286989108196812066915704
  · exact small n (Nat.zero_le _) h
  obtain ⟨f,_,he⟩ := Octahedral.large_pos (Octahedral.regular_input reg) cover n (by omega)
  exact ⟨f,by simpa only [oct_eq] using he⟩

end Pollock
