module

public import NilpotentLoops.TowerSliceWork

/-! A zero rank count can usually be certified by one contradictory row.
For the remaining inputs, certify the packed elimination count. -/

@[expose] public section

namespace NilpotentLoops.Tower

open Affine

inductive RankClaim
  | impossible (row : Nat)
  | evaluate (count : Nat)
  deriving DecidableEq,Repr

def RankClaim.result : RankClaim → Nat
  | .impossible _ => 0
  | .evaluate value => value

def RankClaim.verify (n : Nat) {m : Nat} (low : List (Form n)) (events : List (List (Form n)))
    (cycles : List (List (ShiftAtom m))) (t : Vector Bit (m+1)) : RankClaim → Bool
  | .impossible i =>
    (cycles[i]?.map (fun as => atomForm (n := n) as (fun j => t[j]))) == some (0,1)
  | .evaluate value => sliceRank n low events cycles t == value

theorem RankClaim.sound (n : Nat) {m : Nat} (low : List (Form n)) (events : List (List (Form n)))
    (cycles : List (List (ShiftAtom m))) (t : Vector Bit (m+1)) (c : RankClaim)
    (h : c.verify n low events cycles t = true) : sliceRank n low events cycles t = c.result := by
  cases c with
  | evaluate v => exact beq_iff_eq.mp h
  | impossible i =>
    change (cycles[i]?.map (fun as => atomForm (n := n) as (fun j => t[j]))) == some (0,1) at h
    obtain ⟨as,ha,hf⟩ := Option.map_eq_some_iff.mp (beq_iff_eq.mp h)
    have hmem : (0,1) ∈ cycles.map (fun as => atomForm (n := n) as (fun j => t[j])) :=
      List.mem_map.mpr ⟨as,List.mem_of_getElem? ha,hf⟩
    unfold sliceRank RankClaim.result
    rw [countAvoiding_eq_card]
    have : IsEmpty {x : Fin n → Bit //
        Satisfies x (low ++ cycles.map (fun as => atomForm (n := n) as (fun j => t[j]))) ∧ Avoids x events} :=
      ⟨fun f => by
        have hf := f.2.1 (0,1) (List.mem_append_right low hmem)
        rw [Form.eval_constant] at hf
        exact (by decide : (1 : Bit) ≠ 0) hf⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

def rankClaimsCheck (n : Nat) {m : Nat} (low : List (Form n)) (events : List (List (Form n)))
    (cycles : List (List (ShiftAtom m))) (rows : List (Vector Bit (m+1) × RankClaim)) : Bool :=
  rows.all (fun (t,c) => c.verify n low events cycles t)

theorem rankClaimsCheck_sound (n : Nat) {m : Nat} (low : List (Form n)) (events : List (List (Form n)))
    (cycles : List (List (ShiftAtom m))) (rows : List (Vector Bit (m+1) × RankClaim))
    (h : rankClaimsCheck n low events cycles rows = true) :
    ((rows.map Prod.fst).map (sliceRank n low events cycles)).sum = (rows.map (RankClaim.result ∘ Prod.snd)).sum := by
  apply congrArg List.sum
  rw [List.map_map]
  apply List.map_congr_left
  intro x hx
  exact RankClaim.sound n low events cycles x.1 x.2 (List.all_eq_true.mp h _ hx)

end NilpotentLoops.Tower
