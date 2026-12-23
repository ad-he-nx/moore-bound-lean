module

public import NilpotentLoops.NormalizedAutomorphisms
public import NilpotentLoops.PackedFlagCounts

/-! Coprime normalization reduces the order-twelve exceptional catalogues
and the automorphism lists used to form their marked extension counts. -/

@[expose] public section

namespace NilpotentLoops.RoundFour

open FixedSystem Loop CatalogData

variable {X A : Type} {Q : Loop X} [Fintype X] [DecidableEq X] [AddCommGroup A] [Fintype A] [DecidableEq A]
variable {n k : Nat}

def reducedCatalogue (q : PointLabels Q.one (n+1)) (a : PointLabels (0 : A) k)
    (test : Cochain Q A → Bool) : List (Cochain Q A) :=
  Cochain.normalizedCatalogue (B := (⊤ : Allowed A)) q a.equiv (Q.isoList Q q)
    (fullKernelAutos a).values test

theorem reducedCatalogue_spec (q : PointLabels Q.one (n+1)) (a : PointLabels (0 : A) k)
    (test : Cochain Q A → Bool)
    (ht : ∀ h j, OrbitCatalog.SameOrbit (G := Relabel.All Q A) h j → test h = test j)
    (hn : Function.Bijective (fun x : A => Fintype.card X • x)) :
    (∀ r ∈ reducedCatalogue q a test, test r = true) ∧
    (reducedCatalogue q a test).Pairwise (fun x y => ¬ OrbitCatalog.SameOrbit (G := Relabel.All Q A) x y) ∧
    (∀ x, test x = true → ∃ r ∈ reducedCatalogue q a test,
      OrbitCatalog.SameOrbit (G := Relabel.All Q A) x r) :=
  Cochain.normalizedCatalogue_spec q a.equiv _ _ (fun p => Loop.mem_isoList p rfl q)
    (fullKernelAutos a).complete test ht hn

theorem reducedCatalogue_normalized (q : PointLabels Q.one (n+1)) (a : PointLabels (0 : A) k)
    (test : Cochain Q A → Bool) (h : Cochain Q A) (hh : h ∈ reducedCatalogue q a test) :
    h.RowNormalized := by
  unfold reducedCatalogue Cochain.normalizedCatalogue at hh
  rw [OrbitCatalog.runFast_eq,OrbitCatalog.run] at hh
  have aux (ls : List (Cochain Q A)) (s : OrbitCatalog.State (Cochain Q A)) :
      h ∈ (ls.foldl (OrbitCatalog.step (fun i => (Cochain.code q a.equiv i).val)
        (Relabel.zeroShiftList (⊤ : Allowed A) (Q.isoList Q q) (fullKernelAutos a).values) test) s).reps →
        h ∈ s.reps ∨ h ∈ ls := by
    induction ls generalizing s with
    | nil => simp
    | cons x xs ih =>
      intro hx
      obtain hs | hx' := ih _ hx
      · simp only [OrbitCatalog.step] at hs
        split at hs
        · obtain rfl | hm := List.mem_cons.mp hs
          · exact Or.inr (List.mem_cons_self ..)
          · exact Or.inl hm
        · exact Or.inl hs
      · exact Or.inr (List.mem_cons_of_mem _ hx')
  exact (Cochain.mem_rowNormalizedArrays q a.equiv h).mp ((aux _ _ hh).resolve_left (by simp))

def exceptionalWeight {Y : Type} {L : Loop Y} [DecidableEq Y]
    (ls : PointLabels L.one 11) (es : List (Iso L L)) : Nat :=
  (es.map (fun p => binaryNumberPacked (k := 1) ls p (AddEquiv.refl _))).sum /
    (es.length * 2 ^ 11)

private theorem flagOne : (flagEnumeration 1 []).values = [1] := by
  have hc : ∀ b : flagGroup 1 [], b = 1 := by
    intro b
    apply Subtype.ext
    apply AddEquiv.ext
    intro x
    have hx : x = 0 ∨ x = fun _ => 1 := (by decide : ∀ z : Kernel 2 1, z = 0 ∨ z = fun _ => 1) x
    change Multiplicative.toAdd b.1 x = x
    rcases hx with rfl | rfl
    · exact map_zero _
    · have hn : Multiplicative.toAdd b.1 (fun _ => 1) ≠ 0 := fun he => by
        have hz := (Multiplicative.toAdd b.1).injective (he.trans (map_zero _).symm)
        exact (by decide : (fun _ : Fin 1 => (1 : ZMod 2)) ≠ 0) hz
      exact ((by decide : ∀ z : Kernel 2 1, z = 0 ∨ z = fun _ => 1) _).resolve_left hn
  cases h : (flagEnumeration 1 []).values with
  | nil => exact (by simpa [h] using (flagEnumeration 1 []).complete 1 : False).elim
  | cons v vs =>
    have hv := hc v
    subst v
    have hn := (List.nodup_cons.mp (h ▸ (flagEnumeration 1 []).nodup)).1
    congr 1
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro b hb
    exact hn ((hc b) ▸ hb)

theorem exceptionalWeight_eq_card {Y : Type} {L : Loop Y} [DecidableEq Y] [Fintype Y]
    (ls : PointLabels L.one 11) (es : AutEnumeration L) :
    exceptionalWeight ls es.values = Nat.card (Cochain.MarkedClasses (Q := L) (flagGroup 1 [])) := by
  refine Eq.trans ?_ (binaryCount_eq_card ls es 1 [])
  rw [← binaryCountPacked_eq ls es 1 []]
  unfold binaryCountPacked average
  rw [flagOne]
  have hc : Fintype.card (Kernel 2 1) = 2 := by decide
  rw [hc]
  simp only [Enumeration.ofAut,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Nat.add_zero,List.length_cons,List.length_nil,Nat.zero_add,Nat.mul_one]
  rfl

end NilpotentLoops.RoundFour
