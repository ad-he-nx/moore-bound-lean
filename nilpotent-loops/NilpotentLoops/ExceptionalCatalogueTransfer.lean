module

public import NilpotentLoops.ExceptionalNormalized
public import NilpotentLoops.ExceptionalBurnside

/-! Permitted changes of the lower array preserve both the upper marked
count and the center size of the quotient. -/

@[expose] public section

namespace NilpotentLoops.RoundFour

open Loop FixedSystem CatalogData

variable {X A : Type} {Q : Loop X} [Fintype X] [DecidableEq X] [AddCommGroup A]
variable [Fintype A] [DecidableEq A] {n k : Nat}

def familyWeights (q : PointLabels Q.one (n+1)) (a : PointLabels (0 : A) k)
    (sz : (n+1+1) * (k+1) = 11+1) (test : Cochain Q A → Bool) : List (Nat × Nat) :=
  (reducedCatalogue q a test).map fun h =>
    (h.extension.centerSize, exceptionalWeight (q.prod a sz) (normalizedAutList q a h))

noncomputable def markedAtCenter (z : Nat) (h : Cochain Q A) : Nat :=
  if Nat.card h.extension.Center = z then
    Nat.card (Cochain.MarkedClasses (Q := h.extension) (flagGroup 1 [])) else 0

theorem markedAtCenter_stable (z : Nat) (h k : Cochain Q A)
    (hm : OrbitCatalog.SameOrbit (G := Relabel.All Q A) h k) :
    markedAtCenter z h = markedAtCenter z k := by
  obtain ⟨r,hr⟩ := hm
  change r.push k = h at hr
  subst h
  let e := r.pushIso k
  unfold markedAtCenter
  rw [← Nat.card_congr e.centerEquiv.toEquiv,
    ← Nat.card_congr (Cochain.markedClasses_congr (flagGroup 1 []) e)]

theorem byCenter_eq_sum (xs : List (Nat × Nat)) (z : Nat) :
    byCenter xs z = (xs.map fun v => if v.1 = z then v.2 else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x.1 = z
    · have h' : (x.1 == z) = true := beq_iff_eq.mpr h
      simp [byCenter, h, h', ← ih]
    · have h' : (x.1 == z) = false := Bool.eq_false_iff.mpr (mt beq_iff_eq.mp h)
      simp [byCenter, h, h', ← ih]

theorem byCenter_append (xs ys : List (Nat × Nat)) (z : Nat) :
    byCenter (xs ++ ys) z = byCenter xs z + byCenter ys z := by
  simp only [byCenter, List.filter_append, List.map_append, List.sum_append]

theorem familyWeights_spec (q : PointLabels Q.one (n+1)) (a : PointLabels (0 : A) k)
    (sz : (n+1+1) * (k+1) = 11+1) (test : Cochain Q A → Bool)
    (ht : ∀ h j, OrbitCatalog.SameOrbit (G := Relabel.All Q A) h j → test h = test j)
    (hn : Function.Bijective (fun x : A => Fintype.card X • x))
    (char : ∀ h, test h = true → ∀ f : Iso h.extension h.extension,
      ∀ w, (f w).1 = Q.one ↔ w.1 = Q.one) (z : Nat) :
    byCenter (familyWeights q a sz test) z =
      ((Cochain.catalogue q a test).map (markedAtCenter z)).sum := by
  obtain ⟨h₁,h₂,h₃⟩ := reducedCatalogue_spec q a test ht hn
  obtain ⟨h₁',h₂',h₃'⟩ := Cochain.catalogue_spec q a test
  calc
    byCenter (familyWeights q a sz test) z = ((reducedCatalogue q a test).map (markedAtCenter z)).sum := by
      rw [byCenter_eq_sum]
      unfold familyWeights
      rw [List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro h hh
      have hr := reducedCatalogue_normalized q a test h hh
      let e := normalizedAutEnum q a h hr hn.1 (char h (h₁ h hh))
      change (if h.extension.centerSize = z then exceptionalWeight (q.prod a sz) e.values else 0) = _
      rw [Loop.centerSize_eq_card,exceptionalWeight_eq_card (q.prod a sz) e]
      rfl
    _ = _ := OrbitCatalog.weighted_sum_eq test _ _ h₁ h₁' h₂ h₂' h₃ h₃' _ (markedAtCenter_stable z)

end NilpotentLoops.RoundFour
