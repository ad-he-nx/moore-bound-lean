module

public import NilpotentLoops.ExceptionalCenterFast

/-! Transfer each original exceptional row to a verified reduced catalogue. -/

@[expose] public section

namespace NilpotentLoops.RoundFour

open Loop FixedSystem CatalogData

theorem terms_byCenter {X A : Type} {Q : Loop X} [AddCommGroup A]
    (xs : List (Cochain Q A)) (term : Member xs → Nat × Nat)
    (hterm : ∀ h, term h = (Nat.card h.1.extension.Center,
      Nat.card (Cochain.MarkedClasses (Q := h.1.extension) (flagGroup 1 [])))) (z : Nat) :
    byCenter (xs.attach.map term) z = (xs.map (markedAtCenter z)).sum := by
  rw [byCenter_eq_sum,List.map_map]
  apply congrArg List.sum
  rw [← List.attach_map_val (l := xs) (f := markedAtCenter z)]
  apply List.map_congr_left
  intro i _
  rw [Function.comp_apply,hterm]
  rfl

variable {X A : Type} {Q : Loop X} [Fintype X] [DecidableEq X] [AddCommGroup A]
variable [DecidableEq A] [Fintype A] {n k : Nat}

def checkedFamilyWeights (q : PointLabels Q.one (n+1)) (a : PointLabels (0 : A) k)
    (test : Cochain Q A → Bool) (count : Cochain Q A → Nat) : List (Nat × Nat) :=
  (reducedCatalogue q a test).map fun h => (h.centralSizeFast, count h)

theorem checkedFamilyWeights_eq (q : PointLabels Q.one (n+1)) (a : PointLabels (0 : A) k)
    (sz : (n+1+1) * (k+1) = 11+1) (test : Cochain Q A → Bool)
    (count : Cochain Q A → Nat)
    (hc : ∀ h, count h = exceptionalWeight (q.prod a sz) (normalizedAutList q a h)) :
    checkedFamilyWeights q a test count = familyWeights q a sz test := by
  apply List.map_congr_left
  intro h _
  exact Prod.ext h.centralSizeFast_eq (hc h)

theorem exceptionalRow_of_checkedFamily (q : PointLabels Q.one (n+1)) (a : PointLabels (0 : A) k)
    (sz : (n+1+1) * (k+1) = 11+1) (test : Cochain Q A → Bool)
    (count : Cochain Q A → Nat)
    (hc : ∀ h, count h = exceptionalWeight (q.prod a sz) (normalizedAutList q a h))
    (ht : ∀ h j, OrbitCatalog.SameOrbit (G := Relabel.All Q A) h j → test h = test j)
    (hn : (Nat.card A).Coprime (Fintype.card X))
    (char : ∀ h, test h = true → ∀ f : Iso h.extension h.extension,
      ∀ w, (f w).1 = Q.one ↔ w.1 = Q.one)
    (term : Member (Cochain.catalogue q a test) → Nat × Nat)
    (hterm : ∀ h, term h = (Nat.card h.1.extension.Center,
      Nat.card (Cochain.MarkedClasses (Q := h.1.extension) (flagGroup 1 []))))
    (z : Nat) :
    byCenter ((Cochain.catalogue q a test).attach.map term) z =
      byCenter (checkedFamilyWeights q a test count) z := by
  rw [terms_byCenter _ term hterm,
    checkedFamilyWeights_eq q a sz test count hc,
    familyWeights_spec q a sz test ht hn.nsmul_right_bijective char]

end NilpotentLoops.RoundFour
