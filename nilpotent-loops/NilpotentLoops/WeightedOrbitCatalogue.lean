module

public import NilpotentLoops.FramedExtensions
public import NilpotentLoops.RowNormalization

/-! Invariant summands can be evaluated on any complete list of orbit
representatives. This transfers counts to the row-normalized catalogues. -/

@[expose] public section

namespace NilpotentLoops.OrbitCatalog

open scoped BigOperators

variable {G X : Type} [Group G] [MulAction G X]

theorem weighted_sum_eq (good : X → Bool) (ls rs : List X)
    (hlg : ∀ r ∈ ls, good r = true) (hrg : ∀ r ∈ rs, good r = true)
    (hld : ls.Pairwise (fun h k => ¬ SameOrbit (G := G) h k))
    (hrd : rs.Pairwise (fun h k => ¬ SameOrbit (G := G) h k))
    (hlc : ∀ h, good h = true → ∃ k ∈ ls, SameOrbit (G := G) h k)
    (hrc : ∀ h, good h = true → ∃ k ∈ rs, SameOrbit (G := G) h k)
    (f : X → Nat) (hf : ∀ h k, SameOrbit (G := G) h k → f h = f k) :
    (ls.map f).sum = (rs.map f).sum := by
  let e := equivFin ls good hlg hld hlc
  let e' := equivFin rs good hrg hrd hrc
  let _ := Fintype.ofEquiv (Fin ls.length) e
  let w : Quotient (eligibleOrbits (G := G) good) → Nat :=
    Quotient.lift (fun x => f x.1) (fun x y h => hf x.1 y.1 h)
  have convert (xs : List X) : (xs.map f).sum = ∑ i : Fin xs.length, f (xs.get i) := by
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp
  rw [convert ls, convert rs]
  have h₁ (i : Fin ls.length) : w (e i) = f (ls.get i) := rfl
  have h₂ (i : Fin rs.length) : w (e' i) = f (rs.get i) := rfl
  simp_rw [← h₁,← h₂]
  exact (e.sum_comp w).trans (e'.sum_comp w).symm

end NilpotentLoops.OrbitCatalog

namespace NilpotentLoops.Cochain

open FixedSystem

variable {X Y A : Type} {Q : Loop X} {R : Loop Y} [AddCommGroup A]

def rebaseEquiv (e : Iso Q R) : Cochain Q A ≃ Cochain R A where
  toFun h := h.rebase e (AddEquiv.refl _)
  invFun h := h.rebase e.symm (AddEquiv.refl _)
  left_inv h := Cochain.ext _ _ (fun x y => by
    change h.eval (e.toEquiv.symm (e.toEquiv x)) (e.toEquiv.symm (e.toEquiv y)) = _
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply])
  right_inv h := Cochain.ext _ _ (fun x y => by
    change h.eval (e.toEquiv (e.toEquiv.symm x)) (e.toEquiv (e.toEquiv.symm y)) = _
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply])

theorem rebase_matched (B : Allowed A) (e : Iso Q R) (h : Cochain Q A) :
    KernelFrame.Matched B (KernelFrame.canonical h) (KernelFrame.canonical (rebaseEquiv e h)) :=
  ⟨h.rebaseIso e (AddEquiv.refl _),1,fun _ => Prod.ext e.map_one rfl⟩

noncomputable def markedClasses_congr (B : Allowed A) (e : Iso Q R) :
    MarkedClasses (Q := Q) B ≃ MarkedClasses (Q := R) B :=
  Quotient.congr (rebaseEquiv e) (fun {h k} => by
    rw [show (MulAction.orbitRel (Relabel Q B) (Cochain Q A)).r h k ↔
      KernelFrame.Matched B (KernelFrame.canonical k) (KernelFrame.canonical h) from
      (KernelFrame.canonical_iff B k h).symm]
    rw [show (MulAction.orbitRel (Relabel R B) (Cochain R A)).r (rebaseEquiv e h) (rebaseEquiv e k) ↔
      KernelFrame.Matched B (KernelFrame.canonical (rebaseEquiv e k))
        (KernelFrame.canonical (rebaseEquiv e h)) from (KernelFrame.canonical_iff B _ _).symm]
    constructor
    · intro hm
      exact KernelFrame.matched_trans B (KernelFrame.matched_symm B (rebase_matched B e k))
        (KernelFrame.matched_trans B hm (rebase_matched B e h))
    · intro hm
      exact KernelFrame.matched_trans B (rebase_matched B e k)
        (KernelFrame.matched_trans B hm (KernelFrame.matched_symm B (rebase_matched B e h))))

variable [DecidableEq X] [Fintype X] [DecidableEq A] [Fintype A]

theorem fullCenterIsKernel_stable (h k : Cochain Q A)
    (hm : OrbitCatalog.SameOrbit (G := Relabel.All Q A) h k) :
    h.fullCenterIsKernel = k.fullCenterIsKernel := by
  obtain ⟨r,hr⟩ := hm
  change r.push k = h at hr
  subst h
  have aux (z : X × A) : (r.apply z).1 = Q.one ↔ z.1 = Q.one := by
    change r.p z.1 = Q.one ↔ _
    exact ⟨fun h => r.p.toEquiv.injective (h.trans r.p.map_one.symm),fun h => h ▸ r.p.map_one⟩
  let iso := r.pushIso k
  have aux' (z : X × A) : (iso z).1 = Q.one ↔ z.1 = Q.one := aux z
  apply Bool.eq_iff_iff.mpr
  rw [fullCenterIsKernel_iff,fullCenterIsKernel_iff]
  constructor
  · intro hc z
    exact (iso.central_iff z).symm.trans ((hc (iso z)).trans (aux' z))
  · intro hc z
    obtain ⟨x,rfl⟩ := iso.toEquiv.surjective z
    exact (iso.central_iff x).trans ((hc x).trans (aux' x).symm)

end NilpotentLoops.Cochain
