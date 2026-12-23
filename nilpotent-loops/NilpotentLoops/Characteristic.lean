module

public import NilpotentLoops.Computation

/-! Intrinsic kernels and the isomorphisms they force to descend. -/

@[expose] public section

namespace NilpotentLoops

open Function

universe u v w t

namespace Cochain

variable {X : Type u} {Q : Loop X} {A : Type v} [AddCommGroup A]
variable {Y : Type w} {R : Loop Y} {B : Type t} [AddCommGroup B]

/-- The canonical kernel in the center of the extension. -/
def kernelHom (h : Cochain Q A) : A →+ h.extension.Center where
  toFun a := ⟨(Q.one, a), h.kernel_central a⟩
  map_zero' := rfl
  map_add' a b := by
    apply Subtype.ext
    change (Q.one, a + b) = h.extension.mul (Q.one, a) (Q.one, b)
    simp

theorem kernelHom_injective (h : Cochain Q A) : Injective h.kernelHom := by
  intro a b he
  exact congrArg (fun z : h.extension.Center => z.1.2) he

noncomputable def kernelSubgroup (h : Cochain Q A) : AddSubgroup h.extension.Center :=
  h.kernelHom.range

theorem card_kernel (h : Cochain Q A) : Nat.card h.kernelSubgroup = Nat.card A :=
  Nat.card_congr (Equiv.ofInjective h.kernelHom h.kernelHom_injective).symm

theorem in_kernelSubgroup_iff (h : Cochain Q A) (z : h.extension.Center) :
    z ∈ h.kernelSubgroup ↔ z.1.1 = Q.one := by
  constructor
  · rintro ⟨a, he⟩
    exact (congrArg (fun x : h.extension.Center => x.1.1) he).symm
  · intro he
    refine ⟨z.1.2, ?_⟩
    exact Subtype.ext (Prod.ext he.symm rfl)

theorem fullKernel_of_card_center [Finite X] [Finite A] (h : Cochain Q A)
    (hcard : Nat.card h.extension.Center = Nat.card A) :
    ∀ z : X × A, h.extension.Central z ↔ z.1 = Q.one := by
  have htop : h.kernelSubgroup = ⊤ :=
    h.kernelSubgroup.eq_top_of_card_eq (h.card_kernel.trans hcard.symm)
  intro z
  constructor
  · intro hz
    have hmem : (⟨z, hz⟩ : h.extension.Center) ∈ h.kernelSubgroup := by
      rw [htop]
      exact AddSubgroup.mem_top _
    exact (h.in_kernelSubgroup_iff _).mp hmem
  · obtain ⟨x, a⟩ := z
    intro hx
    change x = Q.one at hx
    subst x
    exact h.kernel_central a

theorem preserves_full_kernel {h : Cochain Q A} {k : Cochain R B}
    (e : Iso h.extension k.extension)
    (hh : ∀ z, h.extension.Central z ↔ z.1 = Q.one)
    (hk : ∀ z, k.extension.Central z ↔ z.1 = R.one) (z : X × A) :
    (e z).1 = R.one ↔ z.1 = Q.one :=
  (hk _).symm.trans ((e.central_iff z).trans (hh z))

theorem preserves_prime_kernel [Finite X] [Finite A] [Finite Y] [Finite B]
    {h : Cochain Q A} {k : Cochain R B} (e : Iso h.extension k.extension)
    {p : Nat} (hp : p.Prime) (ha : Nat.card A = p) (hb : Nat.card B = p)
    (hnd : ¬ p ^ 2 ∣ Nat.card (X × A)) (knd : ¬ p ^ 2 ∣ Nat.card (Y × B))
    (z : X × A) : (e z).1 = R.one ↔ z.1 = Q.one := by
  have ht := h.extension.unique_central_subgroup_of_prime_dvd hp hnd (h.card_kernel.trans ha)
  have kt := k.extension.unique_central_subgroup_of_prime_dvd hp knd (k.card_kernel.trans hb)
  have maps {x : X × A} (hx : x.1 = Q.one) : (e x).1 = R.one := by
    have hz : h.extension.Central x := by
      obtain ⟨y, a⟩ := x
      change y = Q.one at hx
      subst y
      exact h.kernel_central a
    have hmem := (h.in_kernelSubgroup_iff ⟨x, hz⟩).mpr hx
    rw [ht] at hmem
    have hm := e.maps_torsion p hmem
    rw [← kt] at hm
    exact (k.in_kernelSubgroup_iff _).mp hm
  have back {y : Y × B} (hy : y.1 = R.one) : (e.symm y).1 = Q.one := by
    have hz : k.extension.Central y := by
      obtain ⟨r, b⟩ := y
      change r = R.one at hy
      subst r
      exact k.kernel_central b
    have hmem := (k.in_kernelSubgroup_iff ⟨y, hz⟩).mpr hy
    rw [kt] at hmem
    have hm := e.symm.maps_torsion p hmem
    rw [← ht] at hm
    exact (h.in_kernelSubgroup_iff _).mp hm
  exact ⟨fun hz => by
    have he : e.symm (e z) = z := e.toEquiv.symm_apply_apply z
    simpa only [he] using back hz, maps⟩

/-- A kernel-preserving isomorphism has a quotient component, an additive
kernel component and a normalized section function, even for different models
of the quotient or kernel. -/
theorem iso_factors {h : Cochain Q A} {k : Cochain R B} (e : Iso h.extension k.extension)
    (he : ∀ z : X × A, (e z).1 = R.one ↔ z.1 = Q.one) :
    ∃ q : Iso Q R, ∃ b : A ≃+ B, ∃ f : X → B, f Q.one = 0 ∧
      ∀ x a, e (x, a) = (q x, b a + f x) := by
  let bfun (a : A) := (e (Q.one, a)).2
  have kernel (a : A) : e (Q.one, a) = (R.one, bfun a) :=
    Prod.ext ((he _).mpr rfl) rfl
  let b : A ≃+ B := {
    toFun := bfun
    invFun := fun b => (e.symm (R.one, b)).2
    left_inv := by
      intro a
      change (e.symm (R.one, bfun a)).2 = a
      rw [← kernel]
      exact congrArg Prod.snd (e.toEquiv.symm_apply_apply _)
    right_inv := by
      intro b
      have hinv : e (e.symm (R.one, b)) = (R.one, b) := e.toEquiv.apply_symm_apply _
      have hfirst : (e.symm (R.one, b)).1 = Q.one :=
        (he _).mp (congrArg Prod.fst hinv)
      have hz : e.symm (R.one, b) = (Q.one, (e.symm (R.one, b)).2) := Prod.ext hfirst rfl
      change (e (Q.one, (e.symm (R.one, b)).2)).2 = b
      rw [← hz]
      exact congrArg Prod.snd hinv
    map_add' := by
      intro a a'
      have hx := e.map_mul (Q.one, a) (Q.one, a')
      change e (h.extension.mul (Q.one, a) (Q.one, a')) =
        k.extension.mul (e (Q.one, a)) (e (Q.one, a')) at hx
      rw [kernel a, kernel a'] at hx
      have hs := congrArg Prod.snd hx
      simpa only [extension_mul, Q.one_mul, R.one_mul, eval_one_left, add_zero] using hs }
  let p (x : X) := (e (x, 0)).1
  let t (x : X) := (e (x, 0)).2
  have form (x : X) (a : A) : e (x, a) = (p x, b a + t x) := by
    have hx := e.map_mul (Q.one, a) (x, 0)
    change e (h.extension.mul (Q.one, a) (x, 0)) =
      k.extension.mul (e (Q.one, a)) (e (x, 0)) at hx
    rw [kernel a] at hx
    change e (x, a) = (p x, bfun a + t x)
    simpa only [extension_mul, Q.one_mul, R.one_mul, eval_one_left, add_zero] using hx
  have pb : Bijective p := by
    constructor
    · intro x y hp
      obtain ⟨a, ha⟩ := b.surjective (t x - t y)
      have hs : e (x, 0) = e (y, a) := by
        rw [form, form, hp, map_zero, zero_add, ha, sub_add_cancel]
      exact congrArg Prod.fst (e.toEquiv.injective hs)
    · intro y
      obtain ⟨⟨x,a⟩, hh⟩ := e.toEquiv.surjective (y, 0)
      change e (x, a) = (y, 0) at hh
      exact ⟨x, congrArg Prod.fst ((form x a).symm.trans hh)⟩
  let f : Iso Q R := {
    toEquiv := Equiv.ofBijective p pb
    map_one := congrArg Prod.fst e.map_one
    map_mul := by
      intro x y
      have hx := e.map_mul (x, 0) (y, 0)
      change e (Q.mul x y, 0 + 0 + h.eval x y) =
        k.extension.mul (e (x, 0)) (e (y, 0)) at hx
      rw [form] at hx
      exact congrArg Prod.fst hx }
  exact ⟨f, b, t, congrArg Prod.snd e.map_one, form⟩

end Cochain
end NilpotentLoops
