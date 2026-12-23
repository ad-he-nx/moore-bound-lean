module

public import NilpotentLoops.Extensions
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace NilpotentLoops

open Function

universe u v w

variable {X : Type u} {Q : Loop X} {A : Type v} [AddCommGroup A]

/-- The entire stabilizer of a marking in the kernel automorphism group. -/
abbrev markStabilizer {M : Type w} [MulAction (Multiplicative (AddAut A)) M] (m : M) :
    Subgroup (Multiplicative (AddAut A)) :=
  MulAction.stabilizer (Multiplicative (AddAut A)) m

/-- A quotient automorphism, a permitted kernel automorphism, and a section change. -/
structure Relabel (Q : Loop X) (B : Subgroup (Multiplicative (AddAut A))) where
  p : Iso Q Q
  b : B
  shift : X → A
  shift_one : shift Q.one = 0

namespace Relabel

variable {B : Subgroup (Multiplicative (AddAut A))}

def kernel (r : Relabel Q B) : AddAut A := Multiplicative.toAdd r.b.1

def apply (r : Relabel Q B) (x : X × A) : X × A :=
  (r.p x.1, r.kernel x.2 + r.shift x.1)

@[simp] theorem apply_one (r : Relabel Q B) :
    r.apply (Q.one, 0) = (Q.one, 0) := by
  simp [apply, r.p.map_one, r.shift_one]

def perm (r : Relabel Q B) : Equiv.Perm (X × A) where
  toFun := r.apply
  invFun x := (r.p.toEquiv.symm x.1, r.kernel.symm (x.2 - r.shift (r.p.toEquiv.symm x.1)))
  left_inv := by
    rintro ⟨x, a⟩
    simp [apply]
  right_inv := by
    rintro ⟨x, a⟩
    simp [apply]

theorem iso_ext {f g : Iso Q Q} (h : ∀ x, f x = g x) : f = g := by
  cases f
  cases g
  congr
  exact Equiv.ext h

theorem apply_injective : Injective (fun r : Relabel Q B => r.apply) := by
  rintro ⟨p, b, t, ht⟩ ⟨p', b', t', ht'⟩ he
  have hp : p = p' := iso_ext fun x => congrArg Prod.fst (congrFun he (x, 0))
  have hb : b = b' := by
    apply Subtype.ext
    change Multiplicative.toAdd b.val = Multiplicative.toAdd b'.val
    apply AddEquiv.ext
    intro a
    have heq := congrArg Prod.snd (congrFun he (Q.one, a))
    simpa only [apply, kernel, ht, ht', add_zero] using heq
  have hs : t = t' := by
    funext x
    have heq := congrArg Prod.snd (congrFun he (x, 0))
    simpa only [apply, kernel, map_zero, zero_add] using heq
  subst p'
  subst b'
  subst t'
  rfl

instance : One (Relabel Q B) := ⟨⟨Iso.refl Q, 1, fun _ => 0, rfl⟩⟩

instance : Mul (Relabel Q B) where
  mul r s := ⟨s.p.trans r.p, r.b * s.b,
    fun x => r.kernel (s.shift x) + r.shift (s.p x), by
      rw [s.shift_one, s.p.map_one, r.shift_one, map_zero, zero_add]⟩

instance : Inv (Relabel Q B) where
  inv r := ⟨r.p.symm, r.b⁻¹, fun x => -(r.kernel.symm (r.shift (r.p.toEquiv.symm x))), by
    have he : r.p.toEquiv.symm Q.one = Q.one := r.p.symm.map_one
    simp only [he, r.shift_one, map_zero, neg_zero]⟩

@[simp] theorem one_apply (x : X × A) : (1 : Relabel Q B).apply x = x := by
  obtain ⟨x, a⟩ := x
  change (x, a + 0) = (x, a)
  simp

@[simp] theorem mul_apply (r s : Relabel Q B) (x : X × A) :
    (r * s).apply x = r.apply (s.apply x) := by
  change (r.p (s.p x.1), r.kernel (s.kernel x.2) + (r.kernel (s.shift x.1) + r.shift (s.p x.1))) =
    (r.p (s.p x.1), r.kernel (s.kernel x.2 + s.shift x.1) + r.shift (s.p x.1))
  simp [map_add, add_assoc]

@[simp] theorem inv_apply_cancel (r : Relabel Q B) (x : X × A) :
    r⁻¹.apply (r.apply x) = x := by
  obtain ⟨x, a⟩ := x
  change (r.p.toEquiv.symm (r.p.toEquiv x),
    r.kernel.symm (r.kernel a + r.shift x) + -(r.kernel.symm (r.shift (r.p.toEquiv.symm (r.p.toEquiv x))))) =
    (x, a)
  simp [map_add]

instance : Group (Relabel Q B) :=
  Group.ofLeftAxioms
    (fun a b c => apply_injective (by funext x; simp))
    (fun a => apply_injective (by funext x; simp))
    (fun a => apply_injective (by funext x; simp))

/-- Transport of an array along a permitted relabeling. -/
def push (r : Relabel Q B) (h : Cochain Q A) : Cochain Q A where
  eval x y :=
    let x' := r.p.toEquiv.symm x
    let y' := r.p.toEquiv.symm y
    r.kernel (h.eval x' y') + r.shift (Q.mul x' y') - r.shift x' - r.shift y'
  left_zero y := by
    have he : r.p.toEquiv.symm Q.one = Q.one := r.p.symm.map_one
    simp [he, r.shift_one]
  right_zero x := by
    have he : r.p.toEquiv.symm Q.one = Q.one := r.p.symm.map_one
    simp [he, r.shift_one]

theorem push_eval (r : Relabel Q B) (h : Cochain Q A) (x y : X) :
    (r.push h).eval (r.p x) (r.p y) =
      r.kernel (h.eval x y) + r.shift (Q.mul x y) - r.shift x - r.shift y := by
  simp only [push, Equiv.symm_apply_apply]

theorem push_mul (r : Relabel Q B) (h : Cochain Q A) (x y : X × A) :
    r.apply (h.extension.mul x y) =
      (r.push h).extension.mul (r.apply x) (r.apply y) := by
  apply Prod.ext
  · exact r.p.map_mul x.1 y.1
  · change r.kernel (x.2 + y.2 + h.eval x.1 y.1) + r.shift (Q.mul x.1 y.1) =
      r.kernel x.2 + r.shift x.1 + (r.kernel y.2 + r.shift y.1) + (r.push h).eval (r.p x.1) (r.p y.1)
    rw [push_eval, map_add, map_add]
    abel

theorem push_unique (r : Relabel Q B) (h k : Cochain Q A)
    (he : ∀ x y, r.apply (h.extension.mul x y) = k.extension.mul (r.apply x) (r.apply y)) :
    r.push h = k := by
  apply Cochain.ext
  intro x y
  obtain ⟨x, rfl⟩ := r.p.toEquiv.surjective x
  obtain ⟨y, rfl⟩ := r.p.toEquiv.surjective y
  have hp := (r.push_mul h (x, 0) (y, 0)).symm.trans (he (x, 0) (y, 0))
  exact add_left_cancel (congrArg Prod.snd hp)

instance : MulAction (Relabel Q B) (Cochain Q A) where
  smul := push
  one_smul h := push_unique 1 h h (by intro x y; simp)
  mul_smul r s h := push_unique (r * s) h (r.push (s.push h)) (by
    intro x y
    simp only [mul_apply, s.push_mul, r.push_mul])

def pushIso (r : Relabel Q B) (h : Cochain Q A) : Iso h.extension (r.push h).extension :=
  ⟨r.perm, r.apply_one, r.push_mul h⟩

/-- A normalized section change is an arbitrary function on the nonidentity labels. -/
def shiftEquiv [DecidableEq X] :
    {t : X → A // t Q.one = 0} ≃ ({x : X // x ≠ Q.one} → A) := by
  refine ⟨fun t x => t.1 x.1,
    fun f => ⟨fun x => if h : x ≠ Q.one then f ⟨x, h⟩ else 0, by simp⟩, ?_, ?_⟩
  · intro t
    apply Subtype.ext
    funext x
    by_cases h : x ≠ Q.one
    · simp [h]
    · have he : x = Q.one := not_ne_iff.mp h
      subst x
      simp [t.2]
  · intro f
    funext x
    simp [x.2]

def partsEquiv [DecidableEq X] :
    Relabel Q B ≃ Iso Q Q × B × ({x : X // x ≠ Q.one} → A) :=
  { toFun := fun r => (r.p, r.b, shiftEquiv ⟨r.shift, r.shift_one⟩)
    invFun := fun (p, b, t) => ⟨p, b, (shiftEquiv.symm t).1, (shiftEquiv.symm t).2⟩
    left_inv := by
      rintro ⟨p, b, f, hf⟩
      have h : shiftEquiv.symm (shiftEquiv ⟨f, hf⟩) = ⟨f, hf⟩ :=
        shiftEquiv.symm_apply_apply ⟨f, hf⟩
      exact congrArg (fun t : {t : X → A // t Q.one = 0} => (⟨p, b, t.1, t.2⟩ : Relabel Q B)) h
    right_inv := by
      rintro ⟨p, b, t⟩
      simp }

theorem card_relabels [Finite X] :
    Nat.card (Relabel Q B) = Nat.card (Iso Q Q) * Nat.card B *
      Nat.card A ^ (Nat.card X - 1) := by
  classical
  let _ := Fintype.ofFinite X
  rw [Nat.card_congr (partsEquiv (Q := Q) (B := B)), Nat.card_prod,
    Nat.card_prod, Nat.card_fun, mul_assoc]
  have hcard : Nat.card {x : X // x ≠ Q.one} = Nat.card X - 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    rw [Fintype.card_subtype_compl (fun x => x = Q.one)]
    have hsingle : Fintype.card {x : X // x = Q.one} = 1 := Fintype.card_unique
    rw [hsingle]
  rw [hcard]

end Relabel

namespace Cochain

variable (B : Subgroup (Multiplicative (AddAut A)))

/-- Restriction of an extension isomorphism to the marked kernel. -/
def Respects {h k : Cochain Q A} (e : Iso h.extension k.extension) : Prop :=
  ∃ b : B, ∀ a : A, e (Q.one, a) = (Q.one, (Multiplicative.toAdd b.1) a)

/-- A marked isomorphism is exactly a quotient automorphism, a marked kernel
automorphism, and a normalized translation of each fiber. -/
theorem marked_iso_iff_orbit (h k : Cochain Q A) :
    (∃ e : Iso h.extension k.extension, Respects B e) ↔
    ∃ r : Relabel Q B, r • h = k := by
  constructor
  · rintro ⟨e, b, hb⟩
    let p : X → X := fun x => (e (x, 0)).1
    let t : X → A := fun x => (e (x, 0)).2
    have ht : t Q.one = 0 := congrArg Prod.snd e.map_one
    have hp : p Q.one = Q.one := congrArg Prod.fst e.map_one
    have form (x : X) (a : A) : e (x, a) = (p x, (Multiplicative.toAdd b.1) a + t x) := by
      have he := e.map_mul (Q.one, a) (x, 0)
      change e (h.extension.mul (Q.one, a) (x, 0)) =
        k.extension.mul (e (Q.one, a)) (e (x, 0)) at he
      rw [hb] at he
      simpa only [extension_mul, Q.one_mul, eval_one_left, add_zero] using he
    have p_mul (x y : X) : p (Q.mul x y) = Q.mul (p x) (p y) := by
      have he := e.map_mul (x, 0) (y, 0)
      change e (Q.mul x y, 0 + 0 + h.eval x y) =
        k.extension.mul (e (x, 0)) (e (y, 0)) at he
      rw [form] at he
      exact congrArg Prod.fst he
    have p_bij : Bijective p := by
      constructor
      · intro x y he
        obtain ⟨a, ha⟩ := (Multiplicative.toAdd b.1).surjective (t x - t y)
        have heq : e (x, 0) = e (y, a) := by
          rw [form, form, he, map_zero, zero_add, ha, sub_add_cancel]
        exact congrArg Prod.fst (e.toEquiv.injective heq)
      · intro y
        obtain ⟨⟨x, a⟩, he⟩ := e.toEquiv.surjective (y, 0)
        change e (x, a) = (y, 0) at he
        exact ⟨x, congrArg Prod.fst ((form x a).symm.trans he)⟩
    classical
    let r : Relabel Q B := ⟨⟨Equiv.ofBijective p p_bij, hp, p_mul⟩, b, t, ht⟩
    refine ⟨r, r.push_unique h k ?_⟩
    have all (x : X × A) : e x = r.apply x := form x.1 x.2
    intro x y
    simpa only [all] using e.map_mul x y
  · rintro ⟨r, he⟩
    change r.push h = k at he
    subst k
    exact ⟨r.pushIso h, r.b, fun a => by
      change (r.p.toEquiv Q.one, r.kernel a + r.shift Q.one) = (Q.one, r.kernel a)
      rw [r.p.map_one, r.shift_one, add_zero]⟩

/-- Lean's orbit quotient by the full marked isomorphism relation. -/
abbrev MarkedClasses := Quotient (MulAction.orbitRel (Relabel Q B) (Cochain Q A))

/-- Burnside's lemma in fixed-set form. Each summand is characterized by
`relabel_fixed_iff`, so relabelings that act trivially are included. -/
theorem marked_burnside [Fintype (Relabel Q B)]
    [∀ r : Relabel Q B, Fintype ↑(MulAction.fixedBy (Cochain Q A) r)]
    [Fintype (MarkedClasses (Q := Q) B)] :
    (∑ r : Relabel Q B, Fintype.card ↑(MulAction.fixedBy (Cochain Q A) r)) =
      Fintype.card (MarkedClasses (Q := Q) B) * Fintype.card (Relabel Q B) :=
  MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group _ _

theorem relabel_fixed_iff (r : Relabel Q B) (h : Cochain Q A) :
    r • h = h ↔ ∀ x y, h.eval (r.p x) (r.p y) - r.kernel (h.eval x y) =
      r.shift (Q.mul x y) - r.shift x - r.shift y := by
  constructor
  · intro he x y
    change r.push h = h at he
    have hp := r.push_eval h x y
    rw [he] at hp
    rw [hp]
    abel
  · intro hf
    apply Cochain.ext
    intro x y
    obtain ⟨x, rfl⟩ := r.p.toEquiv.surjective x
    obtain ⟨y, rfl⟩ := r.p.toEquiv.surjective y
    change (r.push h).eval (r.p x) (r.p y) = _
    rw [r.push_eval]
    have he := hf x y
    rw [sub_eq_iff_eq_add] at he
    rw [he]
    abel

end Cochain
end NilpotentLoops
