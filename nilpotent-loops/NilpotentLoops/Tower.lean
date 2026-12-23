module

public import NilpotentLoops.PureFlagCensus

/-! Isomorphisms of two successive central binary extensions. -/

@[expose] public section

namespace NilpotentLoops.Tower

open Function FixedSystem

abbrev Bit := Affine.Bit

theorem bit_cases (x : Bit) : x = 0 ∨ x = 1 :=
  (by decide : ∀ a : Bit, a = 0 ∨ a = 1) x

theorem bit_add_self (x : Bit) : x + x = 0 :=
  (by decide : ∀ a : Bit, a + a = 0) x

theorem bit_sub (x y : Bit) : x - y = x + y := Affine.bit_sub_eq_add x y

theorem bitAut_apply (b : AddAut Bit) (x : Bit) : b x = x := by
  rcases bit_cases x with rfl | rfl
  · exact b.map_zero
  · rcases bit_cases (b 1) with h | h
    · have he := b.injective (h.trans b.map_zero.symm)
      contradiction
    · exact h

instance : Subsingleton (⊤ : Allowed Bit) where
  allEq a b := Subtype.ext (AddEquiv.ext (fun x =>
    (bitAut_apply (Multiplicative.toAdd a.val) x).trans
      (bitAut_apply (Multiplicative.toAdd b.val) x).symm))

theorem relabel_kernel {X : Type*} {Q : Loop X} (r : Relabel.All Q Bit) (x : Bit) :
    r.kernel x = x := bitAut_apply r.kernel x

variable {X : Type} {Q : Loop X}

abbrev Points (X : Type) := X × Bit

def ExactCenter (h : Cochain Q Bit) : Prop :=
  ∀ z : Points X, h.extension.Central z ↔ z.1 = Q.one

abbrev Lower (Q : Loop X) := {h : Cochain Q Bit // ExactCenter h}

abbrev Data (Q : Loop X) := Σ h : Lower Q, Cochain h.1.extension Bit

def frame (h : Data Q) : KernelFrame h.2.extension Bit := KernelFrame.canonical h.2

theorem exactCenter_push (r : Relabel.All Q Bit) (h : Lower Q) : ExactCenter (r.push h.1) := by
  intro z
  obtain ⟨w, rfl⟩ := r.perm.surjective z
  change (r.push h.1).extension.Central ((r.pushIso h.1) w) ↔ (r.perm w).1 = Q.one
  rw [(r.pushIso h.1).central_iff, h.2]
  change w.1 = Q.one ↔ r.p w.1 = Q.one
  exact r.p.toEquiv.injective.eq_iff.symm.trans (by rw [r.p.map_one])

instance : MulAction (Relabel.All Q Bit) (Lower Q) where
  smul r h := ⟨r.push h.1, exactCenter_push r h⟩
  one_smul h := Subtype.ext (one_smul (Relabel.All Q Bit) h.1)
  mul_smul r s h := Subtype.ext (mul_smul r s h.1)

abbrev LowerClasses (Q : Loop X) := Quotient (MulAction.orbitRel (Relabel.All Q Bit) (Lower Q))

theorem lower_factors {Y : Type} {R : Loop Y} {h : Lower Q} {k : Lower R}
    (e : Iso h.1.extension k.1.extension) :
    ∃ p : Iso Q R, ∃ u : X → Bit, u Q.one = 0 ∧ ∀ x a, e (x,a) = (p x,a + u x) := by
  obtain ⟨p,b,u,hu,he⟩ := Cochain.iso_factors e (Cochain.preserves_full_kernel e h.2 k.2)
  exact ⟨p,u,hu,fun x a => by simpa only [bitAut_apply] using he x a⟩

theorem lower_iso_iff_orbit (h k : Lower Q) :
    Nonempty (Iso h.1.extension k.1.extension) ↔
      ∃ r : Relabel.All Q Bit, r • h = k := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨p,u,hu,he⟩ := lower_factors e
    let r : Relabel.All Q Bit := ⟨p,1,u,hu⟩
    refine ⟨r, Subtype.ext (r.push_unique _ _ ?_)⟩
    have hr (x : Points X) : e x = r.apply x := by
      rcases x with ⟨x,a⟩
      rw [he]
      change (p x,a + u x) = (p x,r.kernel a + u x)
      rw [relabel_kernel]
    intro x y
    simpa only [hr] using e.map_mul x y
  · rintro ⟨r,he⟩
    subst k
    exact ⟨r.pushIso _⟩

def referenceLaw (Q : Loop X) : Loop (Points X) :=
  (⟨fun _ _ => 0, fun _ => rfl, fun _ => rfl⟩ : Cochain Q Bit).extension

/-- A relabeling of the lower extension and a section change at the upper level. -/
structure Relabeling (Q : Loop X) where
  lower : Relabel.All Q Bit
  upper : Points X → Bit
  upper_one : upper (Q.one, 0) = 0

namespace Relabeling

def apply (r : Relabeling Q) (z : Points X × Bit) : Points X × Bit :=
  (r.lower.apply z.1, z.2 + r.upper z.1)

def perm (r : Relabeling Q) : Equiv.Perm (Points X × Bit) where
  toFun := r.apply
  invFun z := (r.lower.perm.symm z.1, z.2 - r.upper (r.lower.perm.symm z.1))
  left_inv z := by
    have h := r.lower.perm.symm_apply_apply z.1
    change r.lower.perm.symm (r.lower.perm z.1) = z.1 at h
    change (r.lower.perm.symm (r.lower.perm z.1),
      z.2 + r.upper z.1 - r.upper (r.lower.perm.symm (r.lower.perm z.1))) = z
    rw [h, add_sub_cancel_right]
  right_inv z := by
    change (r.lower.perm (r.lower.perm.symm z.1),
      z.2 - r.upper (r.lower.perm.symm z.1) + r.upper (r.lower.perm.symm z.1)) = z
    rw [Equiv.apply_symm_apply, sub_add_cancel]

theorem apply_injective : Injective (fun r : Relabeling Q => r.apply) := by
  rintro ⟨r,t,ht⟩ ⟨s,u,hu⟩ h
  have h₁ : r = s := Relabel.apply_injective (funext fun x => congrArg Prod.fst (congrFun h (x,0)))
  have h₂ : t = u := funext fun x => by
    have hp := congrArg Prod.snd (congrFun h (x,0))
    simpa only [apply, zero_add] using hp
  subst s
  subst u
  rfl

instance : One (Relabeling Q) := ⟨⟨1, fun _ => 0, rfl⟩⟩

instance : Mul (Relabeling Q) where
  mul r s := ⟨r.lower * s.lower, fun x => s.upper x + r.upper (s.lower.apply x),
    by rw [s.lower.apply_one, s.upper_one, r.upper_one, add_zero]⟩

instance : Inv (Relabeling Q) where
  inv r := ⟨r.lower⁻¹, fun x => -r.upper (r.lower⁻¹.apply x),
    by rw [Relabel.apply_one, r.upper_one, neg_zero]⟩

@[simp] theorem one_apply (z : Points X × Bit) : (1 : Relabeling Q).apply z = z := by
  change ((1 : Relabel.All Q Bit).apply z.1, z.2 + 0) = z
  simp

@[simp] theorem mul_apply (r s : Relabeling Q) (z : Points X × Bit) :
    (r * s).apply z = r.apply (s.apply z) := by
  change ((r.lower * s.lower).apply z.1, z.2 + (s.upper z.1 + r.upper (s.lower.apply z.1))) =
    (r.lower.apply (s.lower.apply z.1), z.2 + s.upper z.1 + r.upper (s.lower.apply z.1))
  rw [Relabel.mul_apply, add_assoc]

@[simp] theorem inv_apply_cancel (r : Relabeling Q) (z : Points X × Bit) :
    r⁻¹.apply (r.apply z) = z := by
  change (r.lower⁻¹.apply (r.lower.apply z.1),
    z.2 + r.upper z.1 + -r.upper (r.lower⁻¹.apply (r.lower.apply z.1))) = z
  simp only [Relabel.inv_apply_cancel, add_neg_cancel_right, Prod.eta]

instance : Group (Relabeling Q) :=
  Group.ofLeftAxioms
    (fun a b c => apply_injective (by funext x; simp))
    (fun a => apply_injective (by funext x; simp))
    (fun a => apply_injective (by funext x; simp))

def partsEquiv : Relabeling Q ≃ Relabel.All Q Bit × SectionChanges (referenceLaw Q) Bit where
  toFun r := (r.lower, ⟨r.upper,r.upper_one⟩)
  invFun r := ⟨r.1,r.2.1,r.2.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def push (r : Relabeling Q) (h : Data Q) : Data Q := by
  let e := r.lower.perm
  have he : e.symm (Q.one, (0 : Bit)) = (Q.one, 0) :=
    e.symm_apply_eq.mpr r.lower.apply_one.symm
  refine ⟨⟨r.lower.push h.1.1, exactCenter_push r.lower h.1⟩,
    ⟨fun x y =>
      let u := e.symm x
      let v := e.symm y
      h.2.eval u v + r.upper (h.1.1.extension.mul u v) - r.upper u - r.upper v,
      ?_, ?_⟩⟩
  · intro y
    change h.2.eval (e.symm (Q.one, 0)) (e.symm y) +
      r.upper (h.1.1.extension.mul (e.symm (Q.one, 0)) (e.symm y)) -
        r.upper (e.symm (Q.one, 0)) - r.upper (e.symm y) = 0
    rw [he]
    change h.2.eval h.1.1.extension.one (e.symm y) +
      r.upper (h.1.1.extension.mul h.1.1.extension.one (e.symm y)) -
        r.upper (Q.one, 0) - r.upper (e.symm y) = 0
    rw [Cochain.eval_one_left, Loop.one_mul, r.upper_one, zero_add, sub_zero, sub_self]
  · intro x
    change h.2.eval (e.symm x) (e.symm (Q.one, 0)) +
      r.upper (h.1.1.extension.mul (e.symm x) (e.symm (Q.one, 0))) -
        r.upper (e.symm x) - r.upper (e.symm (Q.one, 0)) = 0
    rw [he]
    change h.2.eval (e.symm x) h.1.1.extension.one +
      r.upper (h.1.1.extension.mul (e.symm x) h.1.1.extension.one) -
        r.upper (e.symm x) - r.upper (Q.one, 0) = 0
    rw [Cochain.eval_one_right, Loop.mul_one, r.upper_one, zero_add, sub_self, sub_zero]

theorem push_mul (r : Relabeling Q) (h : Data Q) (x y : Points X × Bit) :
    r.apply (h.2.extension.mul x y) = (r.push h).2.extension.mul (r.apply x) (r.apply y) := by
  apply Prod.ext
  · exact r.lower.push_mul h.1.1 x.1 y.1
  · change x.2 + y.2 + h.2.eval x.1 y.1 + r.upper (h.1.1.extension.mul x.1 y.1) =
      x.2 + r.upper x.1 + (y.2 + r.upper y.1) +
        (h.2.eval (r.lower.perm.symm (r.lower.perm x.1)) (r.lower.perm.symm (r.lower.perm y.1)) +
          r.upper (h.1.1.extension.mul (r.lower.perm.symm (r.lower.perm x.1))
            (r.lower.perm.symm (r.lower.perm y.1))) -
          r.upper (r.lower.perm.symm (r.lower.perm x.1)) - r.upper (r.lower.perm.symm (r.lower.perm y.1)))
    simp only [Equiv.symm_apply_apply]
    abel

def pushIso (r : Relabeling Q) (h : Data Q) : Iso h.2.extension (r.push h).2.extension :=
  ⟨r.perm, by
    change (r.lower.apply (Q.one, 0), 0 + r.upper (Q.one, 0)) = ((Q.one, 0), 0)
    rw [r.lower.apply_one, r.upper_one, add_zero],
    r.push_mul h⟩

theorem push_unique (r : Relabeling Q) (h k : Data Q)
    (he : ∀ x y, r.apply (h.2.extension.mul x y) = k.2.extension.mul (r.apply x) (r.apply y)) :
    r.push h = k := by
  have hlow : (r.push h).1.1 = k.1.1 := r.lower.push_unique _ _ (fun x y =>
    congrArg Prod.fst (he (x, 0) (y, 0)))
  have hup (x y : Points X) :
      (r.push h).2.eval x y = k.2.eval x y := by
    obtain ⟨u, rfl⟩ := r.lower.perm.surjective x
    obtain ⟨v, rfl⟩ := r.lower.perm.surjective y
    have hh := (r.push_mul h (u,0) (v,0)).symm.trans (he (u,0) (v,0))
    exact add_left_cancel (congrArg Prod.snd hh)
  generalize r.push h = j at hlow hup ⊢
  obtain ⟨⟨a,ha⟩,b⟩ := j
  obtain ⟨⟨c,hc⟩,d⟩ := k
  change a = c at hlow
  subst c
  have heq : b = d := Cochain.ext _ _ hup
  subst d
  rfl

instance : MulAction (Relabeling Q) (Data Q) where
  smul := push
  one_smul h := push_unique 1 h h (by intro x y; simp)
  mul_smul r s h := push_unique (r * s) h (r.push (s.push h)) (by
    intro x y
    simp only [mul_apply, s.push_mul, r.push_mul])

end Relabeling

abbrev Classes (Q : Loop X) := Quotient (MulAction.orbitRel (Relabeling Q) (Data Q))

variable {Y : Type} {R : Loop Y}

theorem matched_factors {h : Data Q} {k : Data R}
    (hm : KernelFrame.Matched (⊤ : Allowed Bit) (frame h) (frame k)) :
    ∃ f : Iso h.2.extension k.2.extension,
      ∃ p : Iso Q R, ∃ u : X → Bit, ∃ t : Points X → Bit,
        u Q.one = 0 ∧ t (Q.one,0) = 0 ∧ ∀ x a v, f ((x,a),v) = ((p x, a + u x),v + t (x,a)) := by
  obtain ⟨f,b,hb⟩ := hm
  have hf (a : Bit) : f ((Q.one,0),a) = ((R.one,0),a) := by
    have he := hb a
    change f ((Q.one,0),a) = ((R.one,0),(Multiplicative.toAdd b.1) a) at he
    rwa [bitAut_apply] at he
  have hk (z : Points X × Bit) : (f z).1 = (R.one,0) ↔ z.1 = (Q.one,0) := by
    constructor
    · intro hz
      have he : f z = ((R.one,0),(f z).2) := Prod.ext hz rfl
      exact congrArg Prod.fst (f.toEquiv.injective (he.trans (hf (f z).2).symm))
    · intro hz
      have he : z = ((Q.one,0),z.2) := Prod.ext hz rfl
      exact (congrArg (fun w => (f w).1) he).trans (congrArg Prod.fst (hf z.2))
  obtain ⟨e,c,t,ht,he⟩ := Cochain.iso_factors f hk
  obtain ⟨p,u,hu,hp⟩ := lower_factors (h := h.1) (k := k.1) e
  exact ⟨f,p,u,t,hu,ht,fun x a v => by rw [he, hp, bitAut_apply]⟩

theorem matched_base {h : Data Q} {k : Data R}
    (hm : KernelFrame.Matched (⊤ : Allowed Bit) (frame h) (frame k)) :
    Nonempty (Iso Q R) := by
  obtain ⟨_,p,_⟩ := matched_factors hm
  exact ⟨p⟩

theorem matched_iff_orbit (h k : Data Q) :
    KernelFrame.Matched (⊤ : Allowed Bit) (frame h) (frame k) ↔
      ∃ r : Relabeling Q, r • h = k := by
  constructor
  · intro hm
    obtain ⟨f,p,u,t,hu,ht,hf⟩ := matched_factors hm
    let r : Relabeling Q := ⟨⟨p,1,u,hu⟩,t,ht⟩
    refine ⟨r, r.push_unique h k ?_⟩
    have hr (z : Points X × Bit) : f z = r.apply z := by
      rcases z with ⟨⟨x,a⟩,v⟩
      rw [hf]
      change ((p x, a + u x), v + t (x,a)) =
        ((p x, r.lower.kernel a + u x), v + t (x,a))
      rw [relabel_kernel]
    intro x y
    simpa only [hr] using f.map_mul x y
  · rintro ⟨r,he⟩
    change r.push h = k at he
    subst k
    refine ⟨r.pushIso h,1,fun a => ?_⟩
    change (r.lower.apply (Q.one,0), a + r.upper (Q.one,0)) = ((Q.one,0),a)
    rw [r.lower.apply_one, r.upper_one, add_zero]

end NilpotentLoops.Tower
