module

public import NilpotentLoops.WeightedOrbitCatalogue

/-! For row-normalized coprime extensions, a kernel-preserving automorphism
has zero section change. Its remaining coordinates are the two factor maps. -/

@[expose] public section

namespace NilpotentLoops.FixedSystem

variable {X A : Type} {Q : Loop X} [Fintype X] [DecidableEq X] [AddCommGroup A]
variable [Fintype A] [DecidableEq A] {n k : Nat}

def fullKernelAutos (a : PointLabels (0 : A) k) : Enumeration (⊤ : Allowed A) :=
  let _ : DecidablePred (fun x => x ∈ (⊤ : Allowed A)) := fun _ => isTrue (Subgroup.mem_top _)
  allowedEnumeration a _

abbrev ZeroShift (Q : Loop X) (A : Type) [AddCommGroup A] := Relabel.zeroShift (Q := Q) (⊤ : Allowed A)

def isoZeroShift (Q : Loop X) (A : Type) [AddCommGroup A] :
    (Iso Q Q × (⊤ : Allowed A)) ≃ ZeroShift Q A where
  toFun p := ⟨⟨p.1,p.2,fun _ => 0,rfl⟩,fun _ => rfl⟩
  invFun r := (r.1.p,r.1.b)
  left_inv _ := rfl
  right_inv r := by
    rcases r with ⟨⟨p,b,t,ht⟩,hz⟩
    have he : t = fun _ => 0 := funext hz
    subst t
    rfl

def normalizedRelabels (q : PointLabels Q.one n) (a : PointLabels (0 : A) k) : Enumeration (ZeroShift Q A) :=
  ((Enumeration.ofAut (AutEnumeration.literal Q q)).prod (fullKernelAutos a)).map (isoZeroShift Q A)

theorem normalizedRelabels_eq (q : PointLabels Q.one n) (a : PointLabels (0 : A) k) :
    (normalizedRelabels q a).values = Relabel.zeroShiftList (⊤ : Allowed A)
      (Q.isoList Q q) (fullKernelAutos a).values := by
  simp only [normalizedRelabels, Enumeration.map, Enumeration.prod, Enumeration.ofAut, AutEnumeration.literal,
    Relabel.zeroShiftList]
  induction (Q.isoList Q q) with
  | nil => rfl
  | cons p ps ih =>
    change (List.map (isoZeroShift Q A) ((List.map (fun b => (p,b)) (fullKernelAutos a).values) ++
      ps.product (fullKernelAutos a).values)) = _
    simp only [List.map_append,List.map_map,Function.comp_def,List.flatMap_cons,ih]
    rfl

def testRelabel (q : PointLabels Q.one n) (a : PointLabels (0 : A) k)
    (h : Cochain Q A) (r : ZeroShift Q A) : Option (Iso h.extension h.extension) :=
  let enc := Cochain.code q a.equiv
  if he : enc (r.1.push h) = enc h then
    some (Cochain.castTarget (enc.injective he) (r.1.pushIso h)) else none

def normalizedAutList (q : PointLabels Q.one n) (a : PointLabels (0 : A) k) (h : Cochain Q A) :
    List (Iso h.extension h.extension) :=
  (normalizedRelabels q a).values.filterMap (testRelabel q a h)

theorem normalizedAutList_complete (q : PointLabels Q.one n) (a : PointLabels (0 : A) k)
    (h : Cochain Q A) (hn : h.RowNormalized)
    (hi : Function.Injective (fun z : A => Fintype.card X • z))
    (hc : ∀ f : Iso h.extension h.extension, ∀ z, (f z).1 = Q.one ↔ z.1 = Q.one)
    (f : Iso h.extension h.extension) : f ∈ normalizedAutList q a h := by
  obtain ⟨p,b,t,ht,hm⟩ := Cochain.iso_factors f (hc f)
  let r : Relabel.All Q A := ⟨p,⟨Multiplicative.ofAdd b,Subgroup.mem_top _⟩,t,ht⟩
  have hr (x : X × A) : f x = r.apply x := hm x.1 x.2
  have he : r.push h = h := r.push_unique h h (by intro x y; simpa only [hr] using f.map_mul x y)
  let z : ZeroShift Q A := ⟨r,Cochain.zero_shift_of_rows hi h h hn hn r he⟩
  apply List.mem_filterMap.mpr
  refine ⟨z,(normalizedRelabels q a).complete z,?_⟩
  unfold testRelabel
  rw [dite_eq_left (congrArg (Cochain.code q a.equiv) he)]
  apply congrArg some
  apply Relabel.iso_ext
  intro x
  rw [Cochain.cast_pushIso_apply]
  exact (hr x).symm

theorem normalizedAutList_nodup (q : PointLabels Q.one n) (a : PointLabels (0 : A) k) (h : Cochain Q A) :
    (normalizedAutList q a h).Nodup := by
  apply List.Nodup.filterMap _ (normalizedRelabels q a).nodup
  intro r s e hr hs
  have applies (r : ZeroShift Q A) (he : testRelabel q a h r = some e) (x : X × A) :
      e x = r.1.apply x := by
    unfold testRelabel at he
    dsimp only at he
    split at he
    · rw [← Option.some.inj he, Cochain.cast_pushIso_apply]
    · exact False.elim (by cases he)
  exact Subtype.ext (Relabel.apply_injective (funext fun x => (applies r hr x).symm.trans (applies s hs x)))

def normalizedAutEnum (q : PointLabels Q.one n) (a : PointLabels (0 : A) k)
    (h : Cochain Q A) (hn : h.RowNormalized)
    (hi : Function.Injective (fun z : A => Fintype.card X • z))
    (hc : ∀ f : Iso h.extension h.extension, ∀ z, (f z).1 = Q.one ↔ z.1 = Q.one) :
    AutEnumeration h.extension :=
  ⟨normalizedAutList q a h, normalizedAutList_complete q a h hn hi hc, normalizedAutList_nodup q a h⟩

end NilpotentLoops.FixedSystem
