module

public import NilpotentLoops.FlagCoordinates
public import NilpotentLoops.FlagProfiles

/-! The image of an adapted kernel frame is a flag of actual central subgroups. -/

@[expose] public section

namespace NilpotentLoops.FlagProfile

open FixedSystem Function

structure Shape where
  rank : Nat
  ranks : List Nat
  descending : (rank :: ranks.reverse).Pairwise (fun a b => b ≤ a)
  positive : ∀ d ∈ rank :: ranks.reverse, 0 < d

namespace Shape

def all (s : Shape) : List Nat := s.rank :: s.ranks.reverse

def orders (s : Shape) : Finset Nat := s.all.toFinset.image (fun d => 2 ^ d)

theorem le_rank (s : Shape) {d : Nat} (hd : d ∈ s.all) : d ≤ s.rank := by
  rcases List.mem_cons.mp hd with rfl | hd
  · exact le_refl _
  · exact (List.pairwise_cons.mp s.descending).1 d hd

theorem top_mem (s : Shape) : s.rank ∈ s.all := List.mem_cons_self

end Shape

variable {X : Type} (L : Loop X) (s : Shape)

noncomputable def intoTorsion (f : KernelFrame L (Kernel 2 s.rank)) :
    Kernel 2 s.rank →+ L.centralTorsion 2 :=
  f.hom.codRestrict (L.centralTorsion 2) (fun v => by
    change 2 • f.hom v = 0
    rw [← map_nsmul]
    rw [← map_zero f.hom]
    apply congrArg f.hom
    funext j
    exact (by decide : ∀ z : ZMod 2, 2 • z = 0) (v j))

theorem intoTorsion_inj (f : KernelFrame L (Kernel 2 s.rank)) :
    Injective (intoTorsion L s f) := fun _ _ h => f.injective (congrArg Subtype.val h)

noncomputable def piece (f : KernelFrame L (Kernel 2 s.rank)) (d : Nat) : Subgroups L :=
  (coordinatePrefix s.rank d).map (intoTorsion L s f)

theorem piece_card (f : KernelFrame L (Kernel 2 s.rank)) {d : Nat} (hd : d ≤ s.rank) :
    Nat.card ↥(piece L s f d) = 2 ^ d :=
  (Nat.card_congr ((coordinatePrefix s.rank d).equivMapOfInjective (intoTorsion L s f)
    (intoTorsion_inj L s f)).toEquiv).symm.trans (coordinatePrefix_card s.rank d hd)

theorem piece_mono (f : KernelFrame L (Kernel 2 s.rank)) : Monotone (piece L s f) :=
  fun _ _ h => AddSubgroup.map_mono (coordinatePrefix_le h)

noncomputable def fromFrame (f : KernelFrame L (Kernel 2 s.rank)) : Chain L := by
  classical
  refine ⟨s.all.toFinset.image (piece L s f), ?_, ?_, ?_⟩
  · exact ⟨_, Finset.mem_image.mpr ⟨s.rank,List.mem_toFinset.mpr s.top_mem,rfl⟩⟩
  · intro h
    obtain ⟨d,hd,he⟩ := Finset.mem_image.mp h
    have hh := piece_card L s f (s.le_rank (List.mem_toFinset.mp hd))
    rw [he, AddSubgroup.card_bot] at hh
    have hp : 0 < d := s.positive d (List.mem_toFinset.mp hd)
    have hk : 1 < 2 ^ d := Nat.one_lt_pow (by omega) (by decide)
    omega
  · intro H hH K hK _
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hK
    exact (le_total a b).imp (fun h => piece_mono L s f h) (fun h => piece_mono L s f h)

theorem fromFrame_orders (f : KernelFrame L (Kernel 2 s.rank)) :
    orders L (fromFrame L s f) = s.orders := by
  classical
  simp only [orders, fromFrame, Shape.orders, Finset.image_image]
  apply Finset.image_congr
  intro d hd
  exact piece_card L s f (s.le_rank (List.mem_toFinset.mp hd))

theorem fromFrame_eq_iff (f g : KernelFrame L (Kernel 2 s.rank)) :
    fromFrame L s f = fromFrame L s g ↔
      ∀ d ∈ s.all, piece L s f d = piece L s g d := by
  classical
  constructor
  · intro h d hd
    have he : piece L s f d ∈ (fromFrame L s g).val := by
      rw [← h]
      exact Finset.mem_image.mpr ⟨d,List.mem_toFinset.mpr hd,rfl⟩
    obtain ⟨e,he,hp⟩ := Finset.mem_image.mp he
    have hcard := congrArg (fun H : Subgroups L => Nat.card ↥H) hp
    rw [piece_card L s g (s.le_rank (List.mem_toFinset.mp he)),
      piece_card L s f (s.le_rank hd)] at hcard
    have hde : e = d := (Nat.pow_right_injective (by decide : 1 < 2)) hcard
    simpa only [hde] using hp.symm
  · intro h
    apply Subtype.ext
    exact Finset.image_congr fun d hd => h d (List.mem_toFinset.mp hd)

end NilpotentLoops.FlagProfile

namespace NilpotentLoops.FlagProfile

open FixedSystem Function

variable {X : Type} (L : Loop X) (s : Shape)

theorem subgroup_le_of_card_le [Finite X] (c : Chain L) {H K : Subgroups L}
    (hH : H ∈ c.val) (hK : K ∈ c.val) (hc : Nat.card H ≤ Nat.card K) : H ≤ K := by
  by_cases he : H = K
  · rw [he]
  rcases c.2.2.2 hH hK he with hp | hp
  · exact hp
  · exact (AddSubgroup.eq_of_le_of_card_ge hp hc).symm.le

theorem exists_fromFrame [Finite X] (c : Chain L) (hc : orders L c = s.orders) :
    ∃ f : KernelFrame L (Kernel 2 s.rank), fromFrame L s f = c := by
  classical
  let pick (d : Nat) : Subgroups L :=
    if h : ∃ H ∈ c.val, Nat.card ↥H = 2 ^ d then Classical.choose h else ⊥
  have pick_spec (d : Nat) (hd : d ∈ s.all) : pick d ∈ c.val ∧ Nat.card ↥(pick d) = 2 ^ d := by
    have hm : 2 ^ d ∈ orders L c := hc.symm ▸
      Finset.mem_image.mpr ⟨d,List.mem_toFinset.mpr hd,rfl⟩
    have h := Finset.mem_image.mp hm
    simpa only [pick, dite_eq_left h] using Classical.choose_spec h
  have ranks_le {d e : Nat} (hd : d ∈ s.all) (he : e ∈ s.all) (hde : d ≤ e) :
      pick d ≤ pick e := by
    obtain ⟨hdc,hds⟩ := pick_spec d hd
    obtain ⟨hec,hes⟩ := pick_spec e he
    apply subgroup_le_of_card_le L c hdc hec
    rw [hds,hes]
    exact Nat.pow_le_pow_right (by decide) hde
  let H := pick s.rank
  have hH : Nat.card H = 2 ^ s.rank := (pick_spec s.rank s.top_mem).2
  have below (d : Nat) (hd : d ∈ s.all) : pick d ≤ H :=
    ranks_le hd s.top_mem (s.le_rank hd)
  let _ : Module F₂ H := AddCommGroup.zmodModule (fun x => by
    exact Subtype.ext (Subtype.ext x.1.2))
  let sub (d : Nat) : Submodule F₂ H :=
    AddSubgroup.toZModSubmodule 2 ((pick d).comap H.subtype)
  let chain := s.all.map (fun d => (d, sub d))
  have hd : Descending chain := by
    unfold Descending chain
    rw [List.pairwise_map]
    have hh : s.all.Pairwise (fun a b => b ≤ a) := s.descending
    apply List.Pairwise.imp_of_mem _ hh
    intro a b ha hb hba
    exact ⟨hba,(AddSubgroup.toZModSubmodule 2).monotone
      (AddSubgroup.comap_mono (ranks_le hb ha hba))⟩
  have hs : ∀ p ∈ chain, p.1 ≤ s.rank ∧ Nat.card p.2 = 2 ^ p.1 := by
    intro p hp
    obtain ⟨d,hm,rfl⟩ := List.mem_map.mp hp
    let e : sub d ≃ pick d :=
      { toFun := fun x => ⟨x.val.val,x.property⟩
        invFun := fun x => ⟨⟨x.val,below d hm x.property⟩,x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact ⟨s.le_rank hm, (Nat.card_congr e).trans (pick_spec d hm).2⟩
  obtain ⟨a,ha⟩ := exists_adapted_chart chain.length chain (le_refl _) s.rank hH hd hs
  let f : KernelFrame L (Kernel 2 s.rank) :=
    ⟨(L.centralTorsion 2).subtype.comp (H.subtype.comp a.toAddMonoidHom),
      Subtype.val_injective.comp (Subtype.val_injective.comp a.injective)⟩
  have hpieces (d : Nat) (hd : d ∈ s.all) : piece L s f d = pick d := by
    ext x
    change (∃ v ∈ coordinatePrefix s.rank d, (intoTorsion L s f) v = x) ↔ x ∈ pick d
    have hh := ha (d,sub d) (List.mem_map.mpr ⟨d,hd,rfl⟩)
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact (hh v).mpr hv
    · intro hx
      obtain ⟨v,hv⟩ := a.surjective ⟨x,below d hd hx⟩
      refine ⟨v,(hh v).mp ?_, congrArg Subtype.val hv⟩
      change a v ∈ sub d
      rw [hv]
      exact hx
  refine ⟨f,Subtype.ext ?_⟩
  ext H'
  constructor
  · intro h
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h
    rw [hpieces d (List.mem_toFinset.mp hd)]
    exact (pick_spec d (List.mem_toFinset.mp hd)).1
  · intro h
    have hm : Nat.card H' ∈ s.orders := hc ▸
      Finset.mem_image.mpr ⟨H',h,rfl⟩
    obtain ⟨d,hd,he⟩ := Finset.mem_image.mp hm
    have hdp := List.mem_toFinset.mp hd
    have hp := pick_spec d hdp
    have hh : pick d = H' := le_antisymm
      (subgroup_le_of_card_le L c hp.1 h (by rw [hp.2,he]))
      (subgroup_le_of_card_le L c h hp.1 (by rw [hp.2,he]))
    exact Finset.mem_image.mpr ⟨d,hd,(hpieces d hdp).trans hh⟩

end NilpotentLoops.FlagProfile

namespace NilpotentLoops.FlagProfile

open FixedSystem Function

variable {X : Type} (L : Loop X) (s : Shape)

theorem piece_top (f : KernelFrame L (Kernel 2 s.rank)) :
    piece L s f s.rank = (intoTorsion L s f).range := by
  have he : coordinatePrefix s.rank s.rank = ⊤ :=
    eq_top_iff.mpr (fun _ _ => mem_full_prefix _)
  rw [piece, he, AddSubgroup.map_top]

theorem eq_iff_stabilizer (f g : KernelFrame L (Kernel 2 s.rank)) :
    fromFrame L s f = fromFrame L s g ↔
      ∃ b : flagGroup s.rank s.ranks, ∀ v,
        (intoTorsion L s f) v = (intoTorsion L s g) ((Multiplicative.toAdd b.val) v) := by
  classical
  rw [fromFrame_eq_iff]
  constructor
  · intro hp
    let ef := (coordinatePrefix s.rank s.rank).equivMapOfInjective
      (intoTorsion L s f) (intoTorsion_inj L s f)
    let eg := (coordinatePrefix s.rank s.rank).equivMapOfInjective
      (intoTorsion L s g) (intoTorsion_inj L s g)
    let all := AddEquiv.ofBijective (coordinatePrefix s.rank s.rank).subtype
      ⟨Subtype.val_injective,fun x => ⟨⟨x,mem_full_prefix x⟩,rfl⟩⟩
    have eqtop := hp s.rank s.top_mem
    let congr : piece L s f s.rank ≃+ piece L s g s.rank :=
      { toFun := fun x => ⟨x.val,eqtop ▸ x.property⟩
        invFun := fun x => ⟨x.val,eqtop.symm ▸ x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
    let b := all.symm.trans (ef.trans (congr.trans (eg.symm.trans all)))
    have hb (v : Kernel 2 s.rank) : intoTorsion L s f v = intoTorsion L s g (b v) := by
      let t := congr (ef (all.symm v))
      have he := congrArg Subtype.val (eg.apply_symm_apply t)
      change intoTorsion L s g (b v) = intoTorsion L s f (all (all.symm v)) at he
      rw [all.apply_symm_apply] at he
      exact he.symm
    refine ⟨⟨Multiplicative.ofAdd b,?_⟩,hb⟩
    intro i v
    let d := s.ranks.get i
    have hd : d ∈ s.all := List.mem_cons_of_mem _ (List.mem_reverse.mpr (List.get_mem ..))
    have mem_iff (q : KernelFrame L (Kernel 2 s.rank)) (x : Kernel 2 s.rank) :
        intoTorsion L s q x ∈ piece L s q d ↔ x ∈ coordinatePrefix s.rank d := by
      change (∃ w ∈ coordinatePrefix s.rank d, intoTorsion L s q w = intoTorsion L s q x) ↔ _
      exact ⟨fun ⟨w,hw,he⟩ => (intoTorsion_inj L s q he) ▸ hw,fun hx => ⟨x,hx,rfl⟩⟩
    change b v ∈ coordinatePrefix s.rank d ↔ v ∈ coordinatePrefix s.rank d
    rw [← mem_iff g, ← mem_iff f, ← hb, hp d hd]
  · rintro ⟨b,hb⟩ d hd
    have stable (x) : (Multiplicative.toAdd b.val) x ∈ coordinatePrefix s.rank d ↔
        x ∈ coordinatePrefix s.rank d := by
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨fun _ => mem_full_prefix _,fun _ => mem_full_prefix _⟩
      · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_reverse.mp hd)
        exact b.property i x
    ext z
    change (∃ x ∈ coordinatePrefix s.rank d, intoTorsion L s f x = z) ↔
      (∃ x ∈ coordinatePrefix s.rank d, intoTorsion L s g x = z)
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(Multiplicative.toAdd b.val) x,(stable x).mpr hx,(hb x).symm⟩
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨x,rfl⟩ := (Multiplicative.toAdd b.val).surjective y
      exact ⟨x,(stable x).mp hy,hb x⟩

theorem piece_map (f : KernelFrame L (Kernel 2 s.rank)) (e : Iso L L) (d : Nat) :
    piece L s (f.map e) d = e • piece L s f d := by
  change (coordinatePrefix s.rank d).map (intoTorsion L s (f.map e)) =
    ((coordinatePrefix s.rank d).map (intoTorsion L s f)).map (e.torsionEquiv 2).toAddMonoidHom
  rw [AddSubgroup.map_map]
  rfl

theorem fromFrame_map (f : KernelFrame L (Kernel 2 s.rank)) (e : Iso L L) :
    fromFrame L s (f.map e) = Flag.map (Flag.orderPerm (L.torsionSubgroup_mono 2) e) (fromFrame L s f) := by
  classical
  apply Subtype.ext
  change s.all.toFinset.image (piece L s (f.map e)) =
    (s.all.toFinset.image (piece L s f)).map _
  rw [Finset.map_eq_image, Finset.image_image]
  apply Finset.image_congr
  intro d _
  exact piece_map L s f e d

theorem matched_frame_iff (f g : KernelFrame L (Kernel 2 s.rank)) :
    KernelFrame.Matched (flagGroup s.rank s.ranks) f g ↔
     (Flag.orbitRel (L.torsionSubgroup_mono 2)).r (fromFrame L s f) (fromFrame L s g) := by
  rw [Flag.orbitRel_iff]
  constructor
  · rintro ⟨e,b,h⟩
    refine ⟨e,?_⟩
    rw [← fromFrame_map]
    exact (eq_iff_stabilizer L s (f.map e) g).mpr
      ⟨b,fun v => Subtype.ext (Subtype.ext (h v))⟩
  · rintro ⟨e,h⟩
    rw [← fromFrame_map] at h
    obtain ⟨b,hb⟩ := (eq_iff_stabilizer L s (f.map e) g).mp h
    exact ⟨e,b,fun v => congrArg (fun x : L.centralTorsion 2 => x.val.val) (hb v)⟩

end NilpotentLoops.FlagProfile

namespace NilpotentLoops.FlagProfile

open FixedSystem

variable {X : Type} (L : Loop X) (s : Shape)

abbrev ProfileClasses := {q : L.TwoFlagOrbits // profile L q = s.orders}

noncomputable def flagClassOf (f : KernelFrame L (Kernel 2 s.rank)) : ProfileClasses L s :=
  ⟨Quotient.mk _ (fromFrame L s f), fromFrame_orders L s f⟩

theorem flagClassOf_eq_iff (f g : KernelFrame L (Kernel 2 s.rank)) :
    flagClassOf L s f = flagClassOf L s g ↔
      KernelFrame.Matched (flagGroup s.rank s.ranks) f g := by
  rw [matched_frame_iff]
  exact ⟨fun h => Quotient.exact (congrArg Subtype.val h),
    fun h => Subtype.ext (Quotient.sound h)⟩

noncomputable def localFlagMap (f : KernelFrame.LocalClasses (flagGroup s.rank s.ranks) L) :
    ProfileClasses L s :=
  Quotient.lift (flagClassOf L s) (fun f g h => (flagClassOf_eq_iff L s f g).mpr h) f

noncomputable def localFlagEquiv [Finite X] :
    KernelFrame.LocalClasses (flagGroup s.rank s.ranks) L ≃ ProfileClasses L s := by
  apply Equiv.ofBijective (localFlagMap L s)
  constructor
  · intro a b
    exact Quotient.inductionOn₂ a b fun f g h =>
      Quotient.sound ((flagClassOf_eq_iff L s f g).mp h)
  · rintro ⟨x,hx⟩
    induction x using Quotient.inductionOn
    rename_i c
    obtain ⟨f,hf⟩ := exists_fromFrame L s c hx
    exact ⟨Quotient.mk _ f, Subtype.ext (congrArg (Quotient.mk _) hf)⟩

theorem coefficient_eq_card [Finite X] (P : Finset Nat) :
    coefficient L P = (Nat.card {q : L.TwoFlagOrbits // profile L q = P} : Int) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [coefficient]

theorem pure_eq_frames (s : Shape) :
    pure s.orders = (Nat.card (KernelFrame.Classes (flagGroup s.rank s.ranks) 24) : Int) := by
  classical
  let e := KernelFrame.localEquiv (flagGroup s.rank s.ranks) (n := 24)
  let f := Equiv.sigmaCongrRight (fun q : UnmarkedClasses 24 => localFlagEquiv (representative q) s)
  rw [← Nat.card_congr (f.symm.trans e)]
  rw [Nat.card_sigma]
  simp only [pure, coefficient_eq_card, Nat.cast_sum]

end NilpotentLoops.FlagProfile
