module

public import CookBorromean.CubeShrink
public import CookBorromean.AttachmentStub

@[expose] public section

set_option backward.isDefEq.respectTransparency false


open Set

namespace CookBorromean

noncomputable section

namespace RelativePL

def LocalTranslation {U : Set Space} (h : RelativePL U) (a b : Space) : Prop :=
  ∃ V : Set Space, IsOpen V ∧ a ∈ V ∧ EqOn h.homeo (fun x => x + (b - a)) V

theorem LocalTranslation.apply {U : Set Space} {h : RelativePL U} {a b : Space}
    (ht : h.LocalTranslation a b) : h.homeo a = b := by
  obtain ⟨V, _, ha, hh⟩ := ht
  rw [hh ha]
  change a + (b - a) = b
  abel

theorem LocalTranslation.trans {U : Set Space} {h k : RelativePL U} {a b c : Space}
    (hh : h.LocalTranslation a b) (hk : k.LocalTranslation b c) :
    (h.trans k).LocalTranslation a c := by
  have he := hh.apply
  obtain ⟨V, hV, ha, hVeq⟩ := hh
  obtain ⟨W, hW, hb, hWeq⟩ := hk
  refine ⟨V ∩ h.homeo ⁻¹' W, hV.inter (hW.preimage h.homeo.continuous),
    ⟨ha, by rwa [mem_preimage, he]⟩, ?_⟩
  intro x hx
  change k.homeo (h.homeo x) = _
  rw [hWeq hx.2, hVeq hx.1]
  change (x + (b - a)) + (c - b) = x + (c - a)
  abel

end RelativePL

private theorem exists_relocation_disjoint {ι : Type*} [Fintype ι] {U : Set Space}
    (hU : IsOpen U) (hconn : IsConnected U) (a b : ι → Space)
    (ha : ∀ i, a i ∈ U) (hb : ∀ i, b i ∈ U)
    (hai : Function.Injective a) (hbi : Function.Injective b) (hd : Disjoint (range a) (range b)) :
    ∃ h : RelativePL U, ∀ i, h.LocalTranslation (a i) (b i) := by
  classical
  let occupied (S : Finset ι) (i : ι) := if i ∈ S then b i else a i
  have hinj (S : Finset ι) : Function.Injective (occupied S) := by
    intro i j h
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · exact hbi (by simpa [occupied, hi, hj] using h)
    · have he : b i = a j := by simpa [occupied, hi, hj] using h
      exact (disjoint_left.mp hd (mem_range_self j) ⟨i, he⟩).elim
    · have he : a i = b j := by simpa [occupied, hi, hj] using h
      exact (disjoint_left.mp hd (mem_range_self i) ⟨j, he.symm⟩).elim
    · exact hai (by simpa [occupied, hi, hj] using h)
  have h (S : Finset ι) : ∃ h : RelativePL U, ∀ i, h.LocalTranslation (a i) (occupied S i) := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨RelativePL.refl U, fun i =>
        ⟨univ, isOpen_univ, mem_univ _, fun x _ => by simp [occupied, RelativePL.refl]⟩⟩
    | @insert j S hj ih =>
      obtain ⟨g, hg⟩ := ih
      let F := ⋃ i : {i // i ≠ j}, ({occupied S i.val} : Set Space)
      have hF : IsClosed F := isClosed_iUnion_of_finite fun _ => isClosed_singleton
      have hopen : IsOpen (U \ F) := hU.sdiff hF
      have hp : IsPathConnected (U \ F) := by
        simpa only [segment_same] using
          (isPathConnected_sdiff_segments
            (fun i : {i // i ≠ j} => occupied S i.val) (fun i => occupied S i.val) hU hconn)
      have hja : a j ∈ U \ F := by
        refine ⟨ha j, fun h => ?_⟩
        obtain ⟨i, hi⟩ := mem_iUnion.mp h
        have he : occupied S i.val = occupied S j := by
          simpa [occupied, hj] using (mem_singleton_iff.mp hi).symm
        exact i.property (hinj S he)
      have hjb : b j ∈ U \ F := by
        refine ⟨hb j, fun h => ?_⟩
        obtain ⟨i, hi⟩ := mem_iUnion.mp h
        have he := mem_singleton_iff.mp hi
        by_cases hi' : i.val ∈ S
        · have h := hbi (by simpa [occupied, hi'] using he : b j = b i.val)
          exact i.property h.symm
        · have h : b j = a i.val := by simpa [occupied, hi'] using he
          exact disjoint_left.mp hd (mem_range_self i.val) ⟨j, h⟩
      obtain ⟨T⟩ := SupportedTranslation.exists_transport hopen (hp.joinedIn _ hja _ hjb)
      let k : RelativePL U := ⟨T.homeo, T.affine, fun x hx => T.fixes x (fun h => hx h.1)⟩
      have hk : k.LocalTranslation (a j) (b j) :=
        ⟨Metric.ball _ T.radius, Metric.isOpen_ball, Metric.mem_ball_self T.radius_pos,
          fun x hx => T.translates x (Metric.mem_ball.mp hx).le⟩
      refine ⟨g.trans k, fun i => ?_⟩
      by_cases hi : i = j
      · subst i
        have he := hg j
        rw [show occupied S j = a j by simp [occupied, hj]] at he
        simpa [occupied] using he.trans hk
      · have he : occupied (insert j S) i = occupied S i := by simp [occupied, Finset.mem_insert, hi]
        rw [he]
        apply (hg i).trans
        have hiF : occupied S i ∈ F := mem_iUnion.mpr ⟨⟨i, hi⟩, rfl⟩
        refine ⟨T.supportᶜ, T.support_closed.isOpen_compl,
          fun h => (T.support_subset h).2 hiF, fun x hx => ?_⟩
        change T.homeo x = x + (occupied S i - occupied S i)
        rw [T.fixesOffSupport x hx, sub_self, add_zero]
  obtain ⟨g, hg⟩ := h Finset.univ
  exact ⟨g, fun i => by simpa [occupied] using hg i⟩

private theorem open_infinite {U : Set Space} (hU : IsOpen U) (h : U.Nonempty) : U.Infinite := by
  obtain ⟨x, hx⟩ := h
  let f : ℝ → Space := fun t => x + point t 0 0
  have hf : Continuous f := continuous_const.add (continuous_point continuous_id continuous_const continuous_const)
  have hi : Function.Injective f := fun a b h =>
    (add_left_cancel (congrArg (fun y : Space => y 0) h) : a = b)
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp (hU.preimage hf) 0 (by
    change x + point 0 0 0 ∈ U
    have hzero : point 0 0 0 = (0 : Space) := by apply point_ext <;> simp
    simpa only [hzero, add_zero] using hx)
  apply ((Ioo_infinite (show -r < r by linarith)).image hi.injOn).mono
  rintro _ ⟨t, ht, rfl⟩
  exact hs (by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using ht)

/-- Move finitely many distinct marked points to finitely many distinct
destinations, by exact translations on small neighborhoods of the marks. -/
theorem exists_finite_relocation {ι : Type*} [Fintype ι] {U : Set Space}
    (hU : IsOpen U) (hconn : IsConnected U) (a b : ι → Space)
    (ha : ∀ i, a i ∈ U) (hb : ∀ i, b i ∈ U)
    (hai : Function.Injective a) (hbi : Function.Injective b) :
    ∃ h : RelativePL U, ∀ i, h.LocalTranslation (a i) (b i) := by
  have hfin : (range a ∪ range b).Finite := (finite_range _).union (finite_range _)
  have hinf := (open_infinite hU hconn.nonempty).diff hfin
  obtain ⟨c, hci, hc⟩ := exists_distinct_choices (fun _ : ι => U \ (range a ∪ range b)) (fun _ => hinf)
  have h₁ : Disjoint (range a) (range c) := by
    refine disjoint_left.mpr ?_
    rintro _ hx ⟨i, rfl⟩
    exact (hc i).2 (Or.inl hx)
  have h₂ : Disjoint (range c) (range b) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨i, rfl⟩ hx
    exact (hc i).2 (Or.inr hx)
  obtain ⟨g, hg⟩ := exists_relocation_disjoint hU hconn a c ha (fun i => (hc i).1) hai hci h₁
  obtain ⟨k, hk⟩ := exists_relocation_disjoint hU hconn c b (fun i => (hc i).1) hb hci hbi h₂
  exact ⟨g.trans k, fun i => (hg i).trans (hk i)⟩

end
end CookBorromean
