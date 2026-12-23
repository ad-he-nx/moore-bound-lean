module

public import FifoFeedback.BlockProbability

@[expose] public section

set_option backward.privateInPublic true


/-!
# The one-departure cut

A cut separates the first observed gap from the clipped future schedule.
The pathwise statement here is valid even when service is zero and there
are several packets at the same normalized time.
-/

namespace FifoFeedback

open scoped BigOperators ENNReal

def dropFirst {n : ℕ} (a : Block (n + 1)) : Block n := fun i => a i.succ

@[simp] theorem dropFirst_cons {n : ℕ} (x : ℕ) (b : Block n) :
    dropFirst (Fin.cons x b : Block (n + 1)) = b := by
  funext i
  simp [dropFirst]

def clipAfterFirst {n : ℕ} (a : Block (n + 1)) (y : ℕ) : Block n :=
  fun i => a i.succ - y

theorem clipAfterFirst_mono {n : ℕ} {a : Block (n + 1)} (ha : Monotone a) (y : ℕ) :
    Monotone (clipAfterFirst a y) := by
  intro i j hij
  exact Nat.sub_le_sub_right (ha (show i.succ ≤ j.succ from Nat.succ_le_succ hij)) y

private theorem extendBlock_at {n : ℕ} (v : Block n) {i : ℕ} (hi : i < n) :
    extendBlock v i = v ⟨i, hi⟩ := dif_pos hi

theorem departureBlock_first {n : ℕ} (a s : Block (n + 1)) :
    departureBlock a s 0 = a 0 + s 0 := by
  rw [departureBlock_recurrence]
  simp [previous]

theorem departureGaps_departureBlock {n : ℕ} (a s : Block n) (i : Fin n) :
    departureGaps (departureBlock a s) i =
      departure (extendBlock a) (extendBlock s) (i + 1) -
        departure (extendBlock a) (extendBlock s) i := by
  simp only [departureGaps, serviceVector, zero_le, max_eq_right, previous_departureBlock]
  rfl

theorem clipped_departure {n : ℕ} (a s : Block (n + 1)) {j : ℕ} (hj : j ≤ n) :
    departure (extendBlock (clipAfterFirst a (a 0 + s 0))) (extendBlock (dropFirst s)) j =
      departure (extendBlock a) (extendBlock s) (1 + j) - (a 0 + s 0) := by
  have hfirst : departure (extendBlock a) (extendBlock s) 1 = a 0 + s 0 :=
    departureBlock_first a s
  rw [← hfirst]
  rw [← departure_residual]
  apply departure_congr_prefix
  · intro i hi
    unfold residualArrivals
    rw [extendBlock_at _ (show i < n by omega), extendBlock_at _ (show 1 + i < n + 1 by omega)]
    unfold clipAfterFirst
    exact congrArg (fun k : Fin (n + 1) => a k - _) (Fin.ext (Nat.add_comm i 1))
  · intro i hi
    rw [extendBlock_at _ (show i < n by omega), extendBlock_at _ (show 1 + i < n + 1 by omega)]
    unfold dropFirst
    exact congrArg s (Fin.ext (Nat.add_comm i 1))

theorem departureGaps_clipAfterFirst {n : ℕ} (a s : Block (n + 1)) :
    departureGaps (departureBlock a s) =
      Fin.cons (a 0 + s 0)
        (departureGaps (departureBlock (clipAfterFirst a (a 0 + s 0)) (dropFirst s))) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Fin.cons_zero, departureGaps_departureBlock]
    simp only [Fin.val_zero, Nat.zero_add, departure_zero, Nat.sub_zero]
    exact departureBlock_first a s
  · rw [Fin.cons_succ, departureGaps_departureBlock, departureGaps_departureBlock,
      clipped_departure a s j.isLt, clipped_departure a s j.isLt.le]
    have hfirst : departure (extendBlock a) (extendBlock s) 1 = a 0 + s 0 :=
      departureBlock_first a s
    have hmono := departure_mono (extendBlock a) (extendBlock s)
      (show 1 ≤ 1 + j.val by omega)
    rw [hfirst] at hmono
    let d := departure (extendBlock a) (extendBlock s)
    change d (j.val + 1 + 1) - d (j.val + 1) =
      (d (1 + (j.val + 1)) - (a 0 + s 0)) - (d (1 + j.val) - (a 0 + s 0))
    calc
      _ = d (1 + (j.val + 1)) - d (1 + j.val) := by
        exact congrArg₂ Nat.sub (congrArg d (by omega)) (congrArg d (Nat.add_comm _ _))
      _ = _ := by
        change a 0 + s 0 ≤ d (1 + j.val) at hmono
        omega

private theorem cons_dropFirst {n : ℕ} (v : Block (n + 1)) :
    Fin.cons (v 0) (dropFirst v) = v :=
  Fin.cons_self_tail v

theorem iidBlock_cons (p : PMF ℕ) (n : ℕ) :
    iidBlock p (n + 1) = p.bind (fun x => (iidBlock p n).map (Fin.cons x)) := by
  classical
  ext v
  rw [iidBlock_apply, Fin.prod_univ_succ, PMF.bind_apply]
  have h (x : ℕ) :
      ((iidBlock p n).map (Fin.cons x)) v =
        if x = v 0 then iidBlock p n (dropFirst v) else 0 := by
    rw [PMF.map_apply]
    by_cases hx : x = v 0
    · subst x
      rw [if_pos rfl, tsum_eq_single (dropFirst v), cons_dropFirst, if_pos rfl]
      intro a ha
      rw [if_neg]
      intro heq
      exact ha (by simpa only [dropFirst_cons] using (congrArg dropFirst heq).symm)
    · rw [if_neg hx]
      apply ENNReal.tsum_eq_zero.mpr
      intro a
      rw [if_neg]
      intro heq
      exact hx (by simpa using (congrFun heq (0 : Fin (n + 1))).symm)
  simp_rw [h, mul_ite, mul_zero]
  rw [tsum_eq_single (v 0)]
  · simp [iidBlock_apply, dropFirst]
  · intro x hx
    rw [if_neg hx]

noncomputable def productLaw {α β : Type*} (p : PMF α) (q : PMF β) : PMF (α × β) :=
  p.bind (fun x => q.map (Prod.mk x))

theorem map_mk_apply {α β : Type*} [DecidableEq α] (q : PMF β) (a x : α) (y : β) :
    (q.map (Prod.mk a)) (x, y) = if x = a then q y else 0 := by
  classical
  rw [PMF.map_apply]
  by_cases h : x = a
  · subst x
    rw [if_pos rfl, tsum_eq_single y]
    · simp
    · intro b hb
      simp [Ne.symm hb]
  · simp [h]

theorem productLaw_apply {α β : Type*} (p : PMF α) (q : PMF β) (x : α) (y : β) :
    productLaw p q (x, y) = p x * q y := by
  classical
  rw [productLaw, PMF.bind_apply]
  simp_rw [map_mk_apply, mul_ite, mul_zero]
  rw [tsum_eq_single x]
  · simp
  · intro a ha
    rw [if_neg (Ne.symm ha)]

/-- Joint law of the first departure and the clipped arrival prefix. -/
noncomputable def residualLaw {n : ℕ} (p : PMF ℕ) (α : PMF (Block (n + 1))) :
    PMF (ℕ × Block n) :=
  α.bind (fun a => p.map (fun s => (a 0 + s, clipAfterFirst a (a 0 + s))))

private noncomputable def markedDeparture {n : ℕ} (p : PMF ℕ) (J : PMF (ℕ × Block n)) :
    PMF (ℕ × Block n) :=
  J.bind (fun x => (serviceTransition p x.2).map (Prod.mk x.1))

private noncomputable def markedGap {n : ℕ} (p : PMF ℕ) (J : PMF (ℕ × Block n)) :
    PMF (ℕ × Block n) :=
  (markedDeparture p J).map (fun x => (x.1, departureGaps x.2))

private theorem markedGap_eq {n : ℕ} (p : PMF ℕ) (J : PMF (ℕ × Block n)) :
    markedGap p J = J.bind (fun x => ((serviceTransition p x.2).map departureGaps).map (Prod.mk x.1)) := by
  rw [markedGap, markedDeparture, PMF.map_bind]
  congr 1
  funext x
  rw [PMF.map_comp, PMF.map_comp]
  rfl

private theorem markedDeparture_apply {n : ℕ} (p : PMF ℕ) (J : PMF (ℕ × Block n))
    (y : ℕ) (d : Block n) :
    markedDeparture p J (y, d) = ∑ a ∈ Finset.Iic d, J (y, a) * serviceTransition p a d := by
  classical
  rw [markedDeparture, PMF.bind_apply, ENNReal.tsum_prod']
  simp_rw [map_mk_apply, mul_ite, mul_zero]
  rw [tsum_eq_single y]
  · simp only [if_true]
    apply tsum_eq_sum
    intro a ha
    rw [serviceTransition_eq_zero_of_not_le p (fun h => ha (Finset.mem_Iic.mpr h)), mul_zero]
  · intro x hx
    simp [Ne.symm hx]

private theorem markedGap_inj {n : ℕ} {p : PMF ℕ} (h₀ : p 0 ≠ 0)
    {J J' : PMF (ℕ × Block n)}
    (hJ : ∀ x ∈ J.support, Monotone x.2) (hJ' : ∀ x ∈ J'.support, Monotone x.2)
    (hgap : markedGap p J = markedGap p J') : J = J' := by
  classical
  let recover := fun x : ℕ × Block n => (x.1, departureBlock (fun _ => 0) x.2)
  have hr (L : PMF (ℕ × Block n)) : (markedGap p L).map recover = markedDeparture p L := by
    rw [markedGap, PMF.map_comp]
    conv_rhs => rw [← PMF.map_id (markedDeparture p L)]
    apply pmf_map_congr_support
    rintro ⟨y, d⟩ hx
    change (y, departureBlock (fun _ => 0) (departureGaps d)) = (y, d)
    congr 1
    apply departures_of_gaps
    obtain ⟨a, -, ha⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
    obtain ⟨b, hb, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
    have hb' : b = d := congrArg Prod.snd heq
    subst b
    by_contra! hd
    exact hb (serviceTransition_eq_zero_of_not_mono _ _ hd)
  have heq : markedDeparture p J = markedDeparture p J' := by
    rw [← hr J, ← hr J', hgap]
  ext ⟨y, a⟩
  have hreal (L : PMF (ℕ × Block n)) (d : Block n) :
      (markedDeparture p L (y, d)).toReal =
        outputWeights (fun k => (p k).toReal) (fun a => (L (y, a)).toReal) d := by
    rw [markedDeparture_apply, outputWeights, ENNReal.toReal_sum]
    · simp_rw [ENNReal.toReal_mul, serviceTransition_toReal]
    · intro b _
      exact ENNReal.mul_ne_top (L.apply_ne_top _) ((serviceTransition p b).apply_ne_top _)
  have hz (L : PMF (ℕ × Block n)) (hL : ∀ x ∈ L.support, Monotone x.2)
      (b : Block n) (hb : ¬Monotone b) : (L (y, b)).toReal = 0 := by
    have hn : (y, b) ∉ L.support := fun h => hb (hL _ h)
    simp [(L.apply_eq_zero_iff (y, b)).mpr hn]
  have hinj : (fun a => (J (y, a)).toReal) = fun a => (J' (y, a)).toReal :=
    outputWeights_inj (ENNReal.toReal_ne_zero.mpr ⟨h₀, p.apply_ne_top _⟩)
      (hz J hJ) (hz J' hJ') (fun d _ => by rw [← hreal J, ← hreal J', heq])
  exact (ENNReal.toReal_eq_toReal_iff' (J.apply_ne_top _) (J'.apply_ne_top _)).mp (congrFun hinj a)

private theorem markedGap_product {n : ℕ} (p q : PMF ℕ) (α : PMF (Block n)) :
    markedGap p (productLaw q α) = productLaw q (gapOutput p α) := by
  simp only [markedGap_eq, productLaw, PMF.bind_bind, PMF.bind_map, Function.comp_def, gapOutput,
    blockOutput, PMF.map_bind]

private theorem markedGap_residual {n : ℕ} (p : PMF ℕ) (α : PMF (Block (n + 1))) :
    (markedGap p (residualLaw p α)).map (fun x => Fin.cons x.1 x.2) = gapOutput p α := by
  simp only [markedGap_eq, residualLaw, PMF.bind_bind, PMF.bind_map, Function.comp_def,
    serviceTransition, PMF.map_bind, PMF.map_comp, gapOutput, blockOutput]
  congr 1
  funext a
  rw [iidBlock_cons, PMF.map_bind]
  congr 1
  funext s
  rw [PMF.map_comp]
  congr 1
  funext b
  simp only [Function.comp_apply, departureGaps_clipAfterFirst, Fin.cons_zero]
  rfl

theorem gapOutput_dropFirst {n : ℕ} (p : PMF ℕ) (α : PMF (Block (n + 1))) :
    (gapOutput p α).map dropFirst = gapOutput p ((residualLaw p α).map Prod.snd) := by
  rw [← markedGap_residual p α, PMF.map_comp]
  simp only [Function.comp_def, dropFirst_cons, markedGap_eq, PMF.map_bind, PMF.map_comp,
    gapOutput, blockOutput, PMF.bind_map]

private theorem iidBlock_split_map (p : PMF ℕ) (n : ℕ) :
    (productLaw p (iidBlock p n)).map (fun x => Fin.cons x.1 x.2) = iidBlock p (n + 1) := by
  rw [iidBlock_cons, productLaw, PMF.map_bind]
  congr 1
  funext x
  rw [PMF.map_comp]
  rfl

theorem gapOutput_of_residualLaw_product {n : ℕ} {p q : PMF ℕ}
    {α : PMF (Block (n + 1))} {β : PMF (Block n)}
    (hres : residualLaw p α = productLaw q β)
    (hout : gapOutput p β = iidBlock q n) :
    gapOutput p α = iidBlock q (n + 1) := by
  rw [← markedGap_residual, hres, markedGap_product, hout, iidBlock_split_map]

/-- Exact product output on consecutive block lengths forces the clipped
arrival prefix to have the shorter realizing law, independently of the
first departure gap. -/
theorem residualLaw_eq_product {n : ℕ} {p q : PMF ℕ} (h₀ : p 0 ≠ 0)
    {α : PMF (Block (n + 1))} {β : PMF (Block n)} (hα : Ordered α) (hβ : Ordered β)
    (hαout : gapOutput p α = iidBlock q (n + 1)) (hβout : gapOutput p β = iidBlock q n) :
    residualLaw p α = productLaw q β := by
  apply markedGap_inj h₀
  · intro x hx
    obtain ⟨a, ha, hm⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
    obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
    exact clipAfterFirst_mono (hα a ha) _
  · rintro ⟨y, d⟩ hx
    apply hβ
    intro hd
    exact hx (by rw [productLaw_apply, hd, mul_zero])
  · have h :
        (markedGap p (residualLaw p α)).map (fun x => (Fin.cons x.1 x.2 : Block (n + 1))) =
          (markedGap p (productLaw q β)).map (fun x => (Fin.cons x.1 x.2 : Block (n + 1))) := by
      rw [markedGap_residual, hαout, markedGap_product, hβout, iidBlock_split_map]
    have heq := congrArg (PMF.map (fun v : Block (n + 1) => (v 0, dropFirst v))) h
    simp only [PMF.map_comp, Function.comp_def, Fin.cons_zero, dropFirst_cons,
      Prod.mk.eta] at heq
    change (markedGap p (residualLaw p α)).map id = (markedGap p (productLaw q β)).map id at heq
    simpa only [PMF.map_id] using heq

end FifoFeedback
