module

public import CookBorromean.TripleModelObstruction
public import CookBorromean.StationaryIteration

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


/-! In the Borromean model a contraction of one component would let the
other two contract in their spanning disks. -/

open Set
open scoped Topology

namespace CookBorromean

noncomputable section

set_option maxHeartbeats 1000000

abbrev constLoop (p : Space) : Loop := ContinuousMap.const Circle p

namespace LinkHomotopy

def withFirst {n : ℕ} {L U : Fin n → Loop} (H : LinkHomotopy L U)
    {f g : Loop} (G : ContinuousMap.Homotopy f g)
    (hD : ∀ i t, Disjoint (range fun s => G (t, s)) (range fun s => H.component i (t, s))) :
    LinkHomotopy (Fin.cases f L) (Fin.cases g U) where
  component i := Fin.cases G H.component i
  disjointAt t i j hij := by
    revert hij
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro hij
    · exact (hij rfl).elim
    · exact hD j' t
    · exact (hD i' t).symm
    · exact H.disjointAt t (fun e => hij (congrArg Fin.succ e))

def mapInjective {ι : Type*} {L U : ι → Loop} (H : LinkHomotopy L U)
    (f : C(Space, Space)) (hf : Function.Injective f) :
    LinkHomotopy (fun i => f.comp (L i)) (fun i => f.comp (U i)) where
  component i := (ContinuousMap.Homotopy.refl f).comp (H.component i)
  disjointAt t i j hij := by
    apply disjoint_left.mpr
    rintro _ ⟨s, rfl⟩ ⟨u, he⟩
    exact disjoint_left.mp (H.disjointAt t hij) (mem_range_self s) ⟨u, hf he⟩

def changeEnds {ι : Type*} {L U L' U' : ι → Loop} (H : LinkHomotopy L U)
    (hL : L = L') (hU : U = U') : LinkHomotopy L' U' := by
  subst L'
  subst U'
  exact H

end LinkHomotopy

namespace Borromean

private abbrev withFirst (f : Loop) (L : Fin 2 → Loop) : Fin 3 → Loop := Fin.cases f L

private theorem disk_coord_le (i k : Fin 3) {x : Space} (hx : x ∈ disk i) : |x k| ≤ 2 := by
  change x (normalAxis i) = 0 ∧
    (x (majorAxis i) / 2) ^ 2 + x (minorAxis i) ^ 2 ≤ 1 at hx
  have ha : |x (majorAxis i)| ≤ 2 := abs_le.mpr ⟨by nlinarith [hx.2, sq_nonneg (x (minorAxis i))],
    by nlinarith [hx.2, sq_nonneg (x (minorAxis i))]⟩
  have hb : |x (minorAxis i)| ≤ 2 := abs_le.mpr ⟨by nlinarith [hx.2, sq_nonneg (x (majorAxis i) / 2)],
    by nlinarith [hx.2, sq_nonneg (x (majorAxis i) / 2)]⟩
  have he : k = normalAxis i ∨ k = majorAxis i ∨ k = minorAxis i := by
    fin_cases i <;> fin_cases k <;> decide
  rcases he with rfl | rfl | rfl
  · simp [hx.1]
  · exact ha
  · exact hb

private theorem pair_avoiding_path (i : Fin 3) (p : Space)
    (hp : p ∉ range (model i) ∪ range (model (missedDisk i))) :
    ∃ q : Space, (∀ k : Fin 2, q ∉ ![disk i, disk (missedDisk i)] k) ∧
      Nonempty (Iteration.AvoidingHomotopy (range (model i) ∪ range (model (missedDisk i)))
        (constLoop p) (constLoop q)) := by
  let j := missedDisk i
  let U : Set Space := range (model i) ∪ range (model j)
  have hU : IsClosed U := ((isCompact_range (model i).continuous).union
    (isCompact_range (model j).continuous)).isClosed
  have hpU : p ∈ Uᶜ := hp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU.isOpen_compl p hpU
  let a := normalAxis i
  let b := normalAxis j
  let d : Fin 3 := majorAxis i
  have hda : d ≠ a := (by decide : ∀ i : Fin 3, majorAxis i ≠ normalAxis i) i
  have hdb : d ≠ b := (by decide : ∀ i : Fin 3, majorAxis i ≠ normalAxis (missedDisk i)) i
  let B : Set ℝ := {-p a, -p b}
  have hB : B.Finite := (finite_singleton _).insert _
  have hn := (Ioo_infinite (show 0 < r / 4 by positivity)).diff hB
  obtain ⟨ε, hε, hεB⟩ := hn.nonempty
  let u := p + ε • Blocking.diagonal
  have hu (k : Fin 3) : u k = p k + ε := by
    have hh : Blocking.diagonal k = 1 := by fin_cases k <;> rfl
    simp [u, PiLp.add_apply, PiLp.smul_apply, hh]
  have hua : u a ≠ 0 := by
    rw [hu]
    intro h
    exact hεB (Or.inl (eq_neg_of_add_eq_zero_right h))
  have hub : u b ≠ 0 := by
    rw [hu]
    intro h
    exact hεB (Or.inr (eq_neg_of_add_eq_zero_right h))
  have hud : dist u p < r := by
    rw [dist_eq_norm, show u - p = ε • Blocking.diagonal by simp [u],
      norm_smul, Real.norm_eq_abs, abs_of_pos hε.1]
    exact (mul_le_mul_of_nonneg_left Blocking.norm_diagonal hε.1.le).trans_lt (by linarith [hε.2])
  let w : Space := EuclideanSpace.single d (1 : ℝ)
  let q : Space := u + (3 - u d) • w
  have hqa : q a = u a := by simp [q, w, PiLp.add_apply, PiLp.smul_apply,
    PiLp.single_apply, Ne.symm hda]
  have hqb : q b = u b := by simp [q, w, PiLp.add_apply, PiLp.smul_apply,
    PiLp.single_apply, Ne.symm hdb]
  have hqd : q d = 3 := by simp [q, w, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply]
  have havoid (k : Fin 3) : q ∉ disk k := by
    intro hm
    have hh := disk_coord_le k d hm
    rw [hqd] at hh
    norm_num at hh
  refine ⟨q, fun k => by fin_cases k <;> exact havoid _, ⟨?_⟩⟩
  let G := straightHomotopy (constLoop p) (constLoop u)
  have hG (z : unitInterval × Circle) : G z ∉ U := by
    apply hball
    rw [Metric.mem_ball]
    have hmem : G z ∈ Metric.closedBall p (dist u p) :=
      straightHomotopy_mem_closedBall (f := constLoop p) (g := constLoop u)
        z.1 z.2 (Metric.mem_closedBall_self dist_nonneg) (Metric.mem_closedBall.mpr le_rfl)
    exact (Metric.mem_closedBall.mp hmem).trans_lt hud
  have hH : Iteration.AvoidingHomotopy U (constLoop u) (constLoop q) := by
    refine ⟨straightHomotopy _ _, fun z hz => ?_⟩
    have he (k : Fin 3) (h : q k = u k) :
        straightHomotopy (constLoop u) (constLoop q) z k = u k := by
      change ((1 - z.1.val) • (u - q) + q) k = _
      simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, h]
    rcases hz with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact hua ((he a hqa).symm.trans ((congrArg (fun x : Space => x a) hs).symm.trans (model_normal i s)))
    · exact hub ((he b hqb).symm.trans ((congrArg (fun x : Space => x b) hs).symm.trans (model_normal j s)))
  exact (Iteration.AvoidingHomotopy.mk G hG).trans hH

theorem model_forbids_one_contraction (k : Fin 3) (p : Space)
    (H : LinkHomotopy model (Function.update model k (constLoop p))) : False := by
  let i := missedDisk k
  let j := missedDisk i
  have hki : k ≠ i := (by decide : ∀ x : Fin 3, x ≠ missedDisk x) k
  have hkj : k ≠ j := (by decide : ∀ x : Fin 3, x ≠ missedDisk (missedDisk x)) k
  have hij : i ≠ j := (by decide : ∀ x : Fin 3, x ≠ missedDisk x) i
  let σ₀ : Fin 3 → Fin 3 := ![k, i, j]
  have hσ₀ : Function.Injective σ₀ := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [σ₀, Ne.symm hki, Ne.symm hkj, Ne.symm hij]
  let σ : Fin 3 ≃ Fin 3 := Equiv.ofBijective σ₀ ⟨hσ₀, Finite.injective_iff_surjective.mp hσ₀⟩
  let L : Fin 2 → Loop := ![model i, model j]
  have hL : (Function.update model k (constLoop p)) ∘ σ = withFirst (constLoop p) L := by
    funext a
    fin_cases a
    · change Function.update model k (constLoop p) k = constLoop p
      exact Function.update_self _ _ _
    · change Function.update model k (constLoop p) i = model i
      exact Function.update_of_ne hki.symm _ _
    · change Function.update model k (constLoop p) j = model j
      exact Function.update_of_ne hkj.symm _ _
  have H' : LinkHomotopy (model ∘ σ) (withFirst (constLoop p) L) :=
    (LinkHomotopy.reindex H σ).changeEnds rfl hL
  have hp : p ∉ range (model i) ∪ range (model j) := by
    have h₁ := H'.disjointAt 1 (by decide : (0 : Fin 3) ≠ 1)
    have h₂ := H'.disjointAt 1 (by decide : (0 : Fin 3) ≠ 2)
    simp only [ContinuousMap.Homotopy.apply_one] at h₁ h₂
    exact fun h => h.elim (disjoint_left.mp h₁ (mem_range_self 1))
      (disjoint_left.mp h₂ (mem_range_self 1))
  obtain ⟨q, hq, ⟨G⟩⟩ := pair_avoiding_path i p hp
  let J : LinkHomotopy (withFirst (constLoop p) L) (withFirst (constLoop q) L) :=
    (LinkHomotopy.refl L (by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first | contradiction | exact model_disjoint hij | exact model_disjoint hij.symm)).withFirst
      G.homotopy (by
        intro a t
        apply disjoint_left.mpr
        rintro _ ⟨s, rfl⟩ hm
        apply G.avoids (t, s)
        fin_cases a
        · exact Or.inl hm
        · exact Or.inr hm)
  obtain ⟨c, _, K, hK⟩ := model_pair_contracts_in_disks i
  let N := K.withFirst (ContinuousMap.Homotopy.refl (constLoop q)) (by
    intro a t
    apply disjoint_left.mpr
    rintro _ ⟨s, rfl⟩ ⟨u, hu⟩
    change K.component a (t, u) = q at hu
    exact hq a (hu ▸ hK a t u))
  let F := LinkHomotopy.reindex (H'.trans (J.trans N)) σ.symm
  have hstart : (model ∘ σ) ∘ σ.symm = model := by funext a; simp
  let centers : Fin 3 → Space := Fin.cases q c
  have hend : withFirst (constLoop q) (fun a => constLoop (c a)) ∘ σ.symm =
      fun a => constLoop (centers (σ.symm a)) := by
    funext a
    change withFirst (constLoop q) (fun a => constLoop (c a)) (σ.symm a) =
      constLoop (centers (σ.symm a))
    generalize σ.symm a = b
    fin_cases b <;> rfl
  exact model_does_not_contract _ ⟨F.changeEnds hstart hend⟩

/-- Transfer a contraction with two fixed companions back to the model. -/
theorem no_model_of_first_contraction {L : Fin 3 → Loop} {p : Space}
    (H : LinkHomotopy L (Function.update L 0 (constLoop p))) : ¬ IsModelPlacement L := by
  rintro ⟨A, g, σ, e, hA⟩
  let f : C(Space, Space) := ⟨fun x => g.symm (A.toHomeomorph (1, x)).2,
    g.symm.continuous.comp (continuous_snd.comp
      (A.toHomeomorph.continuous.comp (continuous_const.prodMk continuous_id)))⟩
  have hf : Function.Injective f := by
    intro x y he
    have he' := g.symm.injective he
    have hh := A.toHomeomorph.injective (Prod.ext
      ((A.preservesTime 1 x).trans (A.preservesTime 1 y).symm) he')
    exact congrArg Prod.snd hh
  let J := LinkHomotopy.reindex (LinkHomotopy.reparametrize (H.mapInjective f hf)
    (fun i => (e i).symm)) σ.symm
  have hs : (fun i => (f.comp (L (σ.symm i))).comp
      (⟨(e (σ.symm i)).symm, (e (σ.symm i)).symm.continuous⟩ : C(Circle, Circle))) = model := by
    funext i
    apply ContinuousMap.ext
    intro s
    change g.symm (A.toHomeomorph (1, L (σ.symm i) ((e (σ.symm i)).symm s))).2 = model i s
    rw [hA, g.symm_apply_apply, σ.apply_symm_apply, Homeomorph.apply_symm_apply]
  have ht : (fun i => (f.comp (Function.update L 0 (constLoop p) (σ.symm i))).comp
      (⟨(e (σ.symm i)).symm, (e (σ.symm i)).symm.continuous⟩ : C(Circle, Circle))) =
      Function.update model (σ 0) (constLoop (f p)) := by
    funext i
    by_cases hi : i = σ 0
    · subst i
      rw [σ.symm_apply_apply, Function.update_self, Function.update_self]
      rfl
    · have hi' : σ.symm i ≠ 0 := fun he => hi (by rw [← he, σ.apply_symm_apply])
      rw [Function.update_of_ne hi, Function.update_of_ne hi']
      exact congrFun hs i
  exact model_forbids_one_contraction (σ 0) (f p) (J.changeEnds hs ht)

end Borromean
end
end CookBorromean
