module

public import NilpotentLoops.RoundFiveEval
public import NilpotentLoops.RankCertificates

/-! Rigidity of the towers over the order-six base K₂. -/

@[expose] public section

namespace NilpotentLoops.Tower

variable {X : Type} {Q : Loop X}

def AdditiveBit {Y : Type} (L : Loop Y) (s : Y → Bit) : Prop :=
  ∀ x y, s (L.mul x y) = s x + s y

theorem extensionBit_fiber {h : Cochain Q Bit} {t : Points X → Bit}
    (ht : AdditiveBit h.extension t) (x : X) (a : Bit) :
    t (x,a) = t (Q.one,a) + t (x,0) := by
  have he := ht (Q.one,a) (x,0)
  simpa only [Cochain.extension_mul, Q.one_mul, add_zero, Cochain.eval_one_left] using he

/-- A homomorphism to C₂ that is nonzero on the lower kernel would split
the extension. If the base has nontrivial center, that violates exactness. -/
theorem extensionBit_factors (h : Lower Q) (z : X) (hz : Q.Central z) (hne : z ≠ Q.one)
    (t : Points X → Bit) (ht0 : t (Q.one,0) = 0) (ht : AdditiveBit h.1.extension t) :
    (∀ x a, t (x,a) = t (x,0)) ∧ AdditiveBit Q (fun x => t (x,0)) := by
  have hzero : t (Q.one,1) = 0 := by
    rcases bit_cases (t (Q.one,1)) with he | he
    · exact he
    · exfalso
      have hf (x : X) (a : Bit) : t (x,a) = a + t (x,0) := by
        rw [extensionBit_fiber ht]
        rcases bit_cases a with rfl | rfl
        · rw [ht0]
        · rw [he]
      let e : Iso h.1.extension (referenceLaw Q) := {
        toEquiv := {
          toFun x := (x.1,t x)
          invFun x := (x.1,x.2 + t (x.1,0))
          left_inv := by
            rintro ⟨x,a⟩
            change (x,t (x,a) + t (x,0)) = (x,a)
            rw [hf, add_assoc, bit_add_self, add_zero]
          right_inv := by
            rintro ⟨x,a⟩
            change (x,t (x,a + t (x,0))) = (x,a)
            rw [hf, add_assoc, bit_add_self, add_zero] }
        map_one := Prod.ext rfl ht0
        map_mul x y := by
          change (Q.mul x.1 y.1, t (h.1.extension.mul x y)) =
            (Q.mul x.1 y.1, t x + t y + 0)
          rw [add_zero, ht x y] }
      have hcen : (referenceLaw Q).Central (z,0) := by
        exact (central_iff _ _).mpr ⟨hz, fun _ => rfl, fun _ _ => ⟨rfl,rfl,rfl⟩⟩
      have hz' := (e.symm.central_iff (z,0)).mpr hcen
      exact hne ((h.2 (e.symm (z,0))).mp hz')
  have hf (x : X) (a : Bit) : t (x,a) = t (x,0) := by
    rw [extensionBit_fiber ht]
    rcases bit_cases a with rfl | rfl
    · rw [ht0, zero_add]
    · rw [hzero, zero_add]
  refine ⟨hf, fun x y => ?_⟩
  have hmul := ht (x,0) (y,0)
  change t (Q.mul x y, 0 + 0 + h.1.eval x y) = _ at hmul
  rwa [hf (Q.mul x y)] at hmul

/-- For a base with trivial automorphism group and no nonzero homomorphism
to C₂, any exact lower extension makes the tower action free. -/
theorem relabeling_eq_one_of_fixed
    (ha : ∀ p : Iso Q Q, p = 1)
    (hb : ∀ s, AdditiveBit Q s → ∀ x, s x = 0)
    (z : X) (hz : Q.Central z) (hne : z ≠ Q.one)
    (r : Relabeling Q) (a : Data Q) (hr : r • a = a) : r = 1 := by
  obtain ⟨hl,hu⟩ := (fixed_iff r a).mp hr
  have hp := ha r.lower.p
  have hs : AdditiveBit Q r.lower.shift := by
    intro x y
    have hf := hl x y
    rw [hp, Iso.one_apply, Iso.one_apply, sub_self] at hf
    linear_combination -hf
  have he : r.lower = 1 := by
    apply Relabel.apply_injective
    funext x
    change r.lower.apply x = (1 : Relabel.All Q Bit).apply x
    rw [Relabel.one_apply]
    change (r.lower.p x.1, r.lower.kernel x.2 + r.lower.shift x.1) = x
    rw [hp, Iso.one_apply, relabel_kernel, hb _ hs, add_zero]
  have hu' : AdditiveBit a.1.1.extension r.upper := by
    intro x y
    have hf := hu x y
    rw [he, Relabel.one_apply, Relabel.one_apply, sub_self] at hf
    linear_combination -hf
  obtain ⟨hf,hu₀⟩ := extensionBit_factors a.1 z hz hne r.upper r.upper_one hu'
  apply Relabeling.apply_injective
  funext x
  change r.apply x = (1 : Relabeling Q).apply x
  rw [Relabeling.one_apply]
  change (r.lower.apply x.1, x.2 + r.upper x.1) = x
  rw [he, Relabel.one_apply, hf x.1.1 x.1.2, hb _ hu₀, add_zero, Prod.eta]

end NilpotentLoops.Tower

namespace NilpotentLoops.RoundFive

open Tower FixedSystem

set_option maxHeartbeats 800000
set_option maxRecDepth 20000

private def k2Candidate (v : Fin 6) : Fin 6 → Fin 6 :=
  ![0, 1, v, k2.mul 1 v, k2.mul v v, k2.mul 1 (k2.mul v v)]

private theorem k2Aut_trivial (p : Iso k2 k2) : p = 1 := by
  have h₀ : p 0 = 0 := p.map_one
  have hz : k2.Central (p 1) := (p.central_iff 1).mpr (by decide)
  have hcenter : ∀ x : Fin 6, k2.Central x → x = 0 ∨ x = 1 := by decide
  have h₁ : p 1 = 1 := (hcenter _ hz).resolve_left (fun he =>
    (by decide : (1 : Fin 6) ≠ 0) (p.toEquiv.injective (he.trans h₀.symm)))
  have hc (x : Fin 6) : p x = k2Candidate (p 2) x := by
    fin_cases x
    · exact h₀
    · exact h₁
    · rfl
    · have h := p.map_mul 1 2
      change p 3 = k2.mul (p 1) (p 2) at h
      rwa [h₁] at h
    · exact p.map_mul 2 2
    · have h := p.map_mul 1 4
      change p 5 = k2.mul (p 1) (p 4) at h
      have h₄ : p 4 = k2.mul (p 2) (p 2) := p.map_mul 2 2
      rw [h₁, h₄] at h
      exact h
  have key : ∀ v : Fin 6,
      (∀ x y, k2Candidate v (k2.mul x y) = k2.mul (k2Candidate v x) (k2Candidate v y)) →
      v = 2 := by decide
  have h₂ := key (p 2) (fun x y => by simpa only [← hc] using p.map_mul x y)
  apply Relabel.iso_ext
  intro x
  rw [hc, h₂, Iso.one_apply]
  exact (by decide : ∀ x : Fin 6, k2Candidate 2 x = x) x

theorem k2Aut_card : Nat.card (Iso k2 k2) = 1 :=
  Nat.card_eq_one_iff_exists.mpr ⟨1, k2Aut_trivial⟩

private theorem k2Hom_zero (t : Fin 6 → Bit) (ht : AdditiveBit k2 t) (x : Fin 6) : t x = 0 := by
  have h₀ := ht 0 0
  change t 0 = t 0 + t 0 at h₀
  rw [bit_add_self] at h₀
  have h₄ := ht 2 2
  change t 4 = t 2 + t 2 at h₄
  rw [bit_add_self] at h₄
  have h₂ := ht 2 4
  change t 0 = t 2 + t 4 at h₂
  rw [h₀, h₄, add_zero] at h₂
  have h₁ := ht 4 2
  change t 1 = t 4 + t 2 at h₁
  rw [h₄, ← h₂, zero_add] at h₁
  have h₃ := ht 1 2
  change t 3 = t 1 + t 2 at h₃
  rw [h₁, ← h₂, zero_add] at h₃
  have h₅ := ht 1 4
  change t 5 = t 1 + t 4 at h₅
  rw [h₁, h₄, zero_add] at h₅
  fin_cases x
  · exact h₀
  · exact h₁
  · exact h₂.symm
  · exact h₃
  · exact h₄
  · exact h₅

private def k2CenterRows : List (Form 25) :=
  [(0, 0), (34, 0), (1028, 0), (32776, 0), (1048592, 0), (7, 0), (1062, 0), (25, 0), (1081368, 0),
    (1057, 0), (2122, 0), (2210, 0), (32992, 0), (4242, 0), (4196, 0), (1049792, 0), (8450, 0), (8744,
    0), (33536, 0), (16899, 0), (16688, 0), (1049345, 0), (2132, 0), (5186, 0), (1054752, 0), (4236, 0),
    (3204, 0), (39936, 0), (8453, 0), (17672, 0), (57345, 0), (16900, 0), (9744, 0), (1073152, 0),
    (1081345, 0), (2162697, 0), (2260994, 0), (196641, 0), (4325384, 0), (4292612, 0), (197632, 0),
    (8650762, 0), (8945672, 0), (819232, 0), (17301516, 0), (17072144, 0), (1836032, 0), (2162704, 0),
    (5308418, 0), (6291488, 0), (4325393, 0), (3276804, 0), (6292481, 0), (8650772, 0), (18087944, 0),
    (25199616, 0), (17301522, 0), (9961488, 0), (26214432, 0)]

private def k2CenterTrace : List (List Nat) :=
  [[68, 2056, 65552, 2097184, 2124, 60, 2162736, 2124, 4244, 4420, 65984, 8484, 8392, 2099584, 16900,
    17488, 67072, 33800, 33376, 2098700, 4264, 10372, 2109504, 8472, 6408, 79872, 16900, 35344, 114700,
    33800, 19488, 2146304, 2162700, 4325404, 4521988, 393292, 8650768, 8585224, 395264, 17301524,
    17891344, 1638464, 34603032, 34144288, 3672064, 4325408, 10616836, 12582976, 8650796, 6553608,
    12584972, 17301544, 36175888, 50399232, 34603044, 19922976, 52428864], [2056, 65552, 2097184, 2056,
    120, 2162736, 2056, 4304, 4352, 65984, 8544, 8392, 2099584, 16960, 17488, 67072, 33800, 33376,
    2098760, 4264, 10432, 2109504, 8472, 6408, 79872, 16960, 35344, 114760, 33800, 19488, 2146304,
    2162760, 4325464, 4522048, 393224, 8650768, 8585224, 395264, 17301584, 17891344, 1638464, 34603032,
    34144288, 3672064, 4325408, 10616896, 12582976, 8650856, 6553608, 12585032, 17301544, 36175888,
    50399232, 34603104, 19922976, 52428864], [65552, 2097184, 2160, 2162736, 4304, 4352, 65984, 8544,
    10432, 2099584, 16960, 17488, 67072, 35840, 33376, 2100800, 6304, 10432, 2109504, 10512, 4352,
    79872, 16960, 35344, 116800, 35840, 19488, 2146304, 2164800, 4327504, 4522048, 395264, 8650768,
    8587264, 395264, 17301584, 17891344, 1638464, 34605072, 34144288, 3672064, 4325408, 10616896,
    12582976, 8652896, 6555648, 12582976, 17303584, 36175888, 50399232, 34603104, 19922976, 52428864],
    [2097184, 67680, 2097184, 69824, 4352, 65984, 8544, 10432, 2099584, 16960, 83008, 67072, 35840,
    33376, 2100800, 6304, 10432, 2109504, 76032, 4352, 79872, 16960, 100864, 116800, 35840, 19488,
    2146304, 2164800, 4393024, 4522048, 395264, 8716288, 8587264, 395264, 17367104, 17825792, 1638464,
    34670592, 34144288, 3672064, 4325408, 10616896, 12582976, 8652896, 6555648, 12582976, 17303584,
    36241408, 50399232, 34603104, 19922976, 52428864], [2164800, 69824, 4352, 65984, 2105664, 10432,
    2099584, 16960, 83008, 67072, 35840, 2130496, 2100800, 2103424, 10432, 2109504, 76032, 4352, 79872,
    16960, 100864, 116800, 35840, 2116608, 2146304, 2164800, 4393024, 4522048, 395264, 8716288, 8587264,
    395264, 17367104, 17825792, 1638464, 34670592, 36241408, 3672064, 6422528, 10616896, 12582976,
    10750016, 6555648, 12582976, 19400704, 36241408, 50399232, 36700224, 17825792, 52428864], [2103424,
    4352, 2099584, 76032, 2171008, 2099584, 2181632, 2116608, 67072, 35840, 100864, 67072, 2103424,
    2171008, 79872, 76032, 4352, 79872, 2181632, 100864, 2146304, 35840, 2116608, 2146304, 6422528,
    6555648, 395264, 8716288, 8587264, 395264, 19400704, 17825792, 3672064, 34670592, 36241408, 3672064,
    6422528, 8587264, 14747648, 8716288, 6555648, 14747648, 19400704, 36241408, 50399232, 34670592,
    17825792, 50399232], [4352, 4352, 76032, 79872, 4352, 2181632, 2116608, 67072, 35840, 100864, 67072,
    79872, 79872, 76032, 4352, 79872, 2181632, 100864, 2146304, 35840, 2116608, 2146304, 6422528,
    6555648, 395264, 8716288, 8587264, 395264, 19400704, 17825792, 3672064, 34670592, 36241408, 3672064,
    6422528, 8587264, 14747648, 8716288, 6555648, 14747648, 19400704, 36241408, 50399232, 34670592,
    17825792, 50399232], [79872, 79872, 2181632, 2116608, 67072, 35840, 100864, 67072, 79872, 79872,
    79872, 79872, 2181632, 100864, 2146304, 35840, 2116608, 2146304, 6422528, 6555648, 395264, 8716288,
    8587264, 395264, 19400704, 17825792, 3672064, 34670592, 36241408, 3672064, 6422528, 8587264,
    14747648, 8716288, 6555648, 14747648, 19400704, 36241408, 50399232, 34670592, 17825792, 50399232],
    [79872, 79872, 2116608, 2116608, 35840, 2146304, 2116608, 79872, 79872, 79872, 79872, 2146304,
    2146304, 35840, 2116608, 2146304, 6422528, 6555648, 395264, 8716288, 8587264, 395264, 19400704,
    17825792, 3672064, 34670592, 36241408, 3672064, 6422528, 8587264, 14747648, 8716288, 6555648,
    14747648, 19400704, 36241408, 50399232, 34670592, 17825792, 50399232], [79872, 79872, 2146304,
    2146304, 79872, 79872, 79872, 79872, 2146304, 2146304, 2146304, 2146304, 6422528, 6555648, 395264,
    8716288, 8587264, 395264, 19400704, 17825792, 3672064, 34670592, 36241408, 3672064, 6422528,
    8587264, 14747648, 8716288, 6555648, 14747648, 19400704, 36241408, 50399232, 34670592, 17825792,
    50399232], [2146304, 2146304, 2146304, 2146304, 2146304, 2146304, 6422528, 6631424, 471040, 8716288,
    8531968, 471040, 19476480, 17825792, 3747840, 34615296, 36241408, 3747840, 6422528, 8531968,
    14692352, 8716288, 6631424, 14692352, 19476480, 36241408, 50343936, 34615296, 17825792, 50343936],
    [2146304, 2146304, 2146304, 2146304, 2146304, 2146304, 6422528, 6422528, 8716288, 15138816, 6422528,
    21757952, 17825792, 6029312, 41222144, 36241408, 6029312, 6422528, 15138816, 8716288, 8716288,
    8716288, 21757952, 36241408, 56950784, 41222144, 17825792, 56950784], [6422528, 6422528, 8716288,
    15138816, 6422528, 21757952, 17825792, 6029312, 41222144, 36241408, 6029312, 6422528, 15138816,
    8716288, 8716288, 8716288, 21757952, 36241408, 56950784, 41222144, 17825792, 56950784], [6422528,
    6422528, 6422528, 6422528, 21757952, 17825792, 6029312, 49283072, 44826624, 6029312, 6422528,
    6422528, 21757952, 44826624, 65011712, 49283072, 17825792, 65011712], [21757952, 17825792, 6029312,
    49283072, 44826624, 6029312, 21757952, 44826624, 65011712, 49283072, 17825792, 65011712], [17825792,
    17825792, 49283072, 65011712, 17825792, 65011712, 65011712, 49283072, 17825792, 65011712],
    [65011712, 65011712, 65011712, 65011712, 65011712, 65011712], []]

private theorem k2CenterRows_eq :
    centerEvents (Q := k2) (PointLabels.zmod 5) = [k2CenterRows] := by
  decide +kernel

private theorem k2CenterCount : Affine.PackedBinary.count 25 k2CenterRows = 128 :=
  Affine.PackedBinary.validateCount_sound 25 k2CenterRows k2CenterTrace 128 (by decide +kernel)

private theorem k2LowerCount :
    countAvoiding 25 [] (centerEvents (Q := k2) (PointLabels.zmod 5)) = 33554304 := by
  rw [k2CenterRows_eq]
  change Affine.PackedBinary.count 25 [] - Affine.PackedBinary.count 25 k2CenterRows = _
  rw [k2CenterCount]
  decide +kernel

private theorem lower_card_eq_count {X : Type} {Q : Loop X} [Fintype X] [DecidableEq X]
    {n : Nat} (l : PointLabels Q.one n) :
    Nat.card (Lower Q) = countAvoiding (n*n) [] (centerEvents l) := by
  have hf (h : Cochain Q Bit) :
      ExactCenter h ↔ Satisfies (ArrayCoords.cells l h) [] ∧
        Avoids (ArrayCoords.cells l h) (centerEvents l) := by
    constructor
    · intro he
      exact ⟨(fun _ hr => nomatch hr), (exactCenter_rows_iff l h).mp he⟩
    · exact fun he => (exactCenter_rows_iff l h).mpr he.2
  exact (Nat.card_congr ((ArrayCoords.cells l).subtypeEquiv hf)).trans
    (countAvoiding_eq_card [] (centerEvents l)).symm

theorem k2Lower_card : Nat.card (Lower k2) = 33554304 :=
  (lower_card_eq_count (Q := k2) (PointLabels.zmod 5)).trans k2LowerCount

private theorem k2Data_card : Nat.card (Data k2) = 33554304 * 2 ^ 121 := by
  have : Finite (Cochain k2 Bit) := cochain_finite
  let _ := Fintype.ofFinite (Lower k2)
  have (h : Lower k2) : Finite (Cochain h.1.extension Bit) := cochain_finite
  have hcard (h : Lower k2) : Nat.card (Cochain h.1.extension Bit) = 2 ^ 121 := by
    let p : PointLabels h.1.extension.one 11 :=
      (PointLabels.zmod 5).prod (PointLabels.zmod 1) rfl
    rw [Nat.card_congr (ArrayCoords.cells p), Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  change Nat.card (Σ h : Lower k2, Cochain h.1.extension Bit) = _
  rw [Nat.card_sigma]
  simp_rw [hcard]
  rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, ← Nat.card_eq_fintype_card, k2Lower_card]

private theorem k2Free (a : Data k2) : MulAction.stabilizer (Relabeling k2) a = ⊥ := by
  apply le_antisymm _ bot_le
  intro r hr
  exact Subgroup.mem_bot.mpr
    (relabeling_eq_one_of_fixed k2Aut_trivial k2Hom_zero 1
      (by decide) (by decide) r a (MulAction.mem_stabilizer_iff.mp hr))

theorem k2_value_kernel : towerTerm 1 = 1361124275386895319025869899230743625728 := by
  have he := Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd (G := Relabeling k2) (X := Data k2) k2Free)
  have hG : Nat.card (Relabeling k2) = 65536 := by
    let l := PointLabels.zmod 5
    let p : PointLabels (k2.one, (0 : Bit)) 11 := l.prod (PointLabels.zmod 1) rfl
    rw [relabelings_card l p, k2Aut_card]
    decide
  change Nat.card (Data k2) = Nat.card (Classes k2 × Relabeling k2) at he
  rw [Nat.card_prod, hG] at he
  calc
    towerTerm 1 = Nat.card (Classes k2) := towerTerm_spec 1
    _ = Nat.card (Data k2) / 65536 := by rw [he, Nat.mul_div_cancel _ (by decide : 0 < 65536)]
    _ = _ := by rw [k2Data_card]; decide

end NilpotentLoops.RoundFive
