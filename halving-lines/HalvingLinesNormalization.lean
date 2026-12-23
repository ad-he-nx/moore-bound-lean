module

public import HalvingLinesGateWords

@[expose] public section


namespace HalvingLines
namespace GateWord

private theorem outerCost_zero_of_interior {n : ℕ} (g : Fin n)
    (lo : 0 < g.val) (hi : g.val + 1 < n) : gateCost 1 g = 0 := by
  unfold gateCost gateSmallerSide
  rw [ite_eq_right]
  omega

private theorem moveWord_outerCost_zero {n : ℕ} (a len : ℕ)
    (lo : 0 < a) (hi : a + len < n) : criticalCost 1 (moveWord (n := n) a len hi.le) = 0 := by
  unfold criticalCost moveWord
  rw [List.map_ofFn, List.sum_eq_zero_iff]
  intro cost belongs
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp belongs
  apply outerCost_zero_of_interior
  · change 0 < a + i.val
    omega
  · change a + i.val + 1 < n
    have := i.isLt
    omega

private theorem moveWord_outerCost_pos {n : ℕ} (a d : ℕ) (ha : 0 < d) (finish : a + d = n) :
    0 < criticalCost 1 (moveWord (n := n) a d finish.le) := by
  obtain _ | len := d
  · omega
  rw [moveWord_concat, criticalCost_append]
  have gate : gateCost 1 (⟨a + len, by omega⟩ : Fin n) = 1 := by
    unfold gateCost gateSmallerSide
    rw [ite_eq_left]
    change min (a + len) (n - 1 - (a + len)) < 1
    omega
  change 0 < criticalCost 1 (moveWord (n := n) a len (by omega)) + gateCost 1 ⟨a + len, by omega⟩
  rw [gate]
  omega

/-- Move the initially extreme labels past one another at the right boundary.
The two replayed segments have the original endpoint and total length. -/
theorem splice_at_middle {n : ℕ} (start : Order (n + 1)) (x y : Fin (n + 2))
    (u v : List (Fin (n + 1)))
    (initY : start.symm y = Fin.last (n + 1))
    (endX : (run (run start u) v).symm x = Fin.last (n + 1))
    (middle : (n + 1 - 1) / 2 ≤ ((run start u).symm x).val)
    (ordered : (run start u).symm x < (run start u).symm y)
    (highU : staysRight start y u) (highV : staysRight (run start u) x v)
    (dirU : direction false start y u) (dirV : direction true (run start u) x v)
    (size : 3 ≤ n + 1) :
    ∃ w : List (Fin (n + 1)), run start w = run (run start u) v ∧ w.length = (u ++ v).length ∧
      (∀ k, criticalCost k w ≤ criticalCost k (u ++ v)) ∧
      (((run start u).symm y).val < n + 1 →
        criticalCost 1 w < criticalCost 1 (u ++ v)) := by
  let mid := run start u
  let last := n + 1
  let p := (mid.symm x).val
  let r := (mid.symm y).val
  have pr : p < r := ordered
  have rb : r ≤ last := by have := (mid.symm y).isLt; dsimp [last]; omega
  have high : (last - 1) / 2 ≤ p := middle
  have distinct : x ≠ y := fun eq => ordered.ne (congrArg mid.symm eq)
  let keptU := holdRight start y u
  let keptV := holdRight mid x v
  let moveX : List (Fin last) := moveWord p (last - p) (by omega)
  let restoreY : List (Fin last) := (moveWord (r - 1) (last - r) (by omega)).reverse
  let A := moveLabel mid y (Fin.last last)
  let B := moveLabel A x (Fin.last last)
  let C := moveLabel B y (⟨r - 1, by omega⟩ : Fin (last + 1))
  let w := keptU ++ moveX ++ restoreY ++ keptV
  have before : run start keptU = A := by
    have step := run_holdRight start y u
    rw [← initY, insertLabel_omitLabel] at step
    rw [initY] at step
    exact step
  have rankA : A.symm x = ⟨p, by omega⟩ := by
    apply Fin.ext
    rw [show (A.symm x).val = _ from moveLabel_last_other_rank mid distinct,
      ite_eq_left ordered]
  have across : run A moveX = B := by
    have step := run_moveWord (n := last) p (last - p) (by omega) x (omitLabel A x)
    have ep : (⟨p + (last - p), by omega⟩ : Fin (last + 1)) = Fin.last last :=
      Fin.ext (by change p + (last - p) = last; omega)
    rw [ep, ← rankA, insertLabel_omitLabel] at step
    exact step
  have rankB : B.symm y = ⟨last - 1, by omega⟩ := by
    apply Fin.ext
    change ((moveLabel A x (Fin.last last)).symm y).val = _
    rw [moveLabel_last_other_rank A distinct.symm, show A.symm y = Fin.last last from
      moveLabel_position _ _ _, ite_eq_right (not_lt_of_ge (Fin.le_last _))]
    rfl
  have restore : run B restoreY = C := by
    have step := run_moveWord_left (n := last) (r - 1) (last - r) (by omega) y (omitLabel B y)
    have ep : (⟨r - 1 + (last - r), by omega⟩ : Fin (last + 1)) = B.symm y := by
      rw [rankB]
      exact Fin.ext (by change r - 1 + (last - r) = last - 1; omega)
    rw [ep, insertLabel_omitLabel] at step
    exact step
  have after : run C keptV = run mid v := by
    have same : C = moveLabel mid x (Fin.last last) := moveLabel_splice mid x y ordered
    rw [same]
    have step := run_holdRight mid x v
    rw [← endX, insertLabel_omitLabel] at step
    rw [endX] at step
    exact step
  have costX (k : ℕ) : touchedCost mid x k v = criticalCost k moveX := by
    apply touchedCost_right mid x v k dirV p (last - p) (by omega) rfl
    rw [endX]
    change last = p + (last - p)
    omega
  have costY (k : ℕ) : touchedCost start y k u =
      criticalCost k (moveWord (n := last) r (last - r) (by omega)) := by
    apply touchedCost_left start y u k dirU r (last - r) (by omega) _ rfl
    rw [initY]
    change last = r + (last - r)
    omega
  have restoreCost (k : ℕ) : criticalCost k restoreY ≤ touchedCost start y k u := by
    rw [costY]
    change criticalCost k (moveWord (n := last) (r - 1) (last - r) (by omega)).reverse ≤ _
    rw [criticalCost_reverse]
    have eq : r - 1 + 1 = r := by omega
    have bound := criticalCost_moveWord_shift_left (n := last) k (r - 1) (last - r)
      (by omega) (by omega)
    simpa only [eq] using bound
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · simp only [w, run_append, before, across, restore, after]
    rfl
  · have lenU := length_holdRight start y u
    have lenV := length_holdRight mid x v
    rw [costY, criticalCost_full] at lenU
    rw [costX, criticalCost_full] at lenV
    simp only [moveWord, List.length_ofFn, moveX] at lenU lenV
    simp only [w, List.length_append, moveX, restoreY, List.length_reverse, moveWord, List.length_ofFn]
    change (holdRight start y u).length + (last - p) + (last - r) +
      (holdRight mid x v).length = u.length + v.length
    omega
  · intro k
    have pre := cost_holdRight start y u k highU
    have post := cost_holdRight mid x v k highV
    have compare := restoreCost k
    rw [costX] at post
    simp only [w, criticalCost_append, keptU, keptV] at compare ⊢
    omega
  · intro improves
    have pre := cost_holdRight start y u 1 highU
    have post := cost_holdRight mid x v 1 highV
    rw [costX] at post
    simp only [w, criticalCost_append, keptU, keptV]
    have left' : r < last := improves
    have restoreZero : criticalCost 1 restoreY = 0 := by
      change criticalCost 1 (moveWord (n := last) (r - 1) (last - r) (by omega)).reverse = 0
      rw [criticalCost_reverse]
      exact moveWord_outerCost_zero _ _ (by omega) (by omega)
    have touchPositive : 0 < touchedCost start y 1 u := by
      rw [costY]
      exact moveWord_outerCost_pos r (last - r) (by omega) (by omega)
    omega

def segment {n m : ℕ} (trace : AllowableHalfPeriod n m) (a len : ℕ) (bound : a + len ≤ m) :
    List (Fin n) :=
  List.ofFn fun t : Fin len => trace.gate ⟨a + t.val, by have := t.isLt; omega⟩

private theorem segment_cons {n m : ℕ} (trace : AllowableHalfPeriod n m) (a len : ℕ)
    (bound : a + (len + 1) ≤ m) :
    segment trace a (len + 1) bound = trace.gate ⟨a, by omega⟩ :: segment trace (a + 1) len (by omega) := by
  unfold segment
  rw [List.ofFn_succ]
  have eq : (fun i : Fin len => trace.gate ⟨a + i.succ.val, by omega⟩) =
      fun i : Fin len => trace.gate ⟨a + 1 + i.val, by omega⟩ := by
    funext i
    exact congrArg trace.gate (Fin.ext (by change a + (i.val + 1) = a + 1 + i.val; omega))
  rw [eq]
  rfl

theorem segment_split {n m : ℕ} (trace : AllowableHalfPeriod n m) (s : Fin (m + 1)) :
    segment trace 0 s.val (by have := s.isLt; omega) ++
      segment trace s.val (m - s.val) (by have := s.isLt; omega) = List.ofFn trace.gate := by
  have splitWord (len rem : ℕ) (eq : len + rem = m) :
      segment trace 0 len (by omega) ++ segment trace len rem (by omega) = List.ofFn trace.gate := by
    subst m
    unfold segment
    rw [List.ofFn_add]
    simp only [Nat.zero_add]
    rfl
  exact splitWord s.val (m - s.val) (by have := s.isLt; omega)

private theorem advance_trace {n m : ℕ} (trace : AllowableHalfPeriod n m) (j : Fin m) :
    advance (trace.order j.castSucc) (trace.gate j) = trace.order j.succ :=
  (Equiv.ext (trace.adjacent j)).symm

theorem run_segment {n m : ℕ} (trace : AllowableHalfPeriod n m) (a len : ℕ)
    (bound : a + len ≤ m) :
    run (trace.order ⟨a, by omega⟩) (segment trace a len bound) = trace.order ⟨a + len, by omega⟩ := by
  induction len generalizing a with
  | zero => rfl
  | succ len ih =>
    rw [segment_cons, run_cons]
    have advanceOne : advance (trace.order ⟨a, by omega⟩) (trace.gate ⟨a, by omega⟩) =
        trace.order ⟨a + 1, by omega⟩ := advance_trace trace ⟨a, by omega⟩
    rw [advanceOne, ih (a + 1) (by omega)]
    exact congrArg trace.order (Fin.ext (by change a + 1 + len = a + (len + 1); omega))

theorem segment_tracks {n m : ℕ} (trace : AllowableHalfPeriod n m) (a len : ℕ)
    (bound : a + len ≤ m) (x : Fin (n + 1)) (right : Bool)
    (high : ∀ j : Fin m, a ≤ j.val → j.val < a + len → (n - 1) / 2 ≤ (trace.position x j.castSucc).val)
    (direct : ∀ j : Fin m, a ≤ j.val → j.val < a + len → x ∈ trace.swappedPair j →
      x = trace.order j.castSucc (if right then (trace.gate j).castSucc else (trace.gate j).succ)) :
    staysRight (trace.order ⟨a, by omega⟩) x (segment trace a len bound) ∧
      direction right (trace.order ⟨a, by omega⟩) x (segment trace a len bound) := by
  induction len generalizing a with
  | zero => exact ⟨True.intro, True.intro⟩
  | succ len ih =>
    let j : Fin m := ⟨a, by omega⟩
    have tail := ih (a + 1) (by omega)
      (fun i h1 h2 => high i (by omega) (by omega))
      (fun i h1 h2 => direct i (by omega) (by omega))
    rw [segment_cons]
    change ((n - 1) / 2 ≤ (trace.position x j.castSucc).val ∧
      staysRight (advance (trace.order j.castSucc) (trace.gate j)) x (segment trace (a + 1) len _)) ∧
      ((touches (trace.order j.castSucc) x (trace.gate j) → _) ∧
        direction right (advance (trace.order j.castSucc) (trace.gate j)) x (segment trace (a + 1) len _))
    rw [advance_trace trace j]
    refine ⟨⟨high j le_rfl (by change a < a + (len + 1); omega), tail.1⟩, ⟨?_, tail.2⟩⟩
    intro hit
    apply direct j le_rfl (by change a < a + (len + 1); omega)
    simpa only [touches, AllowableHalfPeriod.swappedPair, Finset.mem_insert, Finset.mem_singleton] using hit

end GateWord

namespace AllowableHalfPeriod

open GateWord

private theorem improve_opposites_from_right_half {n m : ℕ} (trace : AllowableHalfPeriod (n + 1) m)
    (size : 3 ≤ n + 1) (s : Fin m)
    (pair : trace.swappedPair s = {trace.order 0 0, trace.order 0 (Fin.last (n + 1))})
    (interior : 0 < gateSmallerSide (trace.gate s)) (rightHalf : n / 2 ≤ (trace.gate s).val) :
    ∃ better : AllowableHalfPeriod (n + 1) m,
      (∀ k, criticalGateCount better k ≤ criticalGateCount trace k) ∧
      criticalGateCount better 1 < criticalGateCount trace 1 := by
  let x := trace.order 0 0
  let y := trace.order 0 (Fin.last (n + 1))
  let u := segment trace 0 s.val (by have := s.isLt; omega)
  let v := segment trace s.val (m - s.val) (by omega)
  have pairX : x ∈ trace.swappedPair s := by rw [pair]; simp [x]
  have pairY : y ∈ trace.swappedPair s := by rw [pair]; simp [y]
  have atX : trace.position x s.castSucc = (trace.gate s).castSucc :=
    (trace.order s.castSucc).symm_apply_eq.mpr (first_at_gate trace x rfl s pairX)
  have atY : trace.position y s.castSucc = (trace.gate s).succ :=
    (trace.order s.castSucc).symm_apply_eq.mpr (last_at_gate trace y rfl s pairY)
  have runU : run (trace.order 0) u = trace.order s.castSucc := by
    have endpoint : (⟨0 + s.val, by omega⟩ : Fin (m + 1)) = s.castSucc := Fin.ext (by simp)
    exact (run_segment trace 0 s.val _).trans (congrArg trace.order endpoint)
  have runV : run (trace.order s.castSucc) v = trace.order (Fin.last m) := by
    have endpoint : (⟨s.val + (m - s.val), by omega⟩ : Fin (m + 1)) = Fin.last m :=
      Fin.ext (by change s.val + (m - s.val) = m; omega)
    exact (run_segment trace s.val (m - s.val) _).trans (congrArg trace.order endpoint)
  have trackY := segment_tracks trace 0 s.val (by omega) y false (by
    intro j _ before
    have earlier : j.castSucc ≤ s.castSucc := by
      change j.val ≤ s.val
      omega
    have ranks := last_position_antitone trace y rfl
      earlier
    rw [atY] at ranks
    change (trace.gate s).val + 1 ≤ (trace.position y j.castSucc).val at ranks
    omega) (fun j _ _ hit => last_at_gate trace y rfl j hit)
  have trackX := segment_tracks trace s.val (m - s.val) (by omega) x true (by
    intro j before _
    have ranks := first_position_monotone trace x rfl (show s.castSucc ≤ j.castSucc from before)
    rw [atX] at ranks
    change (trace.gate s).val ≤ (trace.position x j.castSucc).val at ranks
    omega) (fun j _ _ hit => first_at_gate trace x rfl j hit)
  have initY : (trace.order 0).symm y = Fin.last (n + 1) := Equiv.symm_apply_apply _ _
  have endX : (run (run (trace.order 0) u) v).symm x = Fin.last (n + 1) := by
    rw [runU, runV]
    apply (trace.order (Fin.last m)).symm_apply_eq.mpr
    rw [trace.reversal]
    simp [x]
  have mid : (n + 1 - 1) / 2 ≤ ((run (trace.order 0) u).symm x).val := by
    rw [runU]
    change _ ≤ (trace.position x s.castSucc).val
    rw [atX]
    simpa using rightHalf
  have order : (run (trace.order 0) u).symm x < (run (trace.order 0) u).symm y := by
    rw [runU]
    change trace.position x s.castSucc < trace.position y s.castSucc
    rw [atX, atY]
    exact Nat.lt_succ_self _
  obtain ⟨w, same, length, less, strictly⟩ := splice_at_middle (trace.order 0) x y u v
    initY endX mid order trackY.1 (runU ▸ trackX.1) trackY.2 (runU ▸ trackX.2) size
  have full : u ++ v = List.ofFn trace.gate := segment_split trace s.castSucc
  have length' : w.length = m := by rw [length, full, List.length_ofFn]
  have reversal : ∀ i, run (trace.order 0) w i = trace.order 0 i.rev := by
    intro i
    rw [same, runU, runV, trace.reversal]
  obtain ⟨better, _, _, counts⟩ := exists_trace_of_word trace (trace.order 0) w length' reversal
  refine ⟨better, fun k => ?_, ?_⟩
  · rw [counts, ← criticalCost_trace, ← full]
    exact less k
  · rw [counts, ← criticalCost_trace, ← full]
    apply strictly
    rw [runU]
    change (trace.position y s.castSucc).val < n + 1
    rw [atY]
    unfold gateSmallerSide at interior
    simp only [Fin.val_succ]
    omega

theorem improve_interior_opposites {n m : ℕ} (trace : AllowableHalfPeriod (n + 1) m)
    (size : 3 ≤ n + 1) (s : Fin m)
    (pair : trace.swappedPair s = {trace.order 0 0, trace.order 0 (Fin.last (n + 1))})
    (interior : 0 < gateSmallerSide (trace.gate s)) :
    ∃ better : AllowableHalfPeriod (n + 1) m,
      (∀ k, criticalGateCount better k ≤ criticalGateCount trace k) ∧
      criticalGateCount better 1 < criticalGateCount trace 1 := by
  by_cases high : n / 2 ≤ (trace.gate s).val
  · exact improve_opposites_from_right_half trace size s pair interior high
  · have otherHigh : n / 2 ≤ (trace.mirror.gate s).val := by
      change n / 2 ≤ (trace.gate s).rev.val
      rw [Fin.val_rev]
      omega
    have otherPair : trace.mirror.swappedPair s =
        {trace.mirror.order 0 0, trace.mirror.order 0 (Fin.last (n + 1))} := by
      rw [mirror_pair, pair]
      simp [mirror, Finset.pair_comm]
    obtain ⟨better, smaller, strict⟩ := improve_opposites_from_right_half trace.mirror size s
      otherPair (by rwa [mirror_gateSmallerSide]) otherHigh
    exact ⟨better, fun k => by simpa only [mirror_criticalGateCount] using smaller k,
      by simpa only [mirror_criticalGateCount] using strict⟩

/-- The two labels simultaneously at the ends always meet at an outer gate. -/
def OppositesOuter {n m : ℕ} (trace : AllowableHalfPeriod n m) : Prop :=
  ∀ j : Fin (m + 1), ∃ t : Fin m,
    trace.swappedPair t = {trace.order j 0, trace.order j (Fin.last n)} ∧ gateSmallerSide (trace.gate t) = 0

theorem exists_oppositesOuter_dominated {n m : ℕ} (trace : AllowableHalfPeriod (n + 1) m)
    (size : 3 ≤ n + 1) :
    ∃ minimum : AllowableHalfPeriod (n + 1) m, (∀ k, criticalGateCount minimum k ≤ criticalGateCount trace k) ∧
      minimum.OppositesOuter := by
  classical
  let candidate (c : ℕ) := ∃ next : AllowableHalfPeriod (n + 1) m,
    (∀ k, criticalGateCount next k ≤ criticalGateCount trace k) ∧ criticalGateCount next 1 = c
  have existsCandidate : ∃ c, candidate c := ⟨_, trace, fun _ => le_rfl, rfl⟩
  obtain ⟨minimum, smaller, minimal⟩ := Nat.find_spec existsCandidate
  have minimumFor (next : AllowableHalfPeriod (n + 1) m)
      (dominated : ∀ k, criticalGateCount next k ≤ criticalGateCount trace k) :
      criticalGateCount minimum 1 ≤ criticalGateCount next 1 := by
    rw [minimal]
    exact Nat.find_min' existsCandidate ⟨next, dominated, rfl⟩
  have distinct (j : Fin (m + 1)) : minimum.order j 0 ≠ minimum.order j (Fin.last (n + 1)) := by
    intro equal
    have eq := congrArg Fin.val ((minimum.order j).injective equal)
    simp at eq
  have beforeEnd (j : Fin m) : ∃ t : Fin m,
      minimum.swappedPair t = {minimum.order j.castSucc 0, minimum.order j.castSucc (Fin.last (n + 1))} ∧
        gateSmallerSide (minimum.gate t) = 0 := by
    let rotated := minimum.shift j
    have start : rotated.order 0 = minimum.order j.castSucc := shift_initial minimum j
    obtain ⟨t, ht⟩ := rotated.eachPair (rotated.order 0 0) (rotated.order 0 (Fin.last (n + 1)))
      (by rw [start]; exact distinct _)
    have outer : gateSmallerSide (rotated.gate t) = 0 := by
      by_contra! positive
      obtain ⟨better, comp, less⟩ := improve_interior_opposites rotated size t ht (by omega)
      have dominated (k : ℕ) : criticalGateCount better k ≤ criticalGateCount trace k :=
        (comp k).trans (by simpa only [rotated, shift_criticalGateCount] using smaller k)
      have min := minimumFor better dominated
      have low : criticalGateCount better 1 < criticalGateCount minimum 1 := by
        simpa only [rotated, shift_criticalGateCount] using less
      omega
    refine ⟨shiftedStep j t, ?_, ?_⟩
    · rw [← shift_pair minimum j t]
      rwa [start] at ht
    · simpa only [rotated, shift_gateSmallerSide] using outer
  refine ⟨minimum, smaller, fun j => ?_⟩
  by_cases active : j.val < m
  · let s : Fin m := ⟨j.val, active⟩
    have eq : s.castSucc = j := Fin.ext rfl
    simpa only [eq] using beforeEnd s
  · have final : j = Fin.last m := Fin.ext (by have := j.isLt; simp; omega)
    obtain ⟨t, _⟩ := minimum.eachPair (minimum.order 0 0) (minimum.order 0 (Fin.last (n + 1))) (distinct 0)
    have positive : 0 < m := Nat.zero_lt_of_lt t.isLt
    obtain ⟨u, hu, depth⟩ := beforeEnd ⟨0, positive⟩
    refine ⟨u, ?_, depth⟩
    rw [final, minimum.reversal, minimum.reversal]
    simpa [Finset.pair_comm] using hu

end AllowableHalfPeriod
end HalvingLines
