module

public import HalvingLinesStripEmbedding

@[expose] public section


namespace HalvingLines
set_option maxRecDepth 5000
set_option maxHeartbeats 700000

def stripPackWord30 (d : Fin 10 → Fin 12) : ℕ :=
  ((((((((((d 9).val * 12 + (d 8).val) * 12 + (d 7).val) * 12 + (d 6).val) * 12 + (d 5).val) * 12 + (d 4).val) * 12 + (d 3).val) * 12 + (d 2).val) * 12 + (d 1).val) * 12 + (d 0).val)

def stripPack30 (k : Fin 11) (d : Fin 10 → Fin 12) : ℕ := 11 * stripPackWord30 d + k.val

theorem strip_pack_phase30 (k : Fin 11) (d : Fin 10 → Fin 12) :
    stripPhase30 (stripPack30 k d) = k.val := by
  unfold stripPhase30 stripPack30
  have := k.isLt
  omega

theorem strip_pack_word30 (k : Fin 11) (d : Fin 10 → Fin 12) :
    stripWord30 (stripPack30 k d) = stripPackWord30 d := by
  unfold stripWord30 stripPack30
  have := k.isLt
  omega

theorem strip_pack_word_bound30 (d : Fin 10 → Fin 12) : stripPackWord30 d < 12 ^ 10 := by
  unfold stripPackWord30
  norm_num only [Nat.reducePow]
  omega

theorem strip_pack_digit30 (k : Fin 11) (d : Fin 10 → Fin 12) (p : Fin 10) :
    stripDigit30 (stripPack30 k d) p.val = (d p).val := by
  unfold stripDigit30
  rw [strip_pack_word30]
  fin_cases p
  · change (stripPackWord30 d / 12 ^ 0) % 12 = (d 0).val
    unfold stripPackWord30
    norm_num only [Nat.reducePow]
    omega
  · change (stripPackWord30 d / 12 ^ 1) % 12 = (d 1).val
    unfold stripPackWord30
    norm_num only [Nat.reducePow]
    omega
  · change (stripPackWord30 d / 12 ^ 2) % 12 = (d 2).val
    unfold stripPackWord30
    norm_num only [Nat.reducePow]
    omega
  · change (stripPackWord30 d / 12 ^ 3) % 12 = (d 3).val
    unfold stripPackWord30
    norm_num only [Nat.reducePow]
    omega
  · change (stripPackWord30 d / 12 ^ 4) % 12 = (d 4).val
    unfold stripPackWord30
    norm_num only [Nat.reducePow]
    omega
  · change (stripPackWord30 d / 12 ^ 5) % 12 = (d 5).val
    unfold stripPackWord30
    norm_num only [Nat.reducePow]
    omega
  · change (stripPackWord30 d / 12 ^ 6) % 12 = (d 6).val
    unfold stripPackWord30
    norm_num only [Nat.reducePow]
    omega
  · change (stripPackWord30 d / 12 ^ 7) % 12 = (d 7).val
    unfold stripPackWord30
    norm_num only [Nat.reducePow]
    omega
  · change (stripPackWord30 d / 12 ^ 8) % 12 = (d 8).val
    unfold stripPackWord30
    norm_num only [Nat.reducePow]
    omega
  · change (stripPackWord30 d / 12 ^ 9) % 12 = (d 9).val
    unfold stripPackWord30
    norm_num only [Nat.reducePow]
    omega

def stripSwapDigits30 (d : Fin 10 → Fin 12) (p : Fin 9) : Fin 10 → Fin 12 :=
  fun q => d (Equiv.swap p.castSucc p.succ q)

theorem strip_word_digit30 (d : Fin 10 → Fin 12) (p : Fin 10) :
    (stripPackWord30 d / 12 ^ p.val) % 12 = (d p).val := by
  have h := strip_pack_digit30 0 d p
  unfold stripDigit30 at h
  rwa [strip_pack_word30] at h

theorem strip_reverse_swap_word30 (d : Fin 10 → Fin 12) (p : Fin 9) :
    stripPackWord30 (stripSwapDigits30 d p) -
        ((d p.succ).val * 12 ^ p.val + (d p.castSucc).val * 12 ^ (p.val + 1)) +
      (d p.castSucc).val * 12 ^ p.val + (d p.succ).val * 12 ^ (p.val + 1) = stripPackWord30 d := by
  fin_cases p <;> norm_num [stripPackWord30, stripSwapDigits30, Equiv.swap_apply_def] <;> omega

/-- The arithmetic code for an adjacent swap matches the independently
specified strip transition exactly. -/
theorem strip_swap_pack_transition30 (layout : Fin 4) (k : Fin 11)
    (d : Fin 10 → Fin 12) (p : Fin 9)
    (legal : stripLegalSwap30 layout (d p.castSucc).val (d p.succ).val p.val = true) :
    stripPredecessor30 layout (stripPack30 k (stripSwapDigits30 d p)) p.val =
      some (stripPack30 k d, stripSwapReward30 layout (d p.castSucc).val (d p.succ).val p.val) := by
  have low : (stripPackWord30 (stripSwapDigits30 d p) / 12 ^ p.val) % 12 = (d p.succ).val := by
    have h := strip_word_digit30 (stripSwapDigits30 d p) p.castSucc
    simpa [stripSwapDigits30] using h
  have high : (stripPackWord30 (stripSwapDigits30 d p) / 12 ^ (p.val + 1)) % 12 = (d p.castSucc).val := by
    have h := strip_word_digit30 (stripSwapDigits30 d p) p.succ
    simpa [stripSwapDigits30] using h
  unfold stripPredecessor30
  simp only [strip_pack_word30, strip_pack_phase30]
  rw [ite_eq_left p.isLt, low, high, legal]
  simp only [ite_true]
  rw [strip_reverse_swap_word30]
  rfl

/-- Replacing the highest-position digit changes no lower digit. -/
theorem strip_replace_last_word30 (d : Fin 10 → Fin 12) (x : Fin 12) :
    stripPackWord30 (Function.update d 9 x) % 12 ^ 9 + (d 9).val * 12 ^ 9 = stripPackWord30 d := by
  norm_num [stripPackWord30, Function.update]
  omega

end HalvingLines
