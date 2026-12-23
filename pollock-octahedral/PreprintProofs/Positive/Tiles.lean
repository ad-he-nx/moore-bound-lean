module

public import PreprintProofs.Positive.Bits

@[expose] public section


/-!
Localized OR certificates. A bit at index n in a tile of offset L
certifies a representation of L+n. A tile may omit any number of sums.
In particular we can discard all bits outside the current window.
-/
namespace Pollock.PositiveDraft.Tiles
open Octahedral
open Pollock.Bits

def Valid (k lo m : ℕ) := ∀ n : ℕ, m.testBit n = true → Positive k (lo+n)

structure Tile (k : ℕ) where
  lo : ℕ
  bits : ℕ
  valid : Valid k lo bits

def seed : Tile 0 := ⟨0,1,by simpa only [Valid,Marks,zero_add] using unit_marks⟩

/-- A shortcut for a single represented number. -/
def single {k n : ℕ} (h : Positive k n) : Tile k := by
  refine ⟨n,1,?_⟩
  intro i hi
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at hi
  simpa only [hi,add_zero] using h

def place (L x m : ℕ) := if L ≤ x then m <<< (x-L) else m >>> (L-x)

lemma place_valid {k a m : ℕ} (h : Valid k a m) (L j : ℕ) :
    Valid (k+1) L (place L (a+oct (j+1)) m) := by
  intro n hn
  unfold place at hn
  split at hn
  · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hn
    have e := pos_cons (h _ hn.2) (j+1) (Nat.succ_pos _)
    rw [oct_eq] at e
    rw [show L+n = oct (j+1) + (a + (n-(a+oct (j+1)-L))) by omega]
    exact e
  · rw [Nat.testBit_shiftRight] at hn
    have e := pos_cons (h _ hn) (j+1) (Nat.succ_pos _)
    rw [oct_eq] at e
    rw [show L+n = oct (j+1) + (a + ((L-(a+oct (j+1)))+n)) by omega]
    exact e

def addShifts (L a m start z : ℕ) : ℕ → ℕ
  | 0 => z
  | n+1 => addShifts L a m start z n ||| place L (a+oct (start+n+1)) m

lemma addShifts_valid {k L a m z : ℕ} (h : Valid k a m) (hz : Valid (k+1) L z)
    (start count : ℕ) : Valid (k+1) L (addShifts L a m start z count) := by
  induction count with
  | zero => exact hz
  | succ i ih =>
    intro n hn
    rw [addShifts,Nat.testBit_or,Bool.or_eq_true] at hn
    exact hn.elim (ih n) (place_valid h L (start+i) n)

/-- Use the indices from start+1 up to start+count, inclusive. -/
structure Run (k : ℕ) where
  tile : Tile k
  start : ℕ
  count : ℕ

def merge {k : ℕ} (L : ℕ) : List (Run k) → ℕ
  | [] => 0
  | r :: rs => addShifts L r.tile.lo r.tile.bits r.start (merge L rs) r.count

theorem merge_valid {k : ℕ} (L : ℕ) (rs : List (Run k)) :
    Valid (k+1) L (merge L rs) := by
  induction rs with
  | nil => intro i hi; simp [merge] at hi
  | cons r rs ih => exact addShifts_valid r.tile.valid ih r.start r.count

theorem truncate {k : ℕ} (L w : ℕ) (rs : List (Run k)) :
    Valid (k+1) L (merge L rs &&& mask w) := by
  intro i hi
  rw [Nat.testBit_and,Bool.and_eq_true] at hi
  exact merge_valid L rs _ hi.1

theorem certify {k : ℕ} (L U : ℕ) (rs : List (Run k))
    (ok : merge L rs &&& mask (U+1-L) = mask (U+1-L)) :
    PosBand (k+1) L U := by
  intro n lo hi
  have hn := congrArg (fun t : ℕ => t.testBit (n-L)) ok
  have hw : n-L < U+1-L := by omega
  simp only [mask,Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
    decide_eq_true hw,Bool.and_true] at hn
  have h := merge_valid L rs _ hn
  rwa [Nat.add_sub_of_le lo] at h

theorem adjacent {a b k : ℕ} (t : ℕ)
    (h : PosBand k a t) (h' : PosBand k (t+1) b) : PosBand k a b := by
  intro n lo hi
  rcases le_or_gt n t with p | p
  · exact h n lo p
  · exact h' n p hi

end Pollock.PositiveDraft.Tiles

