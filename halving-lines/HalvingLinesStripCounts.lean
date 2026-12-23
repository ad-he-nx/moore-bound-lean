module

public import HalvingLinesStripLegality

@[expose] public section


namespace HalvingLines
open AllowableHalfPeriod
set_option maxRecDepth 5000
set_option maxHeartbeats 700000

theorem strip_color_rank_count30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (j : Fin 436) (c : Color) (label : Fin 10 → Fin 30) (injective : Function.Injective label)
    (own : ∀ a, blocks.color (label a) = c)
    (cover : ∀ x, blocks.color x = c → ∃ a, label a = x)
    (lower : ∀ a, 10 ≤ (trace.position (label a) j).val) :
    (Finset.univ.filter fun p : Fin 10 => blocks.color (trace.order j (stripBandPosition30 p)) = c).card =
      (Finset.univ.filter fun a : Fin 10 => (trace.position (label a) j).val < 20).card := by
  symm
  let f : (a : Fin 10) → a ∈ (Finset.univ.filter fun a : Fin 10 => (trace.position (label a) j).val < 20) → Fin 10 :=
    fun a h => ⟨(trace.position (label a) j).val - 10, by
      have := (Finset.mem_filter.mp h).2
      have := lower a
      omega⟩
  have pos (a : Fin 10) (h) : stripBandPosition30 (f a h) = trace.position (label a) j := by
    apply Fin.ext
    change 10 + ((trace.position (label a) j).val - 10) = (trace.position (label a) j).val
    have := lower a
    omega
  apply Finset.card_bij f
  · intro a ha
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [pos a ha]
    simpa only [position, Equiv.apply_symm_apply] using own a
  · intro a ha b hb eq
    apply injective
    apply (trace.order j).symm.injective
    change trace.position (label a) j = trace.position (label b) j
    rw [← pos a ha, ← pos b hb, eq]
  · intro p hp
    obtain ⟨a, labelEq⟩ := cover _ (Finset.mem_filter.mp hp).2
    have atPos : trace.position (label a) j = stripBandPosition30 p := by
      rw [labelEq]
      exact (trace.order j).symm_apply_apply _
    have member : a ∈ Finset.univ.filter (fun a : Fin 10 => (trace.position (label a) j).val < 20) := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [atPos]
      change 10 + p.val < 20
      have := p.isLt
      omega
    refine ⟨a, member, ?_⟩
    apply strip_band_position_injective30
    rw [pos a member, atPos]

theorem AC_strip_phase_counts30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) (j : Fin 436)
    (start : AC_snapshotA30 trace ≤ j) (finish : j ≤ AC_snapshotC30 trace) :
    (stripTracePhase30 trace blocks j).val =
      (Finset.univ.filter fun a : Fin 10 => (trace.position (firstTenLabel trace.mirror a) j).val < 20).card ∧
    (stripTracePhase30 trace blocks j).val =
      (Finset.univ.filter fun a : Fin 10 => 20 ≤ (trace.position (firstTenLabel trace a) j).val).card := by
  have counts (c : Color) (notB : c ≠ 1) :
      let V := (colorLeftView30 trace blocks c).view
      (Finset.univ.filter fun p : Fin 10 => blocks.color (trace.order j (stripBandPosition30 p)) = c).card =
        (Finset.univ.filter fun a : Fin 10 => (trace.position (firstTenLabel V a) j).val < 20).card := by
    let V := (colorLeftView30 trace blocks c).view
    apply strip_color_rank_count30 trace blocks j c (firstTenLabel V) (firstTenLabel_injective V)
    · intro a
      exact ((colorLeftView30 trace blocks c).leftmost _).mp (firstTenLabel_is_firstTen V a)
    · intro x own
      exact exists_firstTenLabel V x (((colorLeftView30 trace blocks c).leftmost _).mpr own)
    · intro a
      apply AC_active_above_first_block30 trace blocks tight j start finish
      have own := ((colorLeftView30 trace blocks c).leftmost _).mp (firstTenLabel_is_firstTen V a)
      rwa [own]
  have phase : (stripTracePhase30 trace blocks j).val =
      (Finset.univ.filter fun p : Fin 10 => blocks.color (trace.order j (stripBandPosition30 p)) = 2).card := by
    change (Finset.univ.filter fun p : Fin 10 => 6 ≤ (stripLabelClass30 trace blocks (trace.order j (stripBandPosition30 p))).val).card = _
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, strip_class_is_C30]
  refine ⟨phase.trans (counts 2 (by decide)), ?_⟩
  have partition :
      (Finset.univ.filter fun p : Fin 10 => blocks.color (trace.order j (stripBandPosition30 p)) = 0).card +
      (stripTracePhase30 trace blocks j).val = 10 := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun p : Fin 10 => blocks.color (trace.order j (stripBandPosition30 p)) = 0)
    rw [Finset.card_univ, Fintype.card_fin] at h
    have complement : (Finset.univ.filter fun p : Fin 10 => ¬ blocks.color (trace.order j (stripBandPosition30 p)) = 0) =
        (Finset.univ.filter fun p : Fin 10 => blocks.color (trace.order j (stripBandPosition30 p)) = 2) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have notB := AC_no_third_color_in_strip30 trace blocks tight j start finish (trace.order j (stripBandPosition30 p))
        (by simp only [position, Equiv.symm_apply_apply]; change 10 ≤ 10 + p.val; omega)
      have h := (blocks.color (trace.order j (stripBandPosition30 p))).isLt
      have ne : (blocks.color (trace.order j (stripBandPosition30 p))).val ≠ 1 := fun eq => notB (Fin.ext eq)
      constructor
      · intro nonzero
        apply Fin.ext
        have nz : (blocks.color (trace.order j (stripBandPosition30 p))).val ≠ 0 := fun eq => nonzero (Fin.ext eq)
        omega
      · intro eq
        rw [eq]
        decide
    rw [complement, ← phase] at h
    exact h
  have rankPartition := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun a : Fin 10 => (trace.position (firstTenLabel trace a) j).val < 20)
  simp only [Finset.card_univ, Fintype.card_fin, Nat.not_lt] at rankPartition
  have aCount := counts 0 (by decide)
  change (Finset.univ.filter fun p : Fin 10 => blocks.color (trace.order j (stripBandPosition30 p)) = 0).card =
    (Finset.univ.filter fun a : Fin 10 => (trace.position (firstTenLabel trace a) j).val < 20).card at aCount
  omega

end HalvingLines
