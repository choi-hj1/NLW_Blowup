module

public import NLW.Acoustic.OuterChartDataCombine

/-! # Subfamilies of charts

Section 4.4: the bounds for a family of charts hold for every subfamily with the same constants.
This is used to restrict to scales `ε` below a number depending on `R₀`.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

variable {P P' : Type*} {n N Λ : ℕ} {ε : P → ℝ} {lam : P → ℝ × ℝ → ℝ}
  {Y₁ Y : P → Set (ℝ × ℝ)} {χ heat : P → ℝ × ℝ → ℝ} {E : OuterChartEntry P}
  {f : P → InwardTraceParameters → ℝ}

theorem OuterChartJetBounded.reindex {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V K : P → Set F} {g : P → F → ℝ} (h : OuterChartJetBounded n V K g) (j : P' → P) :
    OuterChartJetBounded n (fun i ↦ V (j i)) (fun i ↦ K (j i)) fun i ↦ g (j i) :=
  ⟨fun i ↦ h.1 (j i), h.2.imp fun _ hC m hm i ↦ hC m hm (j i)⟩

theorem OuterChartEnvelopes.reindex (h : OuterChartEnvelopes lam) (j : P' → P) :
    OuterChartEnvelopes fun i ↦ lam (j i) :=
  ⟨fun i ↦ h.smooth (j i), fun i ↦ h.range (j i), fun m ↦ (h.jets m).imp fun _ hC i ↦ hC (j i)⟩

theorem OuterChartCutoffs.reindex (h : OuterChartCutoffs Y₁ Y χ) (j : P' → P) :
    OuterChartCutoffs (fun i ↦ Y₁ (j i)) (fun i ↦ Y (j i)) fun i ↦ χ (j i) :=
  ⟨fun i ↦ h.smooth (j i), fun m ↦ (h.jets m).imp fun _ hC i ↦ hC (j i),
    fun i ↦ h.eq_one (j i), fun i ↦ h.eq_zero (j i)⟩

/-- The inward fields of a subfamily. -/
@[expose] def OuterChartEntry.reindex (E : OuterChartEntry P) (j : P' → P) :
    OuterChartEntry P' where
  inward i := E.inward (j i)
  wave i := E.wave (j i)
  bow i := E.bow (j i)
  value i := E.value (j i)
  slope i := E.slope (j i)
  rest i := E.rest (j i)
  mean i := E.mean (j i)

theorem OuterChartEntryBounds.reindex (h : OuterChartEntryBounds N Λ ε lam Y E) (j : P' → P) :
    OuterChartEntryBounds N Λ (fun i ↦ ε (j i)) (fun i ↦ lam (j i)) (fun i ↦ Y (j i))
      (E.reindex j) where
  small i := h.small (j i)
  envelopes := h.envelopes.reindex j
  isOpen i := h.isOpen (j i)
  convex i := h.convex (j i)
  wave n := (h.wave n).reindex j
  bow n := (h.bow n).reindex j
  value n := (h.value n).reindex j
  slope n := (h.slope n).reindex j
  rest n := (h.rest n).reindex j
  inward_smooth i := h.inward_smooth (j i)
  inward_turn i := h.inward_turn (j i)
  wave_turn i := h.wave_turn (j i)
  rest_turn i := h.rest_turn (j i)
  deriv i := h.deriv (j i)
  one i := h.one (j i)
  split i := h.split (j i)

theorem OuterChartHeat.reindex {m : P → ℝ × ℝ → ℝ} (h : OuterChartHeat ε Y m heat)
    (j : P' → P) : OuterChartHeat (fun i ↦ ε (j i)) (fun i ↦ Y (j i)) (fun i ↦ m (j i))
      fun i ↦ heat (j i) :=
  ⟨fun i ↦ h.mean (j i), fun n ↦ (h.bounded n).reindex j, fun i ↦ h.laplacian (j i)⟩

theorem OuterChartArrival.reindex (H : OuterChartArrival N Λ ε lam Y₁ Y χ heat E f)
    (j : P' → P) : OuterChartArrival N Λ (fun i ↦ ε (j i)) (fun i ↦ lam (j i))
      (fun i ↦ Y₁ (j i)) (fun i ↦ Y (j i)) (fun i ↦ χ (j i)) (fun i ↦ heat (j i))
        (E.reindex j) fun i ↦ f (j i) where
  entry := H.entry.reindex j
  isOpen i := H.isOpen (j i)
  subset i := H.subset (j i)
  cutoffs := H.cutoffs.reindex j
  heat := H.heat.reindex j
  first n := (H.first n).reindex j
  first_turn i := H.first_turn (j i)
  first_eq i := H.first_eq (j i)

theorem OuterChartTraces.reindex {c : P → (ℝ × ℝ) → OutgoingLabel → ℂ} (h : OuterChartTraces c)
    (j : P' → P) : OuterChartTraces fun i ↦ c (j i) :=
  ⟨fun i ↦ h.smooth (j i), h.moments.imp fun _ hM ↦ ⟨hM.1, hM.2.1, fun i ↦ hM.2.2 (j i)⟩⟩

end NLW
