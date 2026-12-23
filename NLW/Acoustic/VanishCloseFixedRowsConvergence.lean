module

public import NLW.Acoustic.VanishCloseFixedRowsLimit

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Convergence of the coefficients from their joint regularity

Appendix B.4, (B.19). Take a metric and a drift which are functions of a radius (in the application
the square root of the scale), the phase on the torus and the position, jointly `C⁸` through the
radius zero and constant off a ball in the position. By compactness their position derivatives are
bounded, and converge to those at the radius zero, uniformly over the torus.

* `exists_fixedRows_family_jets`: bounds and convergence of the position derivatives.
* `exists_fixedRows_scalar_amp`: Fourier coefficients of a scalar function.
* `fixedRowsCoefficients_of_symbols`: converging coefficients from joint symbols.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform InnerProductSpace Topology

namespace NLW

local notation "CT" => ScalarCoordinates 3

/-- The difference of the position derivatives at two parameters. -/
theorem norm_iteratedFDeriv_fixedRows_slice_sub_le {P E F : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : P × E → F} {n : ℕ} (hf : ContDiff ℝ n f) (p q : P) (y : E) :
    ‖iteratedFDeriv ℝ n (fun x ↦ f (p, x) - f (q, x)) y‖ ≤
      ‖iteratedFDeriv ℝ n f (p, y) - iteratedFDeriv ℝ n f (q, y)‖ := by
  let L := ContinuousLinearMap.inr ℝ P E
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ P E
  have h (p : P) : iteratedFDeriv ℝ n (fun x ↦ f (p, x)) y =
      (iteratedFDeriv ℝ n f (p, y)).compContinuousLinearMap fun _ ↦ L := by
    let g (z : P × E) := f ((p, 0) + z)
    have hg : ContDiff ℝ n g := hf.comp (contDiff_const.add contDiff_id)
    have he : (fun x ↦ f (p, x)) = g ∘ L := by
      funext x
      simp [g, L]
    have hs : iteratedFDeriv ℝ n g (L y) = iteratedFDeriv ℝ n f (p, y) := by
      rw [iteratedFDeriv_comp_add_left]
      simp [L]
    rw [he, L.iteratedFDeriv_comp_right hg y le_rfl, hs]
  have hs (p : P) : ContDiffAt ℝ n (fun x ↦ f (p, x)) y :=
    (hf.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  have e : iteratedFDeriv ℝ n (fun x ↦ f (p, x) - f (q, x)) y =
      (iteratedFDeriv ℝ n f (p, y) - iteratedFDeriv ℝ n f (q, y)).compContinuousLinearMap
        fun _ ↦ L := by
    refine (iteratedFDeriv_sub_apply (hs p) (hs q)).trans ?_
    rw [h, h]
    ext v
    simp
  rw [e]
  refine ((iteratedFDeriv ℝ n f (p, y) -
    iteratedFDeriv ℝ n f (q, y)).norm_compContinuousLinearMap_le (fun _ ↦ L)).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

/-- A continuous function on the parameters is close to its value at the radius zero. -/
theorem exists_fixedRows_radius_close {E : Type*} [NormedAddCommGroup E]
    {J : (ℝ × WeylPhaseAmbient) × Space → E} (hJ : Continuous J) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d > (0 : ℝ), ∀ ρ ∈ Icc 0 d, ∀ p ∈ weylPhaseTorus, ∀ y ∈ closedBall (0 : Space) r,
      ‖J ((ρ, p), y) - J ((0, p), y)‖ ≤ ε := by
  have hK : IsCompact ((Icc (0 : ℝ) 1 ×ˢ weylPhaseTorus) ×ˢ closedBall (0 : Space) r) :=
    (isCompact_Icc.prod isCompact_weylPhaseTorus).prod (isCompact_closedBall _ _)
  obtain ⟨d, hd, h⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hJ.continuousOn) ε hε
  refine ⟨min 1 (d / 2), lt_min one_pos (half_pos hd), fun ρ hρ p hp y hy ↦ ?_⟩
  have hρ₁ : ρ ≤ 1 := hρ.2.trans (min_le_left _ _)
  have hρ₂ : ρ ≤ d / 2 := hρ.2.trans (min_le_right _ _)
  have e : dist (((ρ, p), y) : (ℝ × WeylPhaseAmbient) × Space) ((0, p), y) = ρ := by
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, Real.dist_eq, sub_zero,
      abs_of_nonneg hρ.1, max_eq_left hρ.1, max_eq_left hρ.1]
  have h₁ := h ((ρ, p), y) ⟨⟨⟨hρ.1, hρ₁⟩, hp⟩, hy⟩ ((0, p), y) ⟨⟨⟨le_rfl, zero_le_one⟩, hp⟩, hy⟩
    (by rw [e]; linarith)
  rw [dist_eq_norm] at h₁
  exact h₁.le

/-- Position derivatives of a jointly regular family, equal to a constant off a ball: bounds for
the difference with the constant, and convergence at the radius zero. -/
theorem exists_fixedRows_family_jets {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    {f : ℝ × (WeylPhaseAmbient × Space) → F} (hf : ContDiff ℝ k f) {r : ℝ} {c : F}
    (hs : ∀ ρ p y, r ≤ ‖y‖ → f (ρ, p, y) = c) :
    (∀ ρ₁ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ ρ ∈ Icc 0 ρ₁, ∀ p ∈ weylPhaseTorus, ∀ n ≤ k, ∀ y,
      ‖iteratedFDeriv ℝ n (fun x ↦ f (ρ, p, x) - c) y‖ ≤ L) ∧
    ∀ ε > (0 : ℝ), ∃ d > (0 : ℝ), ∀ ρ ∈ Icc 0 d, ∀ p ∈ weylPhaseTorus, ∀ n ≤ k, ∀ y,
      ‖iteratedFDeriv ℝ n (fun x ↦ f (ρ, p, x) - f (0, p, x)) y‖ ≤ ε := by
  -- outside the ball
  have hout {u : Space → F} (hu : ∀ y, r ≤ ‖y‖ → u y = 0) {y : Space} (hy : ¬‖y‖ ≤ r) (n : ℕ) :
      iteratedFDeriv ℝ n u y = 0 := by
    have he : u =ᶠ[𝓝 y] fun _ ↦ 0 :=
      Filter.mem_of_superset ((isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.mp hy))
        fun x hx ↦ hu x (le_of_lt hx)
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ he n).eq_of_nhds, iteratedFDeriv_fun_zero]
  let g : (ℝ × WeylPhaseAmbient) × Space → F := fun x ↦ f (x.1.1, x.1.2, x.2)
  have hg : ContDiff ℝ k g :=
    hf.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd))
  have hgn {n : ℕ} (hn : n ≤ k) : ContDiff ℝ n g := hg.of_le (by exact_mod_cast hn)
  have hKc (ρ₁ : ℝ) : IsCompact ((Icc (0 : ℝ) ρ₁ ×ˢ weylPhaseTorus) ×ˢ closedBall (0 : Space) r) :=
    (isCompact_Icc.prod isCompact_weylPhaseTorus).prod (isCompact_closedBall _ _)
  constructor
  · intro ρ₁
    let g₁ : (ℝ × WeylPhaseAmbient) × Space → F := fun x ↦ g x - c
    have hg₁ : ContDiff ℝ k g₁ := hg.sub contDiff_const
    have h (n : ℕ) : ∃ L : ℝ, n ≤ k → ∀ ρ ∈ Icc 0 ρ₁, ∀ p ∈ weylPhaseTorus, ∀ y ∈ closedBall 0 r,
        ‖iteratedFDeriv ℝ n g₁ ((ρ, p), y)‖ ≤ L := by
      by_cases hn : n ≤ k
      · obtain ⟨L, hL⟩ := (hKc ρ₁).exists_bound_of_continuousOn
          (hg₁.continuous_iteratedFDeriv (by exact_mod_cast hn : (n : ℕ∞ω) ≤ k)).continuousOn
        exact ⟨L, fun _ ρ hρ p hp y hy ↦ hL ((ρ, p), y) ⟨⟨hρ, hp⟩, hy⟩⟩
      · exact ⟨0, fun h ↦ absurd h hn⟩
    choose L hL using h
    refine ⟨∑ n ∈ Finset.range (k + 1), |L n|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
      fun ρ hρ p hp n hn y ↦ ?_⟩
    have hle : |L n| ≤ ∑ n ∈ Finset.range (k + 1), |L n| :=
      Finset.single_le_sum (f := fun n ↦ |L n|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    by_cases hy : ‖y‖ ≤ r
    · exact (norm_iteratedFDeriv_fixedRows_slice_le (f := g₁)
        (hg₁.of_le (by exact_mod_cast hn)) (ρ, p) y).trans
        ((hL n hn ρ hρ p hp y (mem_closedBall_zero_iff.mpr hy)).trans ((le_abs_self _).trans hle))
    · rw [hout (fun y hy ↦ by rw [hs ρ p y hy, sub_self]) hy n, norm_zero]
      exact (abs_nonneg _).trans hle
  · intro ε hε
    have h (n : ℕ) : ∃ d > (0 : ℝ), n ≤ k → ∀ ρ ∈ Icc 0 d, ∀ p ∈ weylPhaseTorus, ∀ y ∈ closedBall 0 r,
        ‖iteratedFDeriv ℝ n g ((ρ, p), y) - iteratedFDeriv ℝ n g ((0, p), y)‖ ≤ ε := by
      by_cases hn : n ≤ k
      · obtain ⟨d, hd, h⟩ := exists_fixedRows_radius_close
          (hg.continuous_iteratedFDeriv (by exact_mod_cast hn : (n : ℕ∞ω) ≤ k)) r hε
        exact ⟨d, hd, fun _ ↦ h⟩
      · exact ⟨1, one_pos, fun h ↦ absurd h hn⟩
    choose d hd hd' using h
    have hmin (m : ℕ) : ∃ e > (0 : ℝ), ∀ n ≤ m, e ≤ d n := by
      induction m with
      | zero => exact ⟨d 0, hd 0, fun n hn ↦ by rw [Nat.le_zero.mp hn]⟩
      | succ m ih =>
        obtain ⟨e, he, h⟩ := ih
        refine ⟨min e (d (m + 1)), lt_min he (hd _), fun n hn ↦ ?_⟩
        rcases Nat.le_succ_iff.mp hn with hn | hn
        · exact (min_le_left _ _).trans (h n hn)
        · rw [hn]
          exact min_le_right _ _
    obtain ⟨e, he, hed⟩ := hmin k
    refine ⟨e, he, fun ρ hρ p hp n hn y ↦ ?_⟩
    by_cases hy : ‖y‖ ≤ r
    · exact (norm_iteratedFDeriv_fixedRows_slice_sub_le (hgn hn) (ρ, p) (0, p) y).trans
        (hd' n hn ρ ⟨hρ.1, hρ.2.trans (hed n hn)⟩ p hp y (mem_closedBall_zero_iff.mpr hy))
    · rw [hout (fun y hy ↦ by rw [hs ρ p y hy, hs 0 p y hy, sub_self]) hy n, norm_zero]
      exact hε.le

/-- The Fourier coefficients of a scalar function supported in a ball. -/
theorem exists_fixedRows_scalar_amp (r : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Space → ℂ) (L : ℝ),
    ContDiff ℝ 8 f → (∀ y, r ≤ ‖y‖ → f y = 0) → (∀ n ≤ 8, ∀ y, ‖iteratedFDeriv ℝ n f y‖ ≤ L) →
      FixedRowsAmp (C * L) fun z _ ↦ 𝓕 f z := by
  obtain ⟨C, hC, h⟩ := exists_fixedRows_fourier_decay r
  refine ⟨C, hC, fun f L hf hs hL ↦ ⟨?_, fun z _ ↦ h f L hf hs hL z⟩⟩
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner)
      (hf.continuous.integrable_of_hasCompactSupport (hasCompactSupport_fixedRows hs))
  exact hc.measurable.comp measurable_fst

/-- Appendix B.4, (B.19): coefficients given by joint symbols at a radius which tends to zero. The
limiting metric is the symbol at the radius zero. -/
theorem fixedRowsCoefficients_of_symbols {m : ℝ × (WeylPhaseAmbient × Space) → Space →L[ℝ] Space}
    {k : ℝ × (WeylPhaseAmbient × Space) → Space} (hm : ContDiff ℝ 8 m) (hk : ContDiff ℝ 8 k) {r : ℝ}
    (hmr : ∀ ρ p y, r ≤ ‖y‖ → m (ρ, p, y) = ContinuousLinearMap.id ℝ Space)
    (hkr : ∀ ρ p y, r ≤ ‖y‖ → k (ρ, p, y) = 0) {phase : ℕ → ℝ → WeylPhaseAmbient}
    (hp : ∀ n t, phase n t ∈ weylPhaseTorus) {S : ℕ → Set ℝ} {ρ : ℕ → ℝ → ℝ} {ρ₁ : ℝ}
    (hρ₁ : ∀ n, ∀ t ∈ S n, ρ n t ∈ Icc 0 ρ₁)
    (hρ : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ t ∈ S n, ρ n t ≤ ε) {D : ℕ → Fin 3 → CT → ℝ}
    {g : ℕ → Fin 3 → Fin 3 → CT → ℝ} (hD : ∀ n i, ContDiff ℝ ∞ (D n i))
    (hg : ∀ n i j, ContDiff ℝ ∞ (g n i j)) (hDc : ∀ n i a, HasCompactSupport (D n i ∘ scalarSliceMap a))
    (hgc : ∀ n i j a,
      HasCompactSupport ((fun x ↦ g n i j x - if i = j then 1 else 0) ∘ scalarSliceMap a))
    (hDe : ∀ n, ∀ t ∈ S n, ∀ i y, D n i (scalarSliceMap t y) = k (ρ n t, phase n t, y) i)
    (hge : ∀ n, ∀ t ∈ S n, ∀ i j y,
      g n i j (scalarSliceMap t y) = m (ρ n t, phase n t, y) (EuclideanSpace.single j 1) i) :
    FixedRowsCoefficients r (fun x ↦ m (0, x)) phase S D g := by
  refine ⟨hD, hg, hDc, hgc, ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨L, hL₀, hL⟩ := (exists_fixedRows_family_jets (k := 8) hk hkr).1 ρ₁
    obtain ⟨C, hC, h⟩ := exists_fixedRows_scalar_amp r
    refine ⟨C * L, mul_nonneg hC hL₀, fun n t ht i ↦ ?_⟩
    let l : Space →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i)
    have hl : ‖l‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      change ‖((x i : ℝ) : ℂ)‖ ≤ 1 * ‖x‖
      rw [Complex.norm_real, one_mul]
      exact PiLp.norm_apply_le x i
    have hks : ContDiff ℝ 8 fun y ↦ k (ρ n t, phase n t, y) :=
      hk.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
    have h₁ := h (l ∘ fun y ↦ k (ρ n t, phase n t, y)) L (l.contDiff.comp hks)
      (fun y hy ↦ by rw [comp_apply, hkr _ _ y hy, map_zero]) fun m hm y ↦ by
        refine (l.norm_iteratedFDeriv_comp_left hks.contDiffAt (by exact_mod_cast hm)).trans ?_
        refine (mul_le_of_le_one_left (norm_nonneg _) hl).trans ?_
        have := hL (ρ n t) (hρ₁ n t ht) (phase n t) (hp n t) m hm y
        simpa only [sub_zero] using this
    have e : (fun (z _ : Space) ↦ scalarSpatialFourier (fun x ↦ (D n i x : ℂ)) (t, z)) =
        fun z _ ↦ 𝓕 (l ∘ fun y ↦ k (ρ n t, phase n t, y)) z := by
      funext z _
      refine congrArg (fun f : Space → ℂ ↦ 𝓕 f z) (funext fun y ↦ ?_)
      exact congrArg Complex.ofReal (hDe n t ht i y)
    rw [e]
    exact h₁
  · obtain ⟨d, hd, h⟩ := (exists_fixedRows_family_jets (k := 8) hm hmr).2 ε hε
    filter_upwards [hρ d hd] with n hn t ht
    exact ⟨fun y ↦ m (ρ n t, phase n t, y), hge n t ht,
      hm.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)), hmr _ _,
      h (ρ n t) ⟨(hρ₁ n t ht).1, hn t ht⟩ (phase n t) (hp n t)⟩

end NLW
