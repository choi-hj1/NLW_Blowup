module

public import NLW.Acoustic.GraphJoinSignedDiagonalBalance

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Classical ContDiff Topology NNReal ENNReal ComplexConjugate SchwartzMap

namespace NLW

local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket

/-- A time-slab cutoff with a fixed profile in the relative radius.
Support of `χ` in `[exp a, exp b]` puts the logarithm of the relative radius
in `[a, b]` wherever the amplitude is nonzero. -/
def graphJoinFixedLogBandAmplitude
    (s : ℕ → Set ℝ) (χ : ℝ → ℝ) (H N : ℕ → ℝ → ℝ)
    (g : ℕ → ℝ → Space → Space → ℂ) (n : ℕ) (t : ℝ) (z ξ : Space) : ℂ :=
  if t ∈ s n then (χ (H n t * J ξ / N n t) : ℂ) * g n t z ξ else 0

/-- The signed diagonal rapid difference vanishes for a fixed relative cutoff
profile with uniform order-zero Weyl jet bounds. The reciprocal scale bound
needed for integrability is only on the time slab and can depend on the
sequence index. This does not give bounds for narrowing relative windows. -/
theorem tendsto_graph_join_signed_rapid_difference_fixed_log_band
    {s : ℕ → Set ℝ} (hs : ∀ n, MeasurableSet (s n))
    {χ : ℝ → ℝ} (hχm : Measurable χ)
    {a b : ℝ} (ha : 0 < a)
    (hχs : ∀ r ∉ Icc (Real.exp a) (Real.exp b), χ r = 0)
    {H N : ℕ → ℝ → ℝ} {R D : ℕ → ℝ}
    (hH : ∀ n t, 0 < H n t) (hHm : ∀ n, Measurable (H n))
    (hρm : ∀ n, Measurable (fun w : ℝ × Space × Space ↦
      H n w.1 * J w.2.2 / N n w.1))
    (hR : ∀ n, 0 < R n) (hRlim : Tendsto R atTop atTop)
    (hRN : ∀ n t, t ∈ s n → R n ≤ N n t)
    (hD : ∀ n, 0 ≤ D n)
    (hHD : ∀ n t, t ∈ s n → (H n t ^ 2)⁻¹ ≤ D n)
    {g p : ℕ → ℝ → Space → Space → ℂ}
    (hgm : ∀ n, Measurable (fun w : ℝ × Space × Space ↦ g n w.1 w.2.1 w.2.2))
    (hpm : ∀ n, Measurable (fun w : ℝ × Space × Space ↦ p n w.1 w.2.1 w.2.2))
    (hgr : ∀ n t z ξ, conj (g n t (-z) ξ) = g n t z ξ)
    (hpr : ∀ n t z ξ, conj (p n t (-z) ξ) = p n t z ξ)
    {K G L : ℝ} (hL : 0 ≤ L)
    (hχK : ∀ r, ‖χ r‖ ≤ K)
    (hgG : ∀ n t z ξ, ‖g n t z ξ‖ ≤ G)
    (hpL : ∀ n t z ξ, ‖p n t z ξ‖ ≤ L)
    (hq : ∀ n t, WeylAmplitudeBounds (graphJoinFixedLogBandAmplitude s χ H N g n t) 0)
    (hp : ∀ n t, WeylAmplitudeBounds (p n t) (-1))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hqB : ∀ n t, (hq n t).C₀ ≤ A ∧ (hq n t).C₁ ≤ A)
    (hpB : ∀ n t, (hp n t).C₀ ≤ B ∧ (hp n t).C₁ ≤ B)
    {u : ℕ → FT → ℂ} (hum : ∀ n, Measurable (u n))
    (huw₂ : ∀ n, MemLp (fun w : FT ↦ max 1 (J w.2) • u n w) 2 MFT)
    {U : ℝ} (hUw : ∀ n, lpNorm (fun w : FT ↦ max 1 (J w.2) • u n w) 2 MFT ≤ U) :
    let ν := highSignedShiftMeasure
    let q := graphJoinFixedLogBandAmplitude s χ H N g
    let P (n : ℕ) (t : ℝ) := (H n t ^ 2)⁻¹ • p n t
    let V (n : ℕ) (w : FT) := weylFourierOp ν (P n w.1)
      (fun ξ ↦ u n (w.1, ξ)) w.2
    Tendsto (fun n ↦ 2 * (graphJoinMidpointPairing ν (q n) (V n) (u n)).im)
      atTop (𝓝 0) := by
  let q := graphJoinFixedLogBandAmplitude s χ H N g
  let P (n : ℕ) (t : ℝ) := (H n t ^ 2)⁻¹ • p n t
  let ε (n : ℕ) := (R n ^ 2)⁻¹
  have hqs (n : ℕ) (t : ℝ) (ht : t ∉ s n) : q n t = 0 := by
    funext z ξ
    simp only [q, graphJoinFixedLogBandAmplitude, if_neg ht, Pi.zero_apply]
  have hqm (n : ℕ) :
      Measurable (fun w : ℝ × Space × Space ↦ q n w.1 w.2.1 w.2.2) := by
    change Measurable (fun w : ℝ × Space × Space ↦
      if w.1 ∈ s n then
        (χ (H n w.1 * J w.2.2 / N n w.1) : ℂ) * g n w.1 w.2.1 w.2.2
      else 0)
    exact Measurable.ite (measurable_fst (hs n))
      ((Complex.continuous_ofReal.measurable.comp (hχm.comp (hρm n))).mul (hgm n))
      measurable_const
  have hPm (n : ℕ) :
      Measurable (fun w : ℝ × Space × Space ↦ P n w.1 w.2.1 w.2.2) := by
    let f : ℝ × Space × Space → ℝ := fun w ↦ H n w.1
    have hf : Measurable f := (hHm n).comp measurable_fst
    change Measurable (fun w : ℝ × Space × Space ↦
      (f w ^ 2)⁻¹ • p n w.1 w.2.1 w.2.2)
    simp only [pow_two]
    change Measurable ((f * f)⁻¹ •
      (fun w : ℝ × Space × Space ↦ p n w.1 w.2.1 w.2.2))
    exact (hf.mul hf).inv.smul (hpm n)
  have hqr (n : ℕ) (t : ℝ) (z ξ : Space) : conj (q n t (-z) ξ) = q n t z ξ := by
    by_cases ht : t ∈ s n
    · simp only [q, graphJoinFixedLogBandAmplitude, if_pos ht, map_mul,
        Complex.conj_ofReal, hgr n t z ξ]
    · simp [hqs n t ht]
  have hqNorm (n : ℕ) (t : ℝ) (z ξ : Space) : ‖q n t z ξ‖ ≤ K * G := by
    have hK : 0 ≤ K := (norm_nonneg (χ 0)).trans (hχK 0)
    have hG : 0 ≤ G := (norm_nonneg (g n t z ξ)).trans (hgG n t z ξ)
    by_cases ht : t ∈ s n
    · simp only [q, graphJoinFixedLogBandAmplitude, if_pos ht, norm_mul, Complex.norm_real]
      exact mul_le_mul (hχK _) (hgG n t z ξ) (norm_nonneg _) hK
    · simpa [hqs n t ht] using mul_nonneg hK hG
  have hPNorm (n : ℕ) (t : ℝ) (ht : t ∈ s n) (z ξ : Space) :
      ‖P n t z ξ‖ ≤ D n * L := by
    have h0 : 0 ≤ (H n t ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
    change ‖(H n t ^ 2)⁻¹ • p n t z ξ‖ ≤ D n * L
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_mul (hHD n t ht) (hpL n t z ξ) (norm_nonneg _) (hD n)
  have hε₀ (n : ℕ) : 0 ≤ ε n := inv_nonneg.mpr (sq_nonneg _)
  have hε : Tendsto ε atTop (𝓝 0) := by
    have hi : Tendsto (fun n ↦ (R n)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp hRlim
    simpa [ε, inv_pow] using hi.pow 2
  have hband : ∀ᶠ n in atTop, ∀ t, q n t = 0 ∨
      (0 < N n t ∧ (N n t ^ 2)⁻¹ ≤ ε n ∧
        ∀ z ξ, H n t * J ξ < N n t → q n t z ξ = 0) := by
    refine Eventually.of_forall (fun n t ↦ ?_)
    by_cases ht : t ∈ s n
    · have hle := hRN n t ht
      have hNt : 0 < N n t := (hR n).trans_le hle
      have hsq : R n ^ 2 ≤ N n t ^ 2 := by
        simpa only [pow_two] using mul_le_mul hle hle (hR n).le hNt.le
      have hRsq : 0 < R n ^ 2 := sq_pos_of_pos (hR n)
      have hinv : (N n t ^ 2)⁻¹ ≤ ε n := by
        simpa only [ε, one_div] using one_div_le_one_div_of_le hRsq hsq
      refine Or.inr ⟨hNt, hinv, fun z ξ hlt ↦ ?_⟩
      have hratio : H n t * J ξ / N n t < 1 :=
        (div_lt_iff₀ hNt).mpr (by simpa only [one_mul] using hlt)
      have hexp : 1 < Real.exp a := by
        simpa only [Real.exp_zero] using (Real.exp_lt_exp.mpr ha)
      have hnot : H n t * J ξ / N n t ∉ Icc (Real.exp a) (Real.exp b) :=
        fun hm ↦ (not_le_of_gt (hratio.trans hexp)) hm.1
      simp only [q, graphJoinFixedLogBandAmplitude, if_pos ht, hχs _ hnot,
        Complex.ofReal_zero, zero_mul]
    · exact Or.inl (hqs n t ht)
  have hdom (n : ℕ) (w : FT) :
      ‖u n w‖ ≤ ‖max 1 (J w.2) • u n w‖ := by
    have hw : (1 : ℝ) ≤ max 1 (J w.2) := le_max_left _ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_trans zero_le_one hw)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hw (norm_nonneg (u n w))
  have hdomAE (n : ℕ) : ∀ᵐ w ∂MFT, ‖u n w‖ ≤ ‖max 1 (J w.2) • u n w‖ :=
    Eventually.of_forall (hdom n)
  have hu₂ (n : ℕ) : MemLp (u n) 2 MFT :=
    (huw₂ n).of_le (hum n).aestronglyMeasurable (hdomAE n)
  have hU (n : ℕ) : lpNorm (u n) 2 MFT ≤ U := by
    have hle : lpNorm (u n) 2 MFT ≤
        lpNorm (fun w : FT ↦ max 1 (J w.2) • u n w) 2 MFT := by
      have hg := huw₂ n
      have hd := hdomAE n
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae (hum n).aestronglyMeasurable hd)
    exact hle.trans (hUw n)
  apply tendsto_graph_join_diagonal_rapid_difference
    hH hHm hq hp hA hB hqB hpB hqm hpm hqr hpr hε₀ hε hband hum hu₂ hU
  intro n
  exact integrable_graph_join_rapid_difference_on_slab
    (hs n) (hqs n) (hqm n) (hPm n) (mul_nonneg (hD n) hL)
    (hqNorm n) (hPNorm n) (hum n) (hu₂ n)

end NLW
