module

public import NLW.Scalar.BackwardCoefficientMoment
public import NLW.Scalar.BackwardTestIntegral

import Mathlib.Tactic.Ring

/-! # Low-moment bounds for physical backward wave coefficients

A smooth real coefficient with a spatially compact remainder has an exact
Fourier profile. The required moments are controlled directly by the low
spatial derivatives on the full time tail.
-/

public section

open Filter MeasureTheory Set FourierTransform
open scoped ContDiff ENNReal FourierTransform SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "S" => 𝓢(Space, ℂ)

private theorem physical_constant_of_match {z : ℂ} {f : S} {q : ℝ} {K : Set Space}
    (hK : IsCompact K) (he : ∀ x ∉ K, backwardBesselPhysicalCoefficient z f x = (q : ℂ)) :
    z = q := by
  have hdec : Tendsto (backwardBesselPhysicalCoefficient z f) (cocompact Space) (𝓝 z) := by
    change Tendsto (fun x ↦ z + (𝓕⁻ f : S) x) (cocompact Space) (𝓝 z)
    simpa only [add_zero] using
      (tendsto_const_nhds (x := z)).add (SchwartzMap.tendsto_cocompact (𝓕⁻ f : S))
  have heq : backwardBesselPhysicalCoefficient z f =ᶠ[cocompact Space] fun _ ↦ (q : ℂ) :=
    Filter.Eventually.mono hK.compl_mem_cocompact he
  exact tendsto_nhds_unique hdec ((tendsto_congr' heq).mpr tendsto_const_nhds)

private theorem physical_time_deriv_of_constant_off_support
    {C : ST → ℝ} {c : ℝ → ℝ} {K : Set Space}
    (hC : ContDiff ℝ ∞ C) (hc : ContDiff ℝ ∞ c)
    (hcompact : ∀ t x, x ∉ K → C (t, x) = c t)
    (t : ℝ) (x : Space) (hx : x ∉ K) :
    fderiv ℝ C (t, x) (1, 0) = deriv c t := by
  have hpath : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have h := ((hC.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t hpath)
  change HasDerivAt (fun s : ℝ ↦ C (s, x)) _ t at h
  rw [show (fun s : ℝ ↦ C (s, x)) = c from funext (fun s ↦ hcompact s x hx)] at h
  exact h.unique ((hc.differentiable (by simp) t).hasDerivAt)

/-- A smooth real coefficient equal to a spatial constant off a compact set
has an exact forward Fourier profile for its remainder and its time derivative. -/
theorem exists_backwardBesselCoefficientFamily_actual_fourier {C : ST → ℝ} {c : ℝ → ℝ}
    {K : Set Space} (hC : ContDiff ℝ ∞ C) (hc : ContDiff ℝ ∞ c) (hK : IsCompact K)
    (hs : ∀ t x, x ∉ K → C (t, x) = c t) :
    ∃ f : BackwardBesselCoefficientFamily,
      (∀ t, f.constant t = (c t : ℂ)) ∧
      (∀ t, f.constantDeriv t = ((deriv c t : ℝ) : ℂ)) ∧
      (∀ t x, backwardBesselPhysicalCoefficient (f.constant t) (f.profile t) x = (C (t, x) : ℂ)) ∧
      (∀ t x, backwardBesselPhysicalCoefficient (f.constantDeriv t) (f.profileDeriv t) x =
        (fderiv ℝ C (t, x) (1, 0) : ℂ)) ∧
      (∀ t, (⇑(f.profile t)) = 𝓕 (fun x ↦ (↑(C (t, x) - c t) : ℂ))) ∧
      (∀ t, (⇑(f.profileDeriv t)) =
        𝓕 (fun x ↦ (↑(fderiv ℝ C (t, x) (1, 0) - deriv c t) : ℂ))) := by
  obtain ⟨f, hf, hdf⟩ := exists_backwardBesselCoefficientFamily_of_compact_remainder hC hc hK hs
  have hconst (t : ℝ) : f.constant t = (c t : ℂ) :=
    physical_constant_of_match hK (fun x hx ↦ by rw [hf, hs t x hx])
  have hconstDeriv (t : ℝ) : f.constantDeriv t = ((deriv c t : ℝ) : ℂ) :=
    physical_constant_of_match hK (fun x hx ↦ by
      rw [hdf, physical_time_deriv_of_constant_off_support hC hc hs t x hx])
  refine ⟨f, hconst, hconstDeriv, hf, hdf, ?_, ?_⟩
  · intro t
    have he : (⇑(𝓕⁻ (f.profile t) : S)) = (fun x ↦ (↑(C (t, x) - c t) : ℂ)) := by
      funext x
      have hx := hf t x
      rw [backwardBesselPhysicalCoefficient, hconst, add_comm] at hx
      rw [Complex.ofReal_sub, eq_sub_iff_add_eq]
      exact hx
    rw [← he, ← SchwartzMap.fourier_coe, fourier_fourierInv_eq]
  · intro t
    have he : (⇑(𝓕⁻ (f.profileDeriv t) : S)) =
        (fun x ↦ (↑(fderiv ℝ C (t, x) (1, 0) - deriv c t) : ℂ)) := by
      funext x
      have hx := hdf t x
      rw [backwardBesselPhysicalCoefficient, hconstDeriv, add_comm] at hx
      rw [Complex.ofReal_sub, eq_sub_iff_add_eq]
      exact hx
    rw [← he, ← SchwartzMap.fourier_coe, fourier_fourierInv_eq]

/-- The support-dependent constant for the absolute Fourier moment of a real
compact remainder. -/
@[expose] noncomputable def backwardPhysicalMomentConstant (j : ℕ) (K : Set Space) : ℝ :=
  fourierL1Constant * (2 ^ (j + 2) * (1 + 3 ^ (j + 2))) * Real.sqrt (volume.real K)

private theorem physical_moment_constant_nonneg (j : ℕ) (K : Set Space) :
    0 ≤ backwardPhysicalMomentConstant j K := by
  have := fourierL1Constant_nonneg
  unfold backwardPhysicalMomentConstant
  positivity

/-- An actual Fourier coefficient's degree-j absolute moment is bounded by
spatial derivative bounds of orders zero and j+2 on its compact real remainder. -/
theorem backwardBesselMoment_le_of_real_compact_remainder {a : S} {f : Space → ℝ}
    {K : Set Space} {M : ℝ} (j : ℕ) (hK : IsCompact K) (hM : 0 ≤ M)
    (hf : ContDiff ℝ ∞ f) (hs : ∀ x ∉ K, f x = 0)
    (ha : (a : Space → ℂ) = 𝓕 (fun x ↦ (f x : ℂ)))
    (hzero : ∀ x, ‖f x‖ ≤ M) (hjet : ∀ x, ‖iteratedFDeriv ℝ (j + 2) f x‖ ≤ M) :
    backwardBesselMoment (j : ℤ) a ≤ backwardPhysicalMomentConstant j K * M := by
  let F : Space → ℂ := fun x ↦ (f x : ℂ)
  have hF : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp hf
  have hsF : tsupport F ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hnot
    exact hx (by simp only [F, hs x hnot, Complex.ofReal_zero])
  have h₀ : ∀ x, ‖F x‖ ≤ M := fun x ↦ by simpa only [F, Complex.norm_real] using hzero x
  have hN (x : Space) : ‖iteratedFDeriv ℝ (j + 2) F x‖ ≤ M := by
    change ‖iteratedFDeriv ℝ (j + 2) (Complex.ofRealLI ∘ f) x‖ ≤ M
    rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left hf.contDiffAt (by simp)]
    exact hjet x
  have h := (integrable_japaneseBracket_pow_norm_fourier_of_tsupport_subset j hF hK hsF hM h₀ hN).2
  simpa only [backwardBesselMoment, Int.natAbs_natCast, ha, backwardPhysicalMomentConstant] using h

/-- One coefficient bound for the drift moments of order five, metric moments
of order four, and differentiated metric moments of order zero. -/
@[expose] noncomputable def backwardPhysicalUniformMomentBound (K : Set Space) (M : ℝ) : ℝ :=
  M + backwardPhysicalMomentConstant 5 K * M + backwardPhysicalMomentConstant 4 K * M +
    backwardPhysicalMomentConstant 0 K * M

private theorem physical_uniform_constant_bounds (K : Set Space) {M : ℝ} (hM : 0 ≤ M) :
    M ≤ backwardPhysicalUniformMomentBound K M ∧
    backwardPhysicalMomentConstant 5 K * M ≤ backwardPhysicalUniformMomentBound K M ∧
    backwardPhysicalMomentConstant 4 K * M ≤ backwardPhysicalUniformMomentBound K M ∧
    backwardPhysicalMomentConstant 0 K * M ≤ backwardPhysicalUniformMomentBound K M := by
  have h₅ := mul_nonneg (physical_moment_constant_nonneg 5 K) hM
  have h₄ := mul_nonneg (physical_moment_constant_nonneg 4 K) hM
  have h₀ := mul_nonneg (physical_moment_constant_nonneg 0 K) hM
  unfold backwardPhysicalUniformMomentBound
  exact ⟨by linarith only [h₅, h₄, h₀], by linarith only [hM, h₄, h₀],
    by linarith only [hM, h₅, h₀], by linarith only [hM, h₅, h₄]⟩

private theorem fderiv_physical_component {B : ST → Space} (hB : ContDiff ℝ ∞ B)
    (i : Fin 3) (q : ST) (u : ST) :
    fderiv ℝ (fun p ↦ B p i) q u = fderiv ℝ B q u i := by
  exact congrArg (fun D : ST →L[ℝ] ℝ ↦ D u)
    (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp q
      ((hB.differentiable (by simp) q).hasFDerivAt)).fderiv)

/-- Real smooth drift and real symmetric elliptic metric, equal to spatial
constants off a fixed compact set, produce the exact Bessel families and
the uniform coefficient bounds for the backward test integral. Only spatial
jets through orders seven, six and two are needed for the drift remainder,
metric remainder and time derivative of the metric remainder respectively. -/
theorem exists_backwardBesselPhysicalMoments
    {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i k, ContDiff ℝ ∞ (d i k))
    (cβ : Fin 3 → ℝ → ℝ) (cg : Fin 3 → Fin 3 → ℝ → ℝ)
    (hcβ : ∀ i, ContDiff ℝ ∞ (cβ i)) (hcg : ∀ i k, ContDiff ℝ ∞ (cg i k))
    {K : Set Space} (hK : IsCompact K)
    (hsβ : ∀ t x, x ∉ K → ∀ i, B (t, x) i = cβ i t)
    (hsg : ∀ t x, x ∉ K → ∀ i k, d i k (t, x) = cg i k t)
    {a M ell : ℝ} (hM : 0 ≤ M) (hell : 0 < ell)
    (hβc : ∀ t ∈ Ioi a, ∀ i, ‖cβ i t‖ ≤ M)
    (hgc : ∀ t ∈ Ioi a, ∀ i k, ‖cg i k t‖ ≤ M ∧ ‖deriv (cg i k) t‖ ≤ M)
    (hβjet : ∀ t ∈ Ioi a, ∀ i n, n ≤ 7 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ B (t, y) i - cβ i t) x‖ ≤ M)
    (hgjet : ∀ t ∈ Ioi a, ∀ i k n, n ≤ 6 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ d i k (t, y) - cg i k t) x‖ ≤ M)
    (hgdjet : ∀ t ∈ Ioi a, ∀ i k n, n ≤ 2 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ (d i k) (t, y) (1, 0) - deriv (cg i k) t) x‖ ≤ M)
    (hsymm : ∀ q i k, d i k q = d k i q)
    (helliptic : ∀ t ∈ Ioi a, ∀ x (z : Fin 3 → ℝ),
      ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ k, d i k (t, x) * (z i * z k)) :
    ∃ (β : Fin 3 → BackwardBesselCoefficientFamily) (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
      (R c : ℝ),
      R = backwardPhysicalUniformMomentBound K M ∧ 0 ≤ R ∧
      0 ≤ c ∧ 1 ≤ c ^ 2 * min 1 (ell * (2 * Real.pi) ^ 2) ∧
      (∀ t i x, backwardBesselPhysicalCoefficient ((β i).constant t) ((β i).profile t) x =
        (B (t, x) i : ℂ)) ∧
      (∀ t i x, backwardBesselPhysicalCoefficient ((β i).constantDeriv t) ((β i).profileDeriv t) x =
        ((fderiv ℝ B (t, x) (1, 0)) i : ℂ)) ∧
      (∀ t i k x, (d i k (t, x) : ℂ) =
        backwardBesselPhysicalCoefficient ((g i k).constant t) ((g i k).profile t) x) ∧
      (∀ t i k x, backwardBesselPhysicalCoefficient ((g k i).constant t) ((g k i).profile t) x =
        (d i k (t, x) : ℂ)) ∧
      (∀ t i k x, backwardBesselPhysicalCoefficient ((g i k).constantDeriv t) ((g i k).profileDeriv t) x =
        (fderiv ℝ (d i k) (t, x) (1, 0) : ℂ)) ∧
      (∀ t i x, (backwardBesselPhysicalCoefficient ((β i).constant t) ((β i).profile t) x).im = 0) ∧
      (∀ t i k, ((g i k).constant t).im = 0) ∧
      (∀ t ∈ Ioi a, ∀ i, ‖(β i).constant t‖ ≤ R ∧ backwardBesselMoment 5 ((β i).profile t) ≤ R) ∧
      (∀ t ∈ Ioi a, ∀ i k, ‖(g i k).constant t‖ ≤ R ∧ backwardBesselMoment 4 ((g i k).profile t) ≤ R) ∧
      (∀ t ∈ Ioi a, ∀ i k, ‖(g i k).constantDeriv t‖ ≤ R ∧ backwardBesselMoment 0 ((g i k).profileDeriv t) ≤ R) ∧
      ∀ t ∈ Ioi a, ∀ u : Lp ℂ 2 (volume : Measure Space),
        0 ≤ backwardBesselEnergyForm g t u u ∧
        ‖u‖ ^ 2 ≤ c ^ 2 * (‖backwardBesselLower 1 u‖ ^ 2 + backwardBesselEnergyForm g t u u) := by
  have hβsmooth (i : Fin 3) : ContDiff ℝ ∞ (fun p : ST ↦ B p i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hB
  choose β hβconstant _hβconstantDeriv hβmatch hβmatchDeriv hβprofile _hβprofileDeriv using
    fun i : Fin 3 ↦ exists_backwardBesselCoefficientFamily_actual_fourier
      (hβsmooth i) (hcβ i) hK (fun t x hx ↦ hsβ t x hx i)
  choose g hgconstant hgconstantDeriv hgmatch hgmatchDeriv hgprofile hgprofileDeriv using
    fun i k : Fin 3 ↦ exists_backwardBesselCoefficientFamily_actual_fourier
      (hd i k) (hcg i k) hK (fun t x hx ↦ hsg t x hx i k)
  let μ := min 1 (ell * (2 * Real.pi) ^ 2)
  have hμ : 0 < μ := lt_min zero_lt_one (by positivity)
  let c := (Real.sqrt μ)⁻¹
  have hceq : c ^ 2 * μ = 1 := by
    rw [show c = (Real.sqrt μ)⁻¹ from rfl, inv_pow, Real.sq_sqrt hμ.le, inv_mul_cancel₀ hμ.ne']
  let R := backwardPhysicalUniformMomentBound K M
  obtain ⟨hMR, h₅, h₄, h₀⟩ := physical_uniform_constant_bounds K hM
  refine ⟨β, g, R, c, rfl, hM.trans hMR, inv_nonneg.mpr (Real.sqrt_nonneg _), hceq.ge,
    fun t i x ↦ hβmatch i t x, ?_, fun t i k x ↦ (hgmatch i k t x).symm, ?_,
    fun t i k x ↦ hgmatchDeriv i k t x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t i x
    rw [hβmatchDeriv, fderiv_physical_component hB]
  · intro t i k x
    rw [hgmatch, hsymm (t, x) k i]
  · intro t i x
    rw [hβmatch, Complex.ofReal_im]
  · intro t i k
    rw [hgconstant, Complex.ofReal_im]
  · intro t ht i
    refine ⟨?_, ?_⟩
    · rw [hβconstant, Complex.norm_real]
      exact (hβc t ht i).trans hMR
    · have hf : ContDiff ℝ ∞ (fun y : Space ↦ B (t, y) i - cβ i t) :=
        ((hβsmooth i).comp (contDiff_const.prodMk contDiff_id)).sub contDiff_const
      have hh := backwardBesselMoment_le_of_real_compact_remainder 5 hK hM hf
        (fun x hx ↦ sub_eq_zero.mpr (hsβ t x hx i)) (hβprofile i t)
        (fun x ↦ by simpa only [norm_iteratedFDeriv_zero] using hβjet t ht i 0 (by decide) x)
        (hβjet t ht i 7 le_rfl)
      exact hh.trans h₅
  · intro t ht i k
    refine ⟨?_, ?_⟩
    · rw [hgconstant, Complex.norm_real]
      exact (hgc t ht i k).1.trans hMR
    · have hf : ContDiff ℝ ∞ (fun y : Space ↦ d i k (t, y) - cg i k t) :=
        ((hd i k).comp (contDiff_const.prodMk contDiff_id)).sub contDiff_const
      have hh := backwardBesselMoment_le_of_real_compact_remainder 4 hK hM hf
        (fun x hx ↦ sub_eq_zero.mpr (hsg t x hx i k)) (hgprofile i k t)
        (fun x ↦ by simpa only [norm_iteratedFDeriv_zero] using hgjet t ht i k 0 (by decide) x)
        (hgjet t ht i k 6 le_rfl)
      exact hh.trans h₄
  · intro t ht i k
    refine ⟨?_, ?_⟩
    · rw [hgconstantDeriv, Complex.norm_real]
      exact (hgc t ht i k).2.trans hMR
    · have hf : ContDiff ℝ ∞ (fun y : Space ↦ fderiv ℝ (d i k) (t, y) (1, 0) - deriv (cg i k) t) :=
        ((((hd i k).fderiv_right (by simp)).clm_apply contDiff_const).comp
          (contDiff_const.prodMk contDiff_id)).sub contDiff_const
      have hh := backwardBesselMoment_le_of_real_compact_remainder 0 hK hM hf
        (fun x hx ↦ sub_eq_zero.mpr (physical_time_deriv_of_constant_off_support (hd i k)
          (hcg i k) (fun s y hy ↦ hsg s y hy i k) t x hx)) (hgprofileDeriv i k t)
        (fun x ↦ by simpa only [norm_iteratedFDeriv_zero] using hgdjet t ht i k 0 (by decide) x)
        (hgdjet t ht i k 2 le_rfl)
      exact hh.trans h₀
  · intro t ht u
    have hmatch (x : Space) (i k : Fin 3) : (d i k (t, x) : ℂ) =
        (↑((g i k).constant t).re : ℂ) + (𝓕⁻ ((g i k).profile t) : S) x := by
      have h := hgmatch i k t x
      rw [backwardBesselPhysicalCoefficient, hgconstant] at h
      rw [hgconstant, Complex.ofReal_re]
      exact h.symm
    rw [backwardBesselEnergyForm_apply]
    refine ⟨backwardBesselForm_nonneg hmatch (fun x z ↦
      (mul_nonneg hell.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans (helliptic t ht x z)) u, ?_⟩
    have hh := backwardBesselForm_coercive hmatch (helliptic t ht) u
    change μ * ‖u‖ ^ 2 ≤ _ at hh
    calc
      _ = c ^ 2 * (μ * ‖u‖ ^ 2) := by rw [← mul_assoc, hceq, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (sq_nonneg _)

end NLW
