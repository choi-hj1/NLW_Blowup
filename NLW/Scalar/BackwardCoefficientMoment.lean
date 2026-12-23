module

public import NLW.Scalar.BackwardCoefficientRealization
public import NLW.Scalar.BackwardBesselTransportBound
public import NLW.Scalar.ShiftWeight
public import NLW.Scalar.FourierField
import NLW.Scalar.RegularSourceMoments
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform Fourier moments of backward coefficients

Compact spatial support turns uniform spatial jet bounds into absolute Fourier
moment bounds. The estimates apply to the actual Schwartz profiles of the
backward Bessel coefficient family and their spatial derivatives.
-/

public section

open Filter MeasureTheory Set FourierTransform
open scoped ContDiff FourierTransform InnerProductSpace LineDeriv SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "S" => 𝓢(Space, ℂ)

/-- On a fixed compact support, an absolute Japanese-bracket moment of order
(j) is bounded by the uniform spatial jet bounds of orders zero and (j+2). -/
theorem integrable_japaneseBracket_pow_norm_fourier_of_tsupport_subset
    {f : Space → ℂ} {K : Set Space} {B : ℝ} (j : ℕ)
    (hf : ContDiff ℝ ∞ f) (hK : IsCompact K) (hs : tsupport f ⊆ K)
    (hB : 0 ≤ B) (hzero : ∀ x, ‖f x‖ ≤ B)
    (hjet : ∀ x, ‖iteratedFDeriv ℝ (j + 2) f x‖ ≤ B) :
    Integrable (fun ξ ↦ japaneseBracket ξ ^ j * ‖𝓕 f ξ‖) ∧
    (∫ ξ, japaneseBracket ξ ^ j * ‖𝓕 f ξ‖) ≤
      (fourierL1Constant * (2 ^ (j + 2) * (1 + 3 ^ (j + 2))) *
        Real.sqrt (volume.real K)) * B := by
  obtain ⟨hm, hb⟩ :=
    memLp_two_japaneseBracket_pow_fourier_of_tsupport_subset (j + 2) hf hK hs hB hB hzero hjet
  let g (ξ : Space) := japaneseBracket ξ ^ j • 𝓕 f ξ
  have heq : (fun ξ ↦ japaneseBracket ξ ^ 2 • g ξ) =
      (fun ξ ↦ japaneseBracket ξ ^ (j + 2) • 𝓕 f ξ) := by
    funext ξ
    simp only [g, smul_smul, pow_add, mul_comm]
  have hg : MemLp (fun ξ ↦ japaneseBracket ξ ^ 2 • g ξ) 2 volume := heq ▸ hm
  obtain ⟨hi, hle⟩ := integrable_fourier_of_memLp_japaneseBracket_sq_weighted hg
  have hnorm (ξ : Space) : ‖g ξ‖ = japaneseBracket ξ ^ j * ‖𝓕 f ξ‖ :=
    norm_smul _ _ |>.trans (by rw [Real.norm_of_nonneg (pow_nonneg (japaneseBracket_pos ξ).le _)])
  simp only [Lp.norm_toLp, toReal_eLpNorm, heq, hnorm] at hle
  refine ⟨hi.norm.congr (.of_forall hnorm), hle.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hb fourierL1Constant_nonneg).trans_eq (by ring)

private theorem constant_eq_of_physical_eq_off_compact {c d : ℂ} {a : S} {K : Set Space}
    (hK : IsCompact K) (hd : ∀ x ∉ K, backwardBesselPhysicalCoefficient c a x = d) : c = d := by
  have hc : Tendsto (backwardBesselPhysicalCoefficient c a) (cocompact Space) (𝓝 c) := by
    change Tendsto (fun x : Space ↦ c + (𝓕⁻ a : S) x) (cocompact Space) (𝓝 c)
    simpa only [add_zero] using
      (tendsto_const_nhds (x := c)).add (SchwartzMap.tendsto_cocompact (𝓕⁻ a : S))
  have he : backwardBesselPhysicalCoefficient c a =ᶠ[cocompact Space] fun _ ↦ d :=
    Filter.Eventually.mono hK.compl_mem_cocompact hd
  exact tendsto_nhds_unique hc ((tendsto_congr' he).mpr tendsto_const_nhds)

private theorem norm_fourier_iteratedLineDeriv (f : S) {k : ℕ} (v : Fin k → Space) (ξ : Space) :
    ‖(𝓕 (∂^{v} f)) ξ‖ =
      (∏ i, (2 * Real.pi) * |⟪ξ, v i⟫_ℝ|) * ‖(𝓕 f) ξ‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hg : (fun x : Space ↦ ⟪x, v 0⟫_ℝ).HasTemperateGrowth :=
      ((innerSL ℝ).flip (v 0)).hasTemperateGrowth
    rw [LineDeriv.iteratedLineDerivOp_succ_left, SchwartzMap.fourier_lineDerivOp_eq,
      smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg, norm_smul, norm_smul,
      ih (Fin.tail v), Fin.prod_univ_succ]
    have hconst : ‖(2 * Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
      rw [norm_mul, Complex.norm_I, mul_one]
      norm_cast
      exact Real.norm_of_nonneg (by positivity)
    rw [hconst, Real.norm_eq_abs, show Fin.tail v = (fun i ↦ v i.succ) from rfl]
    ring

private theorem weighted_norm_fourier_iteratedLineDeriv_le (f : S) {k : ℕ}
    (v : Fin k → Space) (j : ℕ) (ξ : Space) :
    japaneseBracket ξ ^ j * ‖(𝓕 (∂^{v} f)) ξ‖ ≤
      ((2 * Real.pi) ^ k * ∏ i, ‖v i‖) *
        (japaneseBracket ξ ^ (j + k) * ‖(𝓕 f) ξ‖) := by
  have hp : (∏ i, (2 * Real.pi) * |⟪ξ, v i⟫_ℝ|) ≤
      ∏ i, ((2 * Real.pi) * japaneseBracket ξ) * ‖v i‖ := by
    apply Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
    intro i _
    rw [mul_assoc ((2 * Real.pi) : ℝ) (japaneseBracket ξ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (abs_real_inner_le_norm ξ (v i)).trans
      (mul_le_mul_of_nonneg_right (norm_le_japaneseBracket ξ) (norm_nonneg _))
  rw [norm_fourier_iteratedLineDeriv]
  calc
    _ ≤ japaneseBracket ξ ^ j *
        ((∏ i, ((2 * Real.pi) * japaneseBracket ξ) * ‖v i‖) * ‖(𝓕 f) ξ‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
        (pow_nonneg (japaneseBracket_pos ξ).le _)
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, pow_add]
      ring

private theorem integrable_weighted_fourier_iteratedLineDeriv (f : S) {k : ℕ}
    (v : Fin k → Space) (j : ℕ) {M : ℝ}
    (h : Integrable (fun ξ ↦ japaneseBracket ξ ^ (j + k) * ‖(𝓕 f) ξ‖))
    (hb : (∫ ξ, japaneseBracket ξ ^ (j + k) * ‖(𝓕 f) ξ‖) ≤ M) :
    Integrable (fun ξ ↦ japaneseBracket ξ ^ j * ‖(𝓕 (∂^{v} f)) ξ‖) ∧
    (∫ ξ, japaneseBracket ξ ^ j * ‖(𝓕 (∂^{v} f)) ξ‖) ≤
      ((2 * Real.pi) ^ k * ∏ i, ‖v i‖) * M := by
  let r := (2 * Real.pi) ^ k * ∏ i, ‖v i‖
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hpos (ξ : Space) : 0 ≤ japaneseBracket ξ ^ j * ‖(𝓕 (∂^{v} f)) ξ‖ :=
    mul_nonneg (pow_nonneg (japaneseBracket_pos ξ).le _) (norm_nonneg _)
  have hcont : Continuous (fun ξ ↦ japaneseBracket ξ ^ j * ‖(𝓕 (∂^{v} f)) ξ‖) :=
    (lipschitzWith_japaneseBracket.continuous.pow j).mul (𝓕 (∂^{v} f)).continuous.norm
  have hi := (h.const_mul r).mono' hcont.aestronglyMeasurable
    (.of_forall fun ξ ↦ (Real.norm_of_nonneg (hpos ξ)).trans_le
      (weighted_norm_fourier_iteratedLineDeriv_le f v j ξ))
  refine ⟨hi, (integral_mono hi (h.const_mul r)
    (weighted_norm_fourier_iteratedLineDeriv_le f v j)).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb hr

/-- The iterated Schwartz derivative profile is the Fourier transform of the
spatial Fréchet derivative of the physical remainder in the given directions. -/
theorem fourier_iteratedLineDeriv_backwardBesselProfile_eq
    {a : S} {f : Space → ℂ} (hf : ((𝓕⁻ a : S) : Space → ℂ) = f)
    {k : ℕ} (v : Fin k → Space) :
    ((𝓕 (∂^{v} (𝓕⁻ a : S)) : S) : Space → ℂ) =
      𝓕 (fun x ↦ iteratedFDeriv ℝ k f x v) := by
  rw [SchwartzMap.fourier_coe]
  congr 1
  funext x
  rw [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv, hf]

/-- With no derivative directions the iterated derivative profile is the
original coefficient profile. -/
theorem fourier_iteratedLineDeriv_backwardBesselProfile_zero (v : Fin 0 → Space) (a : S) :
    (𝓕 (∂^{v} (𝓕⁻ a : S)) : S) = a := by
  rw [LineDeriv.iteratedLineDerivOp_fin_zero, fourier_fourierInv_eq]

/-- A coordinate derivative profile is the one-direction specialization of the
iterated Schwartz derivative profile. -/
theorem fourier_iteratedLineDeriv_backwardBesselProfile_one (i : Fin 3) (a : S) :
    (𝓕 (∂^{fun _ : Fin 1 ↦ EuclideanSpace.basisFun (Fin 3) ℝ i} (𝓕⁻ a : S)) : S) =
      backwardBesselDerivativeProfile i a := by
  rw [LineDeriv.iteratedLineDerivOp_one, backwardBesselDerivativeProfile]

/-- The profile for two coordinate derivatives is obtained by applying the
backward Bessel derivative profile map twice. -/
theorem fourier_iteratedLineDeriv_backwardBesselProfile_two (i l : Fin 3) (a : S) :
    (𝓕 (∂^{![EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ l]}
      (𝓕⁻ a : S)) : S) =
      backwardBesselDerivativeProfile i (backwardBesselDerivativeProfile l a) := by
  rw [LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_one,
    backwardBesselDerivativeProfile, backwardBesselDerivativeProfile, fourierInv_fourier_eq]
  rfl

/-- A smooth coefficient equal to a smooth spatial constant off a common
compact set has an actual Fourier profile with its realized time derivative.
A uniform order-twenty spatial jet bound on the remainder gives uniform
absolute moments through degree fourteen for the profile and for its first
and second spatial derivatives, tested in arbitrary directions. The bound
depends only on the compact set and the spatial jet bound. -/
theorem exists_backwardBesselCoefficientFamily_with_fourier_moments_of_compact_remainder
    {K : Set Space} (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {C : ST → ℝ} {c : ℝ → ℝ} {B : ℝ},
      ContDiff ℝ ∞ C → ContDiff ℝ ∞ c → 0 ≤ B →
      (∀ t x, x ∉ K → C (t, x) = c t) →
      (∀ t n, n ≤ 20 → ∀ x,
        ‖iteratedFDeriv ℝ n (fun y ↦ C (t, y) - c t) x‖ ≤ B) →
      ∃ a : BackwardBesselCoefficientFamily,
        (∀ t, a.constant t = (c t : ℂ)) ∧
        (∀ t x, (𝓕⁻ (a.profile t) : S) x = (↑(C (t, x) - c t) : ℂ)) ∧
        (∀ t ξ, a.profile t ξ = 𝓕 (fun x ↦ (↑(C (t, x) - c t) : ℂ)) ξ) ∧
        (∀ t x, backwardBesselPhysicalCoefficient (a.constant t) (a.profile t) x =
          (C (t, x) : ℂ)) ∧
        (∀ t x, backwardBesselPhysicalCoefficient (a.constantDeriv t) (a.profileDeriv t) x =
          (fderiv ℝ C (t, x) (1, 0) : ℂ)) ∧
        (∀ t, a.constantDeriv t = ((deriv c t : ℝ) : ℂ)) ∧
        (∀ t ξ, a.profileDeriv t ξ =
          𝓕 (fun x ↦ (↑(fderiv ℝ C (t, x) (1, 0) - deriv c t) : ℂ)) ξ) ∧
        (∀ t (j k : ℕ), j ≤ 14 → k ≤ 2 → ∀ v : Fin k → Space,
          let g := fun ξ ↦ japaneseBracket ξ ^ j *
            ‖(𝓕 (∂^{v} (𝓕⁻ (a.profile t) : S))) ξ‖
          Integrable g ∧ (∫ ξ, g ξ) ≤ M * B * ∏ i, ‖v i‖) := by
  let D := fourierL1Constant * (2 ^ (18 : ℕ) * (1 + 3 ^ (18 : ℕ))) *
    Real.sqrt (volume.real K)
  have hD : 0 ≤ D := by dsimp [D]; have := fourierL1Constant_nonneg; positivity
  refine ⟨(2 * Real.pi) ^ 2 * D, by positivity, ?_⟩
  intro C c B hC hc hB hsupp hjet
  obtain ⟨a, ha, had⟩ := exists_backwardBesselCoefficientFamily_of_compact_remainder hC hc hK hsupp
  have hconst (t : ℝ) : a.constant t = (c t : ℂ) :=
    constant_eq_of_physical_eq_off_compact hK (fun x hx ↦ by rw [ha, hsupp t x hx])
  let F (t : ℝ) (x : Space) : ℂ := ↑(C (t, x) - c t)
  have hF (t : ℝ) : ContDiff ℝ ∞ (fun x ↦ C (t, x) - c t) :=
    (hC.comp (contDiff_const.prodMk contDiff_id)).sub contDiff_const
  have hphys (t : ℝ) : ((𝓕⁻ (a.profile t) : S) : Space → ℂ) = F t := by
    funext x
    have ht := ha t x
    rw [backwardBesselPhysicalCoefficient, hconst] at ht
    change (𝓕⁻ (a.profile t) : S) x = (↑(C (t, x) - c t) : ℂ)
    rw [Complex.ofReal_sub, eq_sub_iff_add_eq, add_comm]
    exact ht
  have hprof (t : ℝ) : ((a.profile t : S) : Space → ℂ) = 𝓕 (F t) := by
    rw [← hphys t, ← SchwartzMap.fourier_coe, fourier_fourierInv_eq]
  have hcd (t : ℝ) : a.constantDeriv t = ((deriv c t : ℝ) : ℂ) := by
    have hd : HasDerivAt (fun s ↦ (c s : ℂ)) ((deriv c t : ℝ) : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        ((hc.differentiable (by simp) t).hasDerivAt)
    rw [← funext hconst] at hd
    exact (a.hasDerivAt_constant t).unique hd
  have hdprof (t : ℝ) : ((a.profileDeriv t : S) : Space → ℂ) =
      𝓕 (fun x ↦ (↑(fderiv ℝ C (t, x) (1, 0) - deriv c t) : ℂ)) := by
    have hdphys : ((𝓕⁻ (a.profileDeriv t) : S) : Space → ℂ) =
        (fun x ↦ (↑(fderiv ℝ C (t, x) (1, 0) - deriv c t) : ℂ)) := by
      funext x
      have ht := had t x
      rw [backwardBesselPhysicalCoefficient, hcd] at ht
      rw [Complex.ofReal_sub, eq_sub_iff_add_eq, add_comm]
      exact ht
    rw [← hdphys, ← SchwartzMap.fourier_coe, fourier_fourierInv_eq]
  refine ⟨a, hconst, fun t ↦ congrFun (hphys t), fun t ↦ congrFun (hprof t), ha, had,
    hcd, fun t ↦ congrFun (hdprof t), ?_⟩
  intro t j k hj hk v
  have ht (n : ℕ) (hn : n ≤ 20) (x : Space) :
      ‖iteratedFDeriv ℝ n (F t) x‖ ≤ B := by
    change ‖iteratedFDeriv ℝ n (Complex.ofRealLI ∘ fun y ↦ C (t, y) - c t) x‖ ≤ _
    rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hF t).contDiffAt (by simp)]
    exact hjet t n hn x
  have hs : tsupport (F t) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hxK
    exact hx (by simp only [F, hsupp t x hxK, sub_self, Complex.ofReal_zero])
  obtain ⟨hi, hb⟩ := integrable_japaneseBracket_pow_norm_fourier_of_tsupport_subset (j + k) (f := F t)
    (Complex.ofRealCLM.contDiff.comp (hF t)) hK hs hB
    (fun x ↦ by simpa only [norm_iteratedFDeriv_zero] using ht 0 (by decide) x)
    (ht (j + k + 2) (by omega))
  have hcoeff : (2 : ℝ) ^ (j + k + 2) * (1 + 3 ^ (j + k + 2)) ≤
      2 ^ (18 : ℕ) * (1 + 3 ^ (18 : ℕ)) := by
    have hp : j + k + 2 ≤ 18 := by omega
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hp)
      (add_le_add_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hp) 1)
      (by positivity) (by positivity)
  have hbD : (∫ ξ, japaneseBracket ξ ^ (j + k) * ‖𝓕 (F t) ξ‖) ≤ D * B :=
    hb.trans (by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcoeff fourierL1Constant_nonneg) (Real.sqrt_nonneg _)) hB)
  have hinv : (𝓕 (𝓕⁻ (a.profile t) : S) : S) = a.profile t := fourier_fourierInv_eq _
  rw [← hprof t, ← hinv] at hi hbD
  obtain ⟨hI, hbound⟩ := integrable_weighted_fourier_iteratedLineDeriv
    (𝓕⁻ (a.profile t) : S) v j hi hbD
  refine ⟨hI, hbound.trans ?_⟩
  have hπ : (2 * Real.pi) ^ k ≤ (2 * Real.pi) ^ 2 :=
    pow_le_pow_right₀ (by linarith only [Real.two_le_pi]) hk
  calc
    _ = (2 * Real.pi) ^ k * (D * B * ∏ i, ‖v i‖) := by ring
    _ ≤ (2 * Real.pi) ^ 2 * (D * B * ∏ i, ‖v i‖) :=
      mul_le_mul_of_nonneg_right hπ (by positivity)
    _ = _ := by ring

end NLW
