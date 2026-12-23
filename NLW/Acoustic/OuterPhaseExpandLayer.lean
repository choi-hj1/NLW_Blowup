module

public import NLW.Acoustic.OuterPhaseExpandTerm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Layer potentials in the phase expansion

Proof of Theorem 2 (Section 6.4). The perturbation of the potential in the transition is `ε⁴ h` for
a function `h` of the layer variable `(κ - 1) / ε²` and of variables which change by `O(ε⁻¹)` along
the slow time, `κ` and the sphere. If `h` has bounded first two derivatives, the perturbation
changes the second derivative in `κ` by the second derivative of `h` in the layer variable, and all
other first and second derivatives by `O(ε)`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Profile" => ℝ × ℝ × Space

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The function `ε⁴ h(ε⁻² κ + b, M q + e)` of the profile variables. -/
@[expose] def outerPhaseExpandLayer (ε : ℝ) (h : ℝ × W → ℝ) (M : Profile →L[ℝ] W) (b : ℝ) (e : W)
    (q : Profile) : ℝ :=
  ε ^ 4 * h ((ε ^ 2)⁻¹ * q.2.1 + b, M q + e)

/-- The description of a layer potential without waves. The first two derivatives of `h` at the image of the
point are at most `A`, and `‖M (t, r, J⁻¹ v)‖ ≤ c ε⁻¹ (|t| + |r| + ‖v‖)` with `c ≥ 1`. The change of the second
radial coefficient is the second derivative of `h` in the layer variable, and the error is
`6 A c² ε`. -/
theorem outerPhaseLeading_layer {ι : Type*} {J ε κ A b c : ℝ} {n : UnitSphere} {h : ℝ × W → ℝ}
    {M : Profile →L[ℝ] W} {e : W} (w : ι → OuterPhaseWave) (hJ : 1 ≤ J) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hc : 1 ≤ c)
    (hh : OuterPhaseExpandTwo A h ((ε ^ 2)⁻¹ * κ + b, M (0, κ, (n : Space)) + e))
    (hM : ∀ (t r : ℝ) (v : Space), ‖M (t, r, J⁻¹ • v)‖ ≤ c * ε⁻¹ * (|t| + |r| + ‖v‖)) :
    OuterPhaseLeading J ε (6 * A * c ^ 2 * ε) 0
      (fderiv ℝ (fderiv ℝ h) ((ε ^ 2)⁻¹ * κ + b, M (0, κ, (n : Space)) + e) (1, 0) (1, 0)) ∅ w
        (outerPhaseExpandLayer ε h M b e) κ n := by
  have hA := hh.nonneg
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  have hcc : c ≤ c ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_left hc₀ hc
  have hcc₁ : 1 ≤ c ^ 2 := hc.trans hcc
  set p : Profile := (0, κ, (n : Space)) with hp
  set z : ℝ × W := ((ε ^ 2)⁻¹ * κ + b, M p + e) with hz
  let R : Profile →L[ℝ] ℝ := (ε ^ 2)⁻¹ • (ContinuousLinearMap.fst ℝ ℝ Space).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))
  let L : Profile →L[ℝ] ℝ × W := R.prod M
  have hLz : L p + (b, e) = z := rfl
  obtain ⟨hreg, hd₁, hd₂⟩ := outerPhaseExpand_fderiv_affine (F := h) L (b, e) (x := p)
    (by rw [hLz]; exact hh.regular)
  rw [hLz] at hd₁ hd₂
  have hfun : outerPhaseExpandLayer ε h M b e = fun q ↦ ε ^ 4 * h (L q + (b, e)) := rfl
  -- The derivatives of the layer potential.
  have hE : OuterPhaseExpandTwo (|ε ^ 4| * (A * (1 + ‖L‖) ^ 2)) (outerPhaseExpandLayer ε h M b e) p := by
    rw [hfun]
    exact ((OuterPhaseExpandTwo.comp (F := fun q ↦ L q + (b, e)) (by rw [hLz]; exact hh)
      (OuterPhaseExpandTwo.affine (norm_nonneg L) L.le_opNorm (b, e) p))).const_mul (ε ^ 4)
  have he : fderiv ℝ (outerPhaseExpandLayer ε h M b e) =ᶠ[𝓝 p]
      fun q ↦ ε ^ 4 • fderiv ℝ (fun q ↦ h (L q + (b, e))) q := by
    rw [hfun]
    exact (hreg.eventually (by simp)).mono fun q hq ↦
      fderiv_const_mul (hq.differentiableAt (by simp)) _
  have hf₁ (v : Profile) : fderiv ℝ (outerPhaseExpandLayer ε h M b e) p v =
      ε ^ 4 * fderiv ℝ h z (L v) := by
    rw [he.eq_of_nhds, smul_apply, hd₁, smul_eq_mul]
  have hf₂ (v v' : Profile) : outerPhaseSecond (outerPhaseExpandLayer ε h M b e) p v v' =
      ε ^ 4 * fderiv ℝ (fderiv ℝ h) z (L v) (L v') := by
    have hd : HasFDerivAt (fun q ↦ ε ^ 4 • fderiv ℝ (fun q ↦ h (L q + (b, e))) q)
        (ε ^ 4 • fderiv ℝ (fderiv ℝ fun q ↦ h (L q + (b, e))) p) p :=
      (OuterPhaseExpandTwo.diff_fderiv hreg).hasFDerivAt.const_smul (ε ^ 4)
    rw [outerPhaseSecond, he.fderiv_eq, hd.fderiv, smul_apply, smul_apply, hd₂, smul_eq_mul]
  -- The layer variable and the other variables along a direction.
  have hL (t r : ℝ) (v : Space) : L (t, r, J⁻¹ • v) =
      ((ε ^ 2)⁻¹ * r) • ((1, 0) : ℝ × W) + (0, M (t, r, J⁻¹ • v)) := by
    refine Prod.ext ?_ ?_
    · change (ε ^ 2)⁻¹ * r = (ε ^ 2)⁻¹ * r * 1 + 0
      ring
    · change M (t, r, J⁻¹ • v) = ((ε ^ 2)⁻¹ * r) • (0 : W) + M (t, r, J⁻¹ • v)
      rw [smul_zero, zero_add]
  have hnorm (y : W) : ‖((0, y) : ℝ × W)‖ = ‖y‖ := by
    rw [Prod.norm_def, norm_zero]
    exact max_eq_right (norm_nonneg y)
  have hone : ‖((1, 0) : ℝ × W)‖ = 1 := by
    rw [Prod.norm_def, norm_zero, norm_one]
    exact max_eq_left zero_le_one
  have hε2 : 0 < ε ^ 2 := pow_pos hε 2
  have hAcε : 0 ≤ A * c ^ 2 * ε := by positivity
  have h1 (y : W) : |fderiv ℝ h z (0, y)| ≤ A * ‖y‖ := by
    have := hh.first (0, y)
    rwa [hnorm] at this
  have h11 : |fderiv ℝ h z (1, 0)| ≤ A := by
    have := hh.first (1, 0)
    rwa [hone, mul_one] at this
  have h2 (y : W) : |fderiv ℝ (fderiv ℝ h) z (1, 0) (0, y)| ≤ A * ‖y‖ := by
    have := hh.second (1, 0) (0, y)
    rwa [hone, mul_one, hnorm] at this
  have h2' (y : W) : |fderiv ℝ (fderiv ℝ h) z (0, y) (1, 0)| ≤ A * ‖y‖ := by
    have := hh.second (0, y) (1, 0)
    rwa [hone, mul_one, hnorm] at this
  have h22 (y y' : W) : |fderiv ℝ (fderiv ℝ h) z (0, y) (0, y')| ≤ A * ‖y‖ * ‖y'‖ := by
    have := hh.second (0, y) (0, y')
    rwa [hnorm, hnorm] at this
  refine ⟨hE.regular, ?_, fun t v _ ↦ ?_, fun t r t' r' v _ ↦ ?_, fun Y y hY hy ↦ ?_⟩
  · -- One derivative in `κ` gains `ε²`.
    have hv : ((0, 1, 0) : Profile) = (0, 1, J⁻¹ • (0 : Space)) := by rw [smul_zero]
    have hm := hM 0 1 0
    rw [abs_zero, abs_one, norm_zero, zero_add, add_zero, mul_one] at hm
    rw [sub_zero, hf₁, hv, hL, map_add, map_smul, smul_eq_mul, mul_one]
    calc _ ≤ ε ^ 4 * ((ε ^ 2)⁻¹ * A + A * (c * ε⁻¹)) := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hε.le 4)]
          refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (by positivity)
          · rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hε2.le)]
            exact mul_le_mul_of_nonneg_left h11 (inv_nonneg.mpr hε2.le)
          · exact (h1 _).trans (mul_le_mul_of_nonneg_left hm hA)
      _ = A * ε * (ε + c * ε ^ 2) := by
          field_simp
      _ ≤ A * ε * (c ^ 2 + c ^ 2) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (hε₁.trans hcc₁) ?_) (by positivity)
          exact (mul_le_of_le_one_right hc₀ (pow_le_one₀ hε.le hε₁)).trans hcc
      _ ≤ _ := by linarith only [hAcε]
  · -- The derivatives in `a` and on the sphere gain `ε³`.
    have hm := hM t 0 v
    rw [abs_zero, add_zero] at hm
    have hN : 0 ≤ |t| + ‖v‖ := by positivity
    rw [Finset.sum_empty, mul_zero, sub_zero, hf₁, hL, mul_zero, zero_smul, zero_add]
    calc _ ≤ ε ^ 4 * (A * (c * ε⁻¹ * (|t| + ‖v‖))) := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hε.le 4)]
          exact mul_le_mul_of_nonneg_left ((h1 _).trans (mul_le_mul_of_nonneg_left hm hA)) (by positivity)
      _ = ε * (A * c * ε * ε) * (|t| + ‖v‖) := by
          field_simp
      _ ≤ ε * (6 * A * c ^ 2 * ε) * (|t| + ‖v‖) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hε.le) hN
          calc A * c * ε * ε ≤ A * c ^ 2 * ε * 1 := by gcongr
            _ ≤ _ := by linarith only [hAcε]
  · -- The second derivatives with one direction off the sphere.
    set y := M (t, r, J⁻¹ • v) with hy
    set y' := M (t', r', 0) with hy'
    have hm := hM t r v
    have hm' : ‖y'‖ ≤ c * ε⁻¹ * (|t'| + |r'|) := by
      have h₁ := hM t' r' 0
      rwa [smul_zero, norm_zero, add_zero] at h₁
    set N := |t| + |r| + ‖v‖ with hN
    set N' := |t'| + |r'| with hN'
    have hN₀ : 0 ≤ N := by positivity
    have hN₀' : 0 ≤ N' := by positivity
    have hr : |r| ≤ N := by
      rw [hN]
      linarith only [abs_nonneg t, norm_nonneg v]
    have hr' : |r'| ≤ N' := by
      rw [hN']
      linarith only [abs_nonneg t']
    have hv' : ((t', r', 0) : Profile) = (t', r', J⁻¹ • (0 : Space)) := by rw [smul_zero]
    rw [Finset.sum_empty, add_zero, hf₂, hL, hv', hL, smul_zero]
    set D := fderiv ℝ (fderiv ℝ h) z with hD
    have hexp : ε ^ 4 * D (((ε ^ 2)⁻¹ * r) • ((1, 0) : ℝ × W) + (0, y))
        (((ε ^ 2)⁻¹ * r') • ((1, 0) : ℝ × W) + (0, y')) - D (1, 0) (1, 0) * r * r' =
          ε ^ 2 * r * D (1, 0) (0, y') + ε ^ 2 * r' * D (0, y) (1, 0) + ε ^ 4 * D (0, y) (0, y') := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [hexp]
    have k₁ : |ε ^ 2 * r * D (1, 0) (0, y')| ≤ A * c * ε * (N * N') := by
      rw [abs_mul, abs_mul, abs_of_nonneg hε2.le]
      calc _ ≤ ε ^ 2 * N * (A * (c * ε⁻¹ * N')) := by
            gcongr
            exact (h2 y').trans (mul_le_mul_of_nonneg_left hm' hA)
        _ = _ := by field_simp
    have k₂ : |ε ^ 2 * r' * D (0, y) (1, 0)| ≤ A * c * ε * (N * N') := by
      rw [abs_mul, abs_mul, abs_of_nonneg hε2.le]
      calc _ ≤ ε ^ 2 * N' * (A * (c * ε⁻¹ * N)) := by
            gcongr
            exact (h2' y).trans (mul_le_mul_of_nonneg_left hm hA)
        _ = _ := by field_simp
    have k₃ : |ε ^ 4 * D (0, y) (0, y')| ≤ A * c ^ 2 * ε * (N * N') := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hε.le 4)]
      calc _ ≤ ε ^ 4 * (A * (c * ε⁻¹ * N) * (c * ε⁻¹ * N')) := by
            refine mul_le_mul_of_nonneg_left ((h22 y y').trans ?_) (by positivity)
            gcongr
        _ = A * c ^ 2 * (ε * ε) * (N * N') := by field_simp
        _ ≤ A * c ^ 2 * (ε * 1) * (N * N') := by gcongr
        _ = _ := by ring
    have k₄ : A * c * ε * (N * N') ≤ A * c ^ 2 * ε * (N * N') := by gcongr
    have k₅ : 0 ≤ A * c ^ 2 * ε * (N * N') := by positivity
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add k₁ k₂)) k₃).trans ?_)
    linarith only [k₄, k₅]
  · -- The covariant second derivatives on the sphere.
    have hm := hM 0 0 Y
    have hm' := hM 0 0 y
    have hm₀ := hM 0 0 (n : Space)
    simp only [abs_zero, zero_add, norm_eq_of_mem_sphere, mul_one] at hm hm' hm₀
    have hJ₀ : 0 < J := zero_lt_one.trans_le hJ
    rw [Finset.sum_empty, sub_zero, inner_outerPhase_hessian hE.regular hY hy]
    have hn : ((0, 0, (n : Space)) : Profile) = J • ((0, 0, J⁻¹ • (n : Space)) : Profile) := by
      simp [smul_smul, mul_inv_cancel₀ hJ₀.ne']
    have k₁ : |outerPhaseSecond (outerPhaseExpandLayer ε h M b e) p (0, 0, J⁻¹ • Y) (0, 0, J⁻¹ • y)| ≤
        A * c ^ 2 * ε * (‖Y‖ * ‖y‖) := by
      rw [hf₂, hL, hL, mul_zero, zero_smul, zero_add, zero_add, abs_mul,
        abs_of_nonneg (pow_nonneg hε.le 4)]
      calc _ ≤ ε ^ 4 * (A * (c * ε⁻¹ * ‖Y‖) * (c * ε⁻¹ * ‖y‖)) := by
            refine mul_le_mul_of_nonneg_left ((h22 _ _).trans ?_) (by positivity)
            gcongr
        _ = A * c ^ 2 * (ε * ε) * (‖Y‖ * ‖y‖) := by field_simp
        _ ≤ A * c ^ 2 * (ε * 1) * (‖Y‖ * ‖y‖) := by gcongr
        _ = _ := by ring
    have k₂ : |J⁻¹ ^ 2 * ⟪Y, y⟫_ℝ * fderiv ℝ (outerPhaseExpandLayer ε h M b e) p (0, 0, (n : Space))| ≤
        A * c ^ 2 * ε * (‖Y‖ * ‖y‖) := by
      have hJi : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJ
      have h₁ : |fderiv ℝ (outerPhaseExpandLayer ε h M b e) p (0, 0, J⁻¹ • (n : Space))| ≤
          A * c ^ 2 * ε := by
        rw [hf₁, hL, mul_zero, zero_smul, zero_add, abs_mul, abs_of_nonneg (pow_nonneg hε.le 4)]
        calc _ ≤ ε ^ 4 * (A * (c * ε⁻¹)) :=
              mul_le_mul_of_nonneg_left ((h1 _).trans (mul_le_mul_of_nonneg_left hm₀ hA)) (by positivity)
          _ = A * c * (ε * (ε * ε)) := by field_simp
          _ ≤ A * c ^ 2 * (ε * (1 * 1)) := by gcongr
          _ = _ := by ring
      have h₂ : J⁻¹ ^ 2 * ⟪Y, y⟫_ℝ * fderiv ℝ (outerPhaseExpandLayer ε h M b e) p (0, 0, (n : Space)) =
          J⁻¹ * ⟪Y, y⟫_ℝ * fderiv ℝ (outerPhaseExpandLayer ε h M b e) p (0, 0, J⁻¹ • (n : Space)) := by
        rw [hn, map_smul, smul_eq_mul]
        field_simp
      rw [h₂, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hJ₀.le)]
      calc _ ≤ 1 * (‖Y‖ * ‖y‖) * (A * c ^ 2 * ε) := by
            gcongr
            exact abs_real_inner_le_norm _ _
        _ = _ := by ring
    have k₃ : 0 ≤ A * c ^ 2 * ε * (‖Y‖ * ‖y‖) := by positivity
    refine (abs_sub _ _).trans ((add_le_add k₁ k₂).trans ?_)
    linarith only [k₃]

end NLW
