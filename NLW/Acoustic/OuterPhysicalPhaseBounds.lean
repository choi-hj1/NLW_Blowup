module

public import NLW.Acoustic.GraphFullConeMargin
public import NLW.Angular.InwardVelocityMargin
public import NLW.Angular.InwardExactCore
public import NLW.Angular.LayerGraphRealization

import all NLW.Angular.InwardSpherePatch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fixed-height first derivatives of the outer phase

The moving sections preserve the time and angular labels. Their height
differential contributes to the time and angular derivatives of the pullback.
The inward chart instead uses a linear physical-radius dilation.
-/

public section

namespace NLW

open Filter Set Metric
open scoped Topology ContDiff

/-- Directional bounds on the tangent plane give the intrinsic gradient bound
at physical radius `J`. The direction in the input estimate has physical length. -/
theorem norm_phaseGraphAngularGradient_le_of_tangent {J a κ A : ℝ}
    {G : ℝ × ℝ × Space → ℝ} {y : UnitSphere} (hA : 0 ≤ A)
    (hG : DifferentiableAt ℝ G (a, κ, (y : Space)))
    (h : ∀ v : Space, inner ℝ (y : Space) v = 0 →
      |fderiv ℝ G (a, κ, (y : Space)) (0, 0, J⁻¹ • v)| ≤ A * ‖v‖) :
    ‖phaseGraphAngularGradient J G a κ y‖ ≤ A := by
  let g := phaseGraphAngularGradient J G a κ y
  have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hg : inner ℝ (y : Space) g = 0 := by
    rw [real_inner_comm, inner_phaseGraphAngularGradient J hG,
      real_inner_self_eq_norm_sq, hy, one_pow, one_smul, sub_self]
    change J⁻¹ * (fderiv ℝ G (a, κ, (y : Space))) 0 = 0
    rw [map_zero, mul_zero]
  have hh := h g hg
  have hs : ((0, 0, J⁻¹ • g) : ℝ × ℝ × Space) = J⁻¹ • (0, 0, g) := by
    simp only [Prod.smul_mk, smul_zero]
  have he : J⁻¹ * fderiv ℝ G (a, κ, (y : Space)) (0, 0, g) = inner ℝ g g := by
    simpa only [hg, zero_smul, sub_zero] using (inner_phaseGraphAngularGradient J hG g).symm
  rw [hs, map_smul, smul_eq_mul, he, real_inner_self_eq_norm_sq,
    abs_of_nonneg (sq_nonneg _)] at hh
  change ‖g‖ ≤ A
  by_cases hz : ‖g‖ = 0
  · simpa only [hz] using hA
  · exact le_of_mul_le_mul_right (by simpa only [pow_two] using hh)
      (lt_of_le_of_ne (norm_nonneg g) (Ne.symm hz))

section MovingSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem fderiv_radial_tangent_split (D : (ℝ × E) →L[ℝ] ℝ)
    (u : ℝ) (v : E) : D (u, v) = u * D (1, 0) + D (0, v) := by
  have he : (u, v) = u • ((1, 0) : ℝ × E) + (0, v) := by simp
  rw [he, map_add, map_smul, smul_eq_mul]

/-- Differentiate a profile at fixed physical height through the local inverse
of `(r,z) ↦ (B(r,z),z)`. The second term accounts for motion of the section
under variations of the time and angular labels. -/
theorem fderiv_movingSection_pullback
    {B F : ℝ × E → ℝ} {p : ℝ × E} {ρ : ℝ × E → ℝ}
    (hB : DifferentiableAt ℝ B p) (hF : DifferentiableAt ℝ F p)
    (hρ : DifferentiableAt ℝ ρ (B p, p.2)) (hp : ρ (B p, p.2) = p.1)
    (hinv : (fun q ↦ B (ρ q, q.2)) =ᶠ[𝓝 (B p, p.2)] Prod.fst)
    (hd : fderiv ℝ B p (1, 0) ≠ 0) (u : ℝ) (v : E) :
    fderiv ℝ (fun q ↦ F (ρ q, q.2)) (B p, p.2) (u, v) =
      fderiv ℝ F p (0, v) +
        (u - fderiv ℝ B p (0, v)) / fderiv ℝ B p (1, 0) * fderiv ℝ F p (1, 0) := by
  let q : ℝ × E := (B p, p.2)
  let H (w : ℝ × E) : ℝ × E := (ρ w, w.2)
  have hHp : H q = p := Prod.ext hp rfl
  have hH := hρ.hasFDerivAt.prodMk (hasFDerivAt_snd (p := q))
  have hb : HasFDerivAt B (fderiv ℝ B p) (H q) := by
    rw [hHp]
    exact hB.hasFDerivAt
  have hf : HasFDerivAt F (fderiv ℝ F p) (H q) := by
    rw [hHp]
    exact hF.hasFDerivAt
  have hchainB := hb.comp q hH
  have hchainF := hf.comp q hH
  have hlinB : fderiv ℝ B p (fderiv ℝ ρ q (u, v), v) = u := by
    have he := (hchainB.congr_of_eventuallyEq hinv.symm).fderiv
    have ha := congrArg (fun D : (ℝ × E) →L[ℝ] ℝ ↦ D (u, v)) he
    rw [fderiv_fst] at ha
    exact ha.symm
  rw [fderiv_radial_tangent_split] at hlinB
  have hsolve : fderiv ℝ ρ q (u, v) =
      (u - fderiv ℝ B p (0, v)) / fderiv ℝ B p (1, 0) :=
    (eq_div_iff hd).2 (eq_sub_of_add_eq hlinB)
  change fderiv ℝ (F ∘ H) q (u, v) = _
  rw [hchainF.fderiv]
  change fderiv ℝ F p (fderiv ℝ ρ q (u, v), v) = _
  rw [fderiv_radial_tangent_split, hsolve, add_comm]

private theorem hasDerivAt_radial_slice {F : ℝ × E → ℝ} {p : ℝ × E}
    (hF : DifferentiableAt ℝ F p) :
    HasDerivAt (fun r ↦ F (r, p.2)) (fderiv ℝ F p (1, 0)) p.1 := by
  have h := (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact hF.hasFDerivAt.comp_hasDerivAt p.1 h

/-- The transition potential has velocity equal to the inward velocity
minus the scaled radial layer term. The local right inverse is for the
actual, possibly corrected, section height. -/
theorem layer_movingSection_velocity
    {B F : ℝ × E → ℝ} {p : ℝ × E} {ρ : ℝ × E → ℝ} {G : ℝ → ℝ} {ε dB : ℝ}
    (hε : ε ≠ 0) (hdB : dB ≠ 0)
    (hB : DifferentiableAt ℝ B p) (hd : fderiv ℝ B p (1, 0) = -(ε ^ 2) * dB)
    (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G (B p))
    (hρ : DifferentiableAt ℝ ρ (B p, p.2)) (hp : ρ (B p, p.2) = p.1)
    (hinv : (fun q ↦ B (ρ q, q.2)) =ᶠ[𝓝 (B p, p.2)] Prod.fst) :
    2 * deriv (fun κ ↦ G κ + ε ^ 4 * F (ρ (κ, p.2), p.2)) (B p) =
      2 * deriv G (B p) - ε ^ 2 * (2 * fderiv ℝ F p (1, 0) / dB) := by
  let b (r : ℝ) := B (r, p.2)
  let σ (κ : ℝ) := ρ (κ, p.2)
  let f (r : ℝ) := F (r, p.2)
  have hσ : DifferentiableAt ℝ σ (B p) := by
    exact hρ.comp (B p) (differentiableAt_id.prodMk (differentiableAt_const _))
  have hb : HasDerivAt b (-(ε ^ 2) * dB) (σ (B p)) := by
    change HasDerivAt b _ (ρ (B p, p.2))
    rw [hp, ← hd]
    exact hasDerivAt_radial_slice hB
  have hf : HasDerivAt f (fderiv ℝ F p (1, 0)) (σ (B p)) := by
    change HasDerivAt f _ (ρ (B p, p.2))
    rw [hp]
    exact hasDerivAt_radial_slice hF
  have hinv' : b ∘ σ =ᶠ[𝓝 (B p)] id :=
    hinv.comp_tendsto ((continuous_id.prodMk continuous_const).continuousAt (x := B p))
  simpa only [hf.deriv] using
    layer_graph_velocity_eq_of_local_inverse hε hdB hb hσ hinv' hG hf.differentiableAt

end MovingSection

/-- Reciprocal rounding pays for the polynomial graph bounds and the
inverse radial cut in the lower velocity margin. The scalar `U` can be
either the displacement magnitude or the fixed-height time derivative. -/
theorem eventually_outer_phase_smallness {ℓ c C : ℝ}
    (hℓ : 0 < ℓ) (hc : 0 < c) (hC : 0 < C) (n : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, 0 < α →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
      ∀ M A U : ℝ, 0 ≤ M → 0 ≤ A →
        M ≤ C * ε⁻¹ ^ n → A ≤ C * ε⁻¹ ^ n → |U| ≤ C * ε⁻¹ ^ n →
        let K := radialCut ε
        let L := ε ^ 2 * ℓ
        α * L < 1 ∧ α * L * K ≤ 1 / 2 ∧
          α * (K * M ^ 2 + 4 * A ^ 2) ≤ c / K ∧ α * |U| ≤ 1 / 2 := by
  let δ := min 1 (min (1 / (2 * ℓ)) (min (c / (5 * C ^ 2)) (1 / (2 * C))))
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have htail : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < δ :=
    nhdsWithin_le_nhds (Iio_mem_nhds hδ)
  filter_upwards [eventually_rounded_radial_scale_mul_inv_pow_le_rpow hℓ (2 * n + 2) 1,
    htail, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε hscale hεδ hε
  intro α hα hround M A U hM hA hMb hAb hUb K L
  have he : 0 < ε := hε
  have hδ' := le_min_iff.mp hεδ.le
  have he₁ := hδ'.1
  obtain ⟨heℓ, hec, heC⟩ := (le_min_iff.mp hδ'.2).imp_right le_min_iff.mp
  let x := ε⁻¹
  have hx : 1 ≤ x := (one_le_inv₀ he).2 he₁
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  have hK : 1 ≤ K := Real.one_le_rpow_of_pos_of_le_one_of_nonpos he he₁ (by norm_num)
  have hKx : K ≤ x := by
    change ε ^ (-(1 : ℝ) / 32) ≤ ε⁻¹
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge he he₁ (by norm_num)
  have hscaled : α * x ^ (2 * n + 2) ≤ ε := by
    simpa only [abs_of_pos hα, Real.rpow_one] using hscale α hα hround
  have hα₁ : α ≤ 1 := ((le_mul_of_one_le_right hα.le (one_le_pow₀ hx)).trans hscaled).trans he₁
  have hLK : α * L * K ≤ 1 / 2 := by
    calc
      α * L * K ≤ 1 * L * x := by gcongr
      _ = ε * ℓ := by
        dsimp only [L, x]
        field_simp
      _ ≤ 1 / 2 := by
        have hh := (le_div_iff₀ (show 0 < 2 * ℓ by positivity)).mp heℓ
        calc
          ε * ℓ = ε * (2 * ℓ) / 2 := by ring
          _ ≤ _ := (div_le_div_iff_of_pos_right (by norm_num)).2 hh
  have hbudget : (K * M ^ 2 + 4 * A ^ 2) * K ≤ 5 * C ^ 2 * x ^ (2 * n + 2) := by
    calc
      _ ≤ (x * (C * x ^ n) ^ 2 + 4 * (C * x ^ n) ^ 2) * x := by gcongr
      _ ≤ (x * (C * x ^ n) ^ 2 + 4 * (x * (C * x ^ n) ^ 2)) * x := by
        gcongr
        exact le_mul_of_one_le_left (sq_nonneg _) hx
      _ = _ := by rw [pow_add, Nat.mul_comm 2 n, pow_mul]; ring
  refine ⟨?_, hLK, (le_div_iff₀ (zero_lt_one.trans_le hK)).2 ?_, ?_⟩
  · exact ((le_mul_of_one_le_right (by positivity) hK).trans hLK).trans_lt (by norm_num)
  · calc
      _ = α * ((K * M ^ 2 + 4 * A ^ 2) * K) := mul_assoc _ _ _
      _ ≤ α * (5 * C ^ 2 * x ^ (2 * n + 2)) := mul_le_mul_of_nonneg_left hbudget hα.le
      _ = (α * x ^ (2 * n + 2)) * (5 * C ^ 2) := by ring
      _ ≤ ε * (5 * C ^ 2) := mul_le_mul_of_nonneg_right hscaled (by positivity)
      _ ≤ c := (le_div_iff₀ (by positivity)).mp hec
  · calc
      α * |U| ≤ α * (C * x ^ n) := mul_le_mul_of_nonneg_left hUb hα.le
      _ = C * (α * x ^ n) := by ring
      _ ≤ C * (α * x ^ (2 * n + 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hx (show n ≤ 2 * n + 2 by omega)) hα.le) hC.le
      _ ≤ C * ε := mul_le_mul_of_nonneg_left hscaled hC.le
      _ ≤ 1 / 2 := by
        have hh := (le_div_iff₀ (show 0 < 2 * C by positivity)).mp heC
        calc
          C * ε = ε * (2 * C) / 2 := by ring
          _ ≤ _ := (div_le_div_iff_of_pos_right (by norm_num)).2 hh

/-- The inward physical dilation cancels the angular conversion factor.
Only the rapid-time input carries an inverse power of epsilon. -/
theorem fderiv_inward_outer_phase {H : InwardSpherePoint → ℝ} {Ω : ℝ × ℝ}
    {ε J a κ : ℝ} {y : Space}
    (hH : DifferentiableAt ℝ H (κ, J • y, (a / ε) • Ω)) (dt dk : ℝ) (v : Space) :
    let G := inwardPhaseGraph Ω ε (fun p ↦ H (p.2.1, J • p.2.2, p.1))
    DifferentiableAt ℝ G (a, κ, y) ∧
    fderiv ℝ G (a, κ, y) (dt, dk, v) =
      fderiv ℝ H (κ, J • y, (a / ε) • Ω) (dk, J • v, (dt / ε) • Ω) := by
  intro G
  have he : G = (H ∘ inwardPhysicalPhaseMap Ω ε) ∘ inwardAngularDirection J⁻¹ :=
    inwardPhaseGraph_eq_physical_dilation Ω ε J H
  let D := (inwardPhysicalPhaseMap Ω ε).comp (inwardAngularDirection J⁻¹)
  have hD (z : ℝ × ℝ × Space) : D z = (z.2.1, J • z.2.2, (z.1 / ε) • Ω) := by
    change inwardPhysicalPhaseMap Ω ε (z.1, z.2.1, (J⁻¹)⁻¹ • z.2.2) = _
    rw [inwardPhysicalPhaseMap_apply, inv_inv]
  have hAt : HasFDerivAt H (fderiv ℝ H (κ, J • y, (a / ε) • Ω)) (D (a, κ, y)) := by
    rw [hD]
    exact hH.hasFDerivAt
  have hc := hAt.comp (a, κ, y) D.hasFDerivAt
  rw [he]
  change DifferentiableAt ℝ (H ∘ D) (a, κ, y) ∧ _
  refine ⟨hc.differentiableAt, ?_⟩
  change fderiv ℝ (H ∘ D) (a, κ, y) (dt, dk, v) = _
  rw [hc.fderiv, ContinuousLinearMap.comp_apply, hD]

/-- Local inward phase bounds use the physical jet at the dilated point.
The fixed-height angular bound involves no factor of the sphere radius. -/
theorem inward_outer_phase_bounds {H : InwardSpherePoint → ℝ} {Ω : ℝ × ℝ}
    {ε J a κ B T A m M : ℝ} {y : UnitSphere} (hJ : J ≠ 0) (hA : 0 ≤ A) :
    let p : InwardSpherePoint := (κ, J • (y : Space), (a / ε) • Ω)
    let G := inwardPhaseGraph Ω ε (fun p ↦ H (p.2.1, J • p.2.2, p.1))
    DifferentiableAt ℝ H p →
    |H p| ≤ B → |fderiv ℝ H p (0, 0, (1 / ε) • Ω)| ≤ T →
    (∀ v : Space, inner ℝ (y : Space) v = 0 →
      |fderiv ℝ H p (0, v, 0)| ≤ A * ‖v‖) →
    m ≤ 2 * fderiv ℝ H p (1, 0, 0) → 2 * fderiv ℝ H p (1, 0, 0) ≤ M →
    DifferentiableAt ℝ G (a, κ, (y : Space)) ∧ |G (a, κ, (y : Space))| ≤ B ∧
    |fderiv ℝ G (a, κ, (y : Space)) (1, 0, 0)| ≤ T ∧
    ‖phaseGraphAngularGradient J G a κ y‖ ≤ A ∧
    m ≤ phaseGraphRadial G (a, κ, (y : Space)) ∧
    phaseGraphRadial G (a, κ, (y : Space)) ≤ M := by
  intro p G hH hB hT htan hm hM
  obtain ⟨hG, htime⟩ := fderiv_inward_outer_phase hH 1 0 0
  have hr := (fderiv_inward_outer_phase hH 0 1 0).2
  simp only [smul_zero] at htime
  simp only [smul_zero, zero_div, zero_smul] at hr
  change fderiv ℝ G (a, κ, (y : Space)) (0, 1, 0) = fderiv ℝ H p (1, 0, 0) at hr
  refine ⟨hG, hB, htime ▸ hT, ?_, ?_, ?_⟩
  · apply norm_phaseGraphAngularGradient_le_of_tangent hA hG
    intro v hv
    rw [(fderiv_inward_outer_phase hH 0 0 (J⁻¹ • v)).2, smul_smul,
      mul_inv_cancel₀ hJ, one_smul, zero_div, zero_smul]
    exact htan v hv
  · simpa only [phaseGraphRadial, hr] using hm
  · simpa only [phaseGraphRadial, hr] using hM

private noncomputable def outerSectionCoordinates :
    (ℝ × ℝ × Space) →L[ℝ] (ℝ × ℝ × Space) :=
  (((ContinuousLinearMap.fst ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))).prod
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × Space)).prod
      ((ContinuousLinearMap.snd ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space)))))

/-- The graph differential in the order `(a, κ, y)` follows from the section
differential in the order `(r, a, y)`. In the outgoing interval `r` may be
taken to be the unscaled moving coordinate `s`. -/
theorem fderiv_outer_movingSection
    {B F : ℝ × ℝ × Space → ℝ} {r a : ℝ} {y : Space} {ρ : ℝ × ℝ × Space → ℝ}
    (hB : DifferentiableAt ℝ B (r, a, y)) (hF : DifferentiableAt ℝ F (r, a, y))
    (hρ : DifferentiableAt ℝ ρ (B (r, a, y), a, y))
    (hp : ρ (B (r, a, y), a, y) = r)
    (hinv : (fun q ↦ B (ρ q, q.2)) =ᶠ[𝓝 (B (r, a, y), a, y)] Prod.fst)
    (hd : fderiv ℝ B (r, a, y) (1, 0, 0) ≠ 0) (dt dk : ℝ) (v : Space) :
    let p := (r, a, y)
    let G := fun z : ℝ × ℝ × Space ↦ F (ρ (z.2.1, z.1, z.2.2), z.1, z.2.2)
    DifferentiableAt ℝ G (a, B p, y) ∧
    fderiv ℝ G (a, B p, y) (dt, dk, v) =
      fderiv ℝ F p (0, dt, v) +
        (dk - fderiv ℝ B p (0, dt, v)) / fderiv ℝ B p (1, 0, 0) *
          fderiv ℝ F p (1, 0, 0) := by
  intro p G
  let q := (B p, a, y)
  let w := (a, B p, y)
  let F' : ℝ × ℝ × Space → ℝ := fun z ↦ F (ρ z, z.2)
  have hF' : DifferentiableAt ℝ F' q := by
    have hd' := hρ.prodMk (differentiableAt_snd (p := q))
    refine DifferentiableAt.comp q ?_ hd'
    change DifferentiableAt ℝ F (ρ q, a, y)
    rw [show ρ q = r from hp]
    exact hF
  have hcomp := hF'.hasFDerivAt.comp w outerSectionCoordinates.hasFDerivAt
  change DifferentiableAt ℝ (F' ∘ outerSectionCoordinates) w ∧
    fderiv ℝ (F' ∘ outerSectionCoordinates) w (dt, dk, v) = _
  refine ⟨hcomp.differentiableAt, ?_⟩
  rw [hcomp.fderiv]
  exact fderiv_movingSection_pullback hB hF hρ hp hinv hd dk (dt, v)

/-- Fixed-height jet errors follow from the moving-section error and the
section's first jet. This estimate applies to a packet or slow comparison
on the same section, including the layer perturbation after multiplication
by its amplitude. -/
theorem abs_fderiv_outer_movingSection_error_le
    {B F : ℝ × ℝ × Space → ℝ} {r a : ℝ} {y : Space} {ρ : ℝ × ℝ × Space → ℝ}
    (hB : DifferentiableAt ℝ B (r, a, y)) (hF : DifferentiableAt ℝ F (r, a, y))
    (hρ : DifferentiableAt ℝ ρ (B (r, a, y), a, y))
    (hp : ρ (B (r, a, y), a, y) = r)
    (hinv : (fun q ↦ B (ρ q, q.2)) =ᶠ[𝓝 (B (r, a, y), a, y)] Prod.fst)
    (hd : fderiv ℝ B (r, a, y) (1, 0, 0) ≠ 0) (dt dk : ℝ) (v : Space)
    {eRad eTan eHeight : ℝ}
    (hr : |fderiv ℝ F (r, a, y) (1, 0, 0)| ≤ eRad)
    (ht : |fderiv ℝ F (r, a, y) (0, dt, v)| ≤ eTan)
    (hb : |dk - fderiv ℝ B (r, a, y) (0, dt, v)| ≤ eHeight) :
    let G := fun z : ℝ × ℝ × Space ↦ F (ρ (z.2.1, z.1, z.2.2), z.1, z.2.2)
    |fderiv ℝ G (a, B (r, a, y), y) (dt, dk, v)| ≤
      eTan + eHeight / |fderiv ℝ B (r, a, y) (1, 0, 0)| * eRad := by
  intro G
  rw [(fderiv_outer_movingSection hB hF hρ hp hinv hd dt dk v).2]
  refine (abs_add_le _ _).trans (add_le_add ht ?_)
  rw [abs_mul, abs_div]
  exact mul_le_mul (div_le_div_of_nonneg_right hb (abs_nonneg _)) hr
    (abs_nonneg _) (div_nonneg ((abs_nonneg _).trans hb) (abs_nonneg _))

/-- A germ of the comparison error in section coordinates gives the
value and three directional error budgets used in the slice comparison.
The height derivative enters both tangential budgets. -/
theorem outer_movingSection_comparison_errors
    {B F U : ℝ × ℝ × Space → ℝ} {r a : ℝ} {y : UnitSphere} {ρ : ℝ × ℝ × Space → ℝ}
    {J eB eR eT eA bT bA : ℝ}
    (hB : DifferentiableAt ℝ B (r, a, (y : Space)))
    (hF : DifferentiableAt ℝ F (r, a, (y : Space)))
    (hρ : DifferentiableAt ℝ ρ (B (r, a, (y : Space)), a, (y : Space)))
    (hp : ρ (B (r, a, (y : Space)), a, (y : Space)) = r)
    (hinv : (fun q ↦ B (ρ q, q.2)) =ᶠ[𝓝 (B (r, a, (y : Space)), a, (y : Space))] Prod.fst)
    (hd : fderiv ℝ B (r, a, (y : Space)) (1, 0, 0) ≠ 0)
    (hgerm : U =ᶠ[𝓝 (a, B (r, a, (y : Space)), (y : Space))]
      (fun z ↦ F (ρ (z.2.1, z.1, z.2.2), z.1, z.2.2)))
    (hval : |F (r, a, (y : Space))| ≤ eB)
    (hr : |fderiv ℝ F (r, a, (y : Space)) (1, 0, 0)| ≤ eR)
    (ht : |fderiv ℝ F (r, a, (y : Space)) (0, 1, 0)| ≤ eT)
    (hbt : |fderiv ℝ B (r, a, (y : Space)) (0, 1, 0)| ≤ bT)
    (hA : ∀ v : Space, inner ℝ (y : Space) v = 0 →
      |fderiv ℝ F (r, a, (y : Space)) (0, 0, J⁻¹ • v)| ≤ eA * ‖v‖)
    (hbA : ∀ v : Space, inner ℝ (y : Space) v = 0 →
      |fderiv ℝ B (r, a, (y : Space)) (0, 0, J⁻¹ • v)| ≤ bA * ‖v‖) :
    let p : ℝ × ℝ × Space := (a, B (r, a, (y : Space)), (y : Space))
    let d := |fderiv ℝ B (r, a, (y : Space)) (1, 0, 0)|
    DifferentiableAt ℝ U p ∧ |U p| ≤ eB ∧
    |fderiv ℝ U p (0, 1, 0)| ≤ eR / d ∧
    |fderiv ℝ U p (1, 0, 0)| ≤ eT + bT / d * eR ∧
    (∀ v : Space, inner ℝ (y : Space) v = 0 →
      |fderiv ℝ U p (0, 0, J⁻¹ • v)| ≤ (eA + bA / d * eR) * ‖v‖) := by
  intro p d
  have hU := hgerm.differentiableAt_iff.mpr
    (fderiv_outer_movingSection hB hF hρ hp hinv hd 0 0 0).1
  refine ⟨hU, ?_, ?_, ?_, ?_⟩
  · rw [hgerm.eq_of_nhds]
    change |F (ρ (B (r, a, (y : Space)), a, (y : Space)), a, (y : Space))| ≤ eB
    rwa [hp]
  · rw [hgerm.fderiv_eq]
    have hz : (fderiv ℝ F (r, a, (y : Space))) (0, 0, 0) = 0 := map_zero _
    have hbz : (fderiv ℝ B (r, a, (y : Space))) (0, 0, 0) = 0 := map_zero _
    have hb : |(1 : ℝ) - fderiv ℝ B (r, a, (y : Space)) (0, 0, 0)| ≤ 1 := by
      rw [hbz, sub_zero, abs_one]
    calc
      _ ≤ (0 : ℝ) + 1 / d * eR :=
        abs_fderiv_outer_movingSection_error_le hB hF hρ hp hinv hd 0 1 0
          hr (by rw [hz, abs_zero]) hb
      _ = eR / d := by ring
  · rw [hgerm.fderiv_eq]
    exact abs_fderiv_outer_movingSection_error_le hB hF hρ hp hinv hd 1 0 0 hr ht
      (by simpa only [zero_sub, abs_neg] using hbt)
  · intro v hv
    rw [hgerm.fderiv_eq]
    refine (abs_fderiv_outer_movingSection_error_le hB hF hρ hp hinv hd 0 0 (J⁻¹ • v)
      hr (hA v hv) (by simpa only [zero_sub, abs_neg] using hbA v hv)).trans_eq ?_
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring

/-- A local comparison expressed as a difference of differentiable graph
potentials transfers a value bound, time bound, intrinsic angular bound
and a two-sided velocity margin. The radial budget measures the half
velocity error, hence the factor two in both endpoints. -/
theorem outer_phase_bounds_of_local_comparison
    {J a κ : ℝ} {y : UnitSphere} {G G₀ : ℝ × ℝ × Space → ℝ}
    {B T A m M eB eT eA eR : ℝ}
    (h₀ : DifferentiableAt ℝ G₀ (a, κ, (y : Space)))
    (hD : DifferentiableAt ℝ (G - G₀) (a, κ, (y : Space)))
    (hB : |G₀ (a, κ, (y : Space))| ≤ B)
    (hT : |fderiv ℝ G₀ (a, κ, (y : Space)) (1, 0, 0)| ≤ T)
    (hA : ‖phaseGraphAngularGradient J G₀ a κ y‖ ≤ A)
    (hm : m ≤ phaseGraphRadial G₀ (a, κ, (y : Space)))
    (hM : phaseGraphRadial G₀ (a, κ, (y : Space)) ≤ M)
    (heB : |(G - G₀) (a, κ, (y : Space))| ≤ eB)
    (heT : |fderiv ℝ (G - G₀) (a, κ, (y : Space)) (1, 0, 0)| ≤ eT)
    (heA : 0 ≤ eA)
    (heY : ∀ v : Space, inner ℝ (y : Space) v = 0 →
      |fderiv ℝ (G - G₀) (a, κ, (y : Space)) (0, 0, J⁻¹ • v)| ≤ eA * ‖v‖)
    (heR : |fderiv ℝ (G - G₀) (a, κ, (y : Space)) (0, 1, 0)| ≤ eR) :
    DifferentiableAt ℝ G (a, κ, (y : Space)) ∧ |G (a, κ, (y : Space))| ≤ B + eB ∧
    |fderiv ℝ G (a, κ, (y : Space)) (1, 0, 0)| ≤ T + eT ∧
    ‖phaseGraphAngularGradient J G a κ y‖ ≤ A + eA ∧
    m - 2 * eR ≤ phaseGraphRadial G (a, κ, (y : Space)) ∧
    phaseGraphRadial G (a, κ, (y : Space)) ≤ M + 2 * eR := by
  let p : ℝ × ℝ × Space := (a, κ, (y : Space))
  have he : G₀ + (G - G₀) = G := by
    funext z
    change G₀ z + (G z - G₀ z) = G z
    ring
  have hd := (h₀.hasFDerivAt.add hD.hasFDerivAt)
  rw [he] at hd
  have hlin (v : ℝ × ℝ × Space) :
      fderiv ℝ G p v = fderiv ℝ G₀ p v + fderiv ℝ (G - G₀) p v := by
    rw [hd.fderiv]
    rfl
  have ha := norm_phaseGraphAngularGradient_le_of_tangent heA hD heY
  have hg : phaseGraphAngularGradient J G a κ y =
      phaseGraphAngularGradient J G₀ a κ y + phaseGraphAngularGradient J (G - G₀) a κ y := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_add_left, inner_phaseGraphAngularGradient J hd.differentiableAt,
      inner_phaseGraphAngularGradient J h₀, inner_phaseGraphAngularGradient J hD,
      hlin, mul_add]
  refine ⟨hd.differentiableAt, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← congrFun he p]
    exact (abs_add_le _ _).trans (add_le_add hB heB)
  · rw [hlin]
    exact (abs_add_le _ _).trans (add_le_add hT heT)
  · rw [hg]
    exact (norm_add_le _ _).trans (add_le_add hA ha)
  · unfold phaseGraphRadial at hm ⊢
    rw [hlin]
    linarith only [hm, (abs_le.mp heR).1]
  · unfold phaseGraphRadial at hM ⊢
    rw [hlin]
    linarith only [hM, (abs_le.mp heR).2]

/-- The canonical inward histories produce phase profiles with the
physical velocity margin at every strictly interior starting radius.
The right endpoint of the cut slab remains included. -/
theorem exists_inward_outer_phase_velocity_bounds
    {N Λ : ℕ} (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (M : ℕ) {d : ℝ} (hd : 1 ≤ d) :
    ∃ ε₀ > (0 : ℝ), ∃ ℓ > (0 : ℝ), ∃ η > (0 : ℝ),
      ∃ (exponent : Ioo (0 : ℝ) ε₀ → ℕ)
        (H : Ioo (0 : ℝ) ε₀ → ℕ → InwardSpherePoint → ℝ),
      ∀ u : Ioo (0 : ℝ) ε₀,
        let ε : ℝ := u
        let α := 2 / ((exponent u : ℝ) - 1)
        let J := nullSphereRadius (α * (ε ^ 2 * ℓ))
        let aₛ := 1 - ε ^ (1 / 8 : ℝ)
        Odd (exponent u) ∧ 5 < exponent u ∧
        |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 ∧
        (ε < η → ∀ r ≤ M, ContDiffOn ℝ ∞ (H u r) (inwardSphereDomain aₛ) ∧
          ∀ Ω : ℝ × ℝ, ∀ a : ℝ, ∀ κ ∈ Ioc aₛ (2 * radialCut ε), ∀ y : UnitSphere,
            let G := inwardPhaseGraph Ω ε (fun p ↦ H u r (p.2.1, J • p.2.2, p.1))
            DifferentiableAt ℝ G (a, κ, (y : Space)) ∧
            1 / (2 * κ) ≤ phaseGraphRadial G (a, κ, (y : Space)) ∧
            phaseGraphRadial G (a, κ, (y : Space)) ≤ 258 / κ ∧
            (4 * radialCut ε)⁻¹ ≤ phaseGraphRadial G (a, κ, (y : Space))) := by
  obtain ⟨aStar, c, ε₀, hε₀, hℓ, hc₀, hc₁, exponent, P, p, S, v, hscale, hhist, hv,
    C, hC, η, hη, hb⟩ :=
    exists_uniform_inward_singleton_histories_physical_velocity_margin hN hΛ M hd
  let ℓ := (aStar / 16) / ((Λ : ℝ) ^ 2 * N)
  let I := Ioo (0 : ℝ) ε₀
  let ε (u : I) : ℝ := u
  let α (u : I) : ℝ := 2 / ((exponent u : ℝ) - 1)
  let L (u : I) := ε u ^ 2 * ℓ
  let J (u : I) := nullSphereRadius (α u * L u)
  let g (u : I) := inwardRadialPotential (α u) (L u) (v u)
  let hN₀ : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
  let A := incidentLabels hN₀ hΛ
  let H (u : I) (r : ℕ) :=
    (S u r).physicalPotential (P u) A r (ε u) (radialCut (ε u)) (g u)
  refine ⟨ε₀, hε₀, ℓ, hℓ, min η 1, lt_min hη zero_lt_one, exponent, H, ?_⟩
  intro u
  refine ⟨(hscale u).1, (hscale u).2.1, (hscale u).2.2, ?_⟩
  intro hu r hr
  have he : 0 < ε u := u.property.1
  have he₁ : ε u < 1 := hu.trans_le (min_le_right _ _)
  have haₛ : 0 < 1 - ε u ^ (1 / 8 : ℝ) :=
    sub_pos.mpr (Real.rpow_lt_one he.le he₁ (by norm_num))
  have halpha : 0 < α u := by
    have hh : (5 : ℝ) < (exponent u : ℝ) := Nat.cast_lt.mpr (hscale u).2.1
    exact div_pos two_pos (by linarith only [hh])
  have hg : ContDiffOn ℝ ∞ (g u) (Ici (1 - ε u ^ (1 / 8 : ℝ))) :=
    (contDiffOn_inwardRadialPotential halpha (mul_pos (sq_pos_of_pos he) hℓ) (hv u).1).mono
      (fun _ hs ↦ haₛ.trans_le hs)
  have hH : ContDiffOn ℝ ∞ (H u r) (inwardSphereDomain (1 - ε u ^ (1 / 8 : ℝ))) :=
    (S u r).contDiffOn_physicalPotential (P u) A r (ε u) (radialCut (ε u)) hg
      (fun i j hj ↦ ((hhist u).bounds r hr).rapid_sphere_fast (P u) (S u r) haₛ.le i hj)
  refine ⟨hH, ?_⟩
  intro Ω a κ hκ y G
  let z : InwardSpherePoint := (κ, J u • (y : Space), (a / ε u) • Ω)
  have hn : inwardSphereDomain (1 - ε u ^ (1 / 8 : ℝ)) ∈ 𝓝 z := by
    have hrad : Ici (1 - ε u ^ (1 / 8 : ℝ)) ∈ 𝓝 z.1 := Ici_mem_nhds hκ.1
    exact (prod_mem_nhds hrad (univ_mem : (univ : Set (Space × (ℝ × ℝ))) ∈ 𝓝 z.2))
  have hHz : DifferentiableAt ℝ (H u r) z := (hH.contDiffAt hn).differentiableAt (by simp)
  obtain ⟨hG, hder⟩ := fderiv_inward_outer_phase hHz 0 1 0
  have hrad : phaseGraphRadial G (a, κ, (y : Space)) =
      (S u r).physicalVelocity (P u) A r (ε u) (radialCut (ε u)) (g u) z := by
    unfold phaseGraphRadial
    change 2 * fderiv ℝ G (a, κ, (y : Space)) (0, 1, 0) = _
    rw [show fderiv ℝ G (a, κ, (y : Space)) (0, 1, 0) =
      fderiv ℝ (H u r) z (1, 0, 0) by simpa only [zero_div, zero_smul, smul_zero] using hder]
    rw [InwardSequenceStage.physicalVelocity, inwardGraphRadial]
    change _ = 2 * fderivWithin ℝ (H u r)
      (inwardSphereDomain (1 - ε u ^ (1 / 8 : ℝ))) z (1, 0, 0)
    rw [fderivWithin_of_mem_nhds hn]
  have hbounds := hb u (hu.trans_le (min_le_left _ _)) r hr κ ⟨hκ.1.le, hκ.2⟩ y ((a / ε u) • Ω)
  rw [hrad]
  exact ⟨hG, hbounds.2.1, hbounds.2.2.1, hbounds.2.2.2.2.2.1⟩

/-- The outgoing packet disks cover the original packet balls. The slow
net covers their complement, and the remaining slow radius exceeds its
mesh. The two radii can vary with the outgoing slice. -/
theorem mem_outer_comparison_ball_of_slow_net {X ι σ : Type*} [PseudoMetricSpace X]
    (packet : ι → X) (slow : σ → X) {d D Ds Dprop : ℝ}
    (hpacket : d / 4 ≤ 2 * D - Ds) (hslow : (2 : ℝ) ≤ Dprop + 2 - Ds)
    (hnet : ∀ x ∈ (⋃ i, ball (packet i) (d / 4))ᶜ, ∃ j, x ∈ ball (slow j) (1 / 4))
    (x : X) :
    (∃ i, x ∈ ball (packet i) (2 * D - Ds)) ∨
      (∃ j, x ∈ ball (slow j) (Dprop + 2 - Ds)) := by
  by_cases hx : x ∈ ⋃ i, ball (packet i) (d / 4)
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact Or.inl ⟨i, ball_subset_ball hpacket hi⟩
  · obtain ⟨j, hj⟩ := hnet x hx
    exact Or.inr ⟨j, ball_subset_ball ((by norm_num : (1 / 4 : ℝ) ≤ 2).trans hslow) hj⟩

/-- First-jet comparisons on packet and slow domains bound a whole slice
once those domains cover the sphere. Each reference has radial margin
`2 * m`, of which at most `m` is spent on the comparison error. -/
theorem outer_phase_bounds_on_slice_of_comparison_cover {ι : Type*}
    {G : ℝ × ℝ × Space → ℝ} {J a κ B T A m M eB eT eA eR : ℝ}
    (D : ι → Set UnitSphere) (cover : ∀ y, ∃ i, y ∈ D i)
    (heA : 0 ≤ eA) (hsmall : 2 * eR ≤ m)
    (hlocal : ∀ i, ∀ y ∈ D i, ∃ F : ℝ × ℝ × Space → ℝ,
      let p := (a, κ, (y : Space))
      DifferentiableAt ℝ F p ∧ DifferentiableAt ℝ (G - F) p ∧
      |F p| ≤ B ∧ |fderiv ℝ F p (1, 0, 0)| ≤ T ∧
      ‖phaseGraphAngularGradient J F a κ y‖ ≤ A ∧
      2 * m ≤ phaseGraphRadial F p ∧ phaseGraphRadial F p ≤ M ∧
      |(G - F) p| ≤ eB ∧ |fderiv ℝ (G - F) p (1, 0, 0)| ≤ eT ∧
      (∀ v : Space, inner ℝ (y : Space) v = 0 →
        |fderiv ℝ (G - F) p (0, 0, J⁻¹ • v)| ≤ eA * ‖v‖) ∧
      |fderiv ℝ (G - F) p (0, 1, 0)| ≤ eR) :
    ∀ y : UnitSphere,
      let p := (a, κ, (y : Space))
      DifferentiableAt ℝ G p ∧ |G p| ≤ B + eB ∧
      |fderiv ℝ G p (1, 0, 0)| ≤ T + eT ∧
      ‖phaseGraphAngularGradient J G a κ y‖ ≤ A + eA ∧
      m ≤ phaseGraphRadial G p ∧ phaseGraphRadial G p ≤ M + 2 * eR := by
  intro y p
  obtain ⟨i, hy⟩ := cover y
  obtain ⟨F, hF, hD, hB, hT, hA, hm, hM, heB, heT, heY, heR⟩ := hlocal i y hy
  obtain ⟨hd, hb, ht, ha, hlo, hhi⟩ :=
    outer_phase_bounds_of_local_comparison hF hD hB hT hA hm hM heB heT heA heY heR
  exact ⟨hd, hb, ht, ha, (show m ≤ 2 * m - 2 * eR by linarith only [hsmall]).trans hlo, hhi⟩

/-- A comparison of order `loss + 2` absorbs `loss` inverse powers and
leaves at most half the radial margin `c / radialCut ε` for the velocity
error, when the error budget measures the half velocity. -/
theorem eventually_outer_comparison_radial_error_small {c C : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (loss : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      2 * (C * ε ^ (loss + 2) * ε⁻¹ ^ loss) ≤ c / radialCut ε := by
  let δ := min 1 (c / (2 * (C + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hc (by positivity))
  have htail : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < δ := nhdsWithin_le_nhds (Iio_mem_nhds hδ)
  filter_upwards [htail, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε ht hε
  have he : 0 < ε := hε
  have he₁ : ε ≤ 1 := ht.le.trans (min_le_left _ _)
  have hK : radialCut ε ≤ ε⁻¹ := by
    rw [radialCut, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge he he₁ (by norm_num)
  have hreduce : ε ^ (loss + 2) * ε⁻¹ ^ loss = ε ^ 2 := by
    rw [Nat.add_comm loss 2, pow_add, inv_pow, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ he.ne'), mul_one]
  have hsmall : ε * (2 * (C + 1)) ≤ c :=
    (le_div_iff₀ (by positivity)).mp (ht.le.trans (min_le_right _ _))
  apply (le_div_iff₀ (Real.rpow_pos_of_pos he _)).2
  rw [mul_assoc C, hreduce]
  calc
    2 * (C * ε ^ 2) * radialCut ε ≤ 2 * (C * ε ^ 2) * ε⁻¹ :=
      mul_le_mul_of_nonneg_left hK (by positivity)
    _ = ε * (2 * C) := by field_simp
    _ ≤ ε * (2 * (C + 1)) := by
      gcongr
      exact le_add_of_nonneg_right zero_le_one
    _ ≤ c := hsmall

end NLW
