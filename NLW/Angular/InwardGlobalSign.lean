module

public import NLW.Angular.InwardExteriorTiltJets
public import NLW.Angular.InwardExteriorResidual
public import NLW.Angular.InwardSlowEvaluatedRemainder
public import NLW.Angular.InwardSelectedHeatTrace
public import NLW.Angular.InwardDisplacedHeatTrace

import NLW.Angular.InwardSignMean
import NLW.Angular.InwardNormalCorrector
import NLW.Angular.InverseWords
import NLW.Angular.InwardLogHeat
import NLW.Angular.InwardRadialReplacement
import all NLW.Angular.InwardSpherePatch
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Gluing the inward height and evaluating its exterior sign -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Plane" => (ℝ × ℝ)
local notation "T₂" => (2 * Real.pi)

/-- Express the real temporal primitive in the original physical angle after
a chart phase translation. The translation may depend on the slow point. -/
theorem inward_torus_temporal_primitive_translate {f : Plane → ℝ}
    (hp₁ : ∀ t, Function.Periodic (fun s ↦ f (s, t)) T₂)
    (hp₂ : ∀ s, Function.Periodic (fun t ↦ f (s, t)) T₂)
    (P : ℕ) (φ θ : Plane) :
    (latticeReconstruct 1 (latticeTemporalPrimitive P
      (torusTiltLatticeCoeff (fun α ↦ (f (α + φ) : ℂ)))) θ 0).re =
    (latticeReconstruct 1 (latticeTemporalPrimitive P
      (torusTiltLatticeCoeff (fun α ↦ (f α : ℂ)))) (θ + φ) 0).re := by
  rw [torusTiltLatticeCoeff_comp_add (f := fun α ↦ (f α : ℂ))
    (fun t s ↦ congrArg Complex.ofReal (hp₁ t s))
    (fun s t ↦ congrArg Complex.ofReal (hp₂ s t)),
    lattice_reconstruct_temporal_primitive_translate]

/-- When the two chart sources pull back to the same source in the original
angle, the cubic heights agree after restoring their respective phases. -/
theorem inward_cubic_height_eq_of_physical_source_eq
    {f g : Plane → ℝ}
    (hf₁ : ∀ t, Function.Periodic (fun s ↦ f (s, t)) T₂)
    (hf₂ : ∀ s, Function.Periodic (fun t ↦ f (s, t)) T₂)
    (hg₁ : ∀ t, Function.Periodic (fun s ↦ g (s, t)) T₂)
    (hg₂ : ∀ s, Function.Periodic (fun t ↦ g (s, t)) T₂)
    (P : ℕ) (φ ψ θ : Plane) (B ε : ℝ)
    (h : ∀ α, f (α + φ) = g (α + ψ)) :
    B + ε ^ 3 * (latticeReconstruct 1 (latticeTemporalPrimitive P
      (torusTiltLatticeCoeff (fun α ↦ (f α : ℂ)))) (θ + φ) 0).re =
    B + ε ^ 3 * (latticeReconstruct 1 (latticeTemporalPrimitive P
      (torusTiltLatticeCoeff (fun α ↦ (g α : ℂ)))) (θ + ψ) 0).re := by
  rw [← inward_torus_temporal_primitive_translate hf₁ hf₂ P φ θ,
    ← inward_torus_temporal_primitive_translate hg₁ hg₂ P ψ θ]
  simp_rw [h]

/-- On the packet exterior, the chart's cubic height comes from the
reciprocal of the common physical velocity at the constant quadratic radius.
The phase translation is performed before taking the temporal primitive. -/
theorem InwardPacketData.inward_quadratic_corrected_height_eq_physical_reciprocal
    {aStar J D d ε c : ℝ} {N Λ : ℕ} (P : InwardPacketData N Λ aStar J D d)
    (v : UnitSphere)
    (hfar : ∀ i q, q ∈ P.packets i → (d / 10 + 1) / J ≤ dist v q)
    (k : Fin P.count) (hactive : dist v (P.centers k) ≤ 4 * D / J)
    (R : ℝ × InwardTraceParameters → ℝ) (V : Plane → ℝ) (φ : Plane)
    (hp₁ : ∀ t, Function.Periodic (fun s ↦ V (s, t)) T₂)
    (hp₂ : ∀ s, Function.Periodic (fun t ↦ V (s, t)) T₂) :
    let x := frameProjection (P.centers k) (J • (v : Space))
    let B := 1 + ε ^ 2 * c
    let Q := fun z : InwardTraceParameters ↦
      angularPotential N (incidentAmplitude N Λ (P.envelope k) z.1) z.2
    (∀ θ, R (B, x, θ + φ) = V θ) →
    ∀ θ, B + ε ^ 3 * inwardQuadraticTiltCorrector ε c (10 * N) Λ R Q x (θ + φ) =
      B + ε ^ 3 * (latticeReconstruct 1 (latticeTemporalPrimitive (10 * N)
        (torusTiltLatticeCoeff (fun α ↦ (((B - 1 / V α) / ε ^ 2 : ℝ) : ℂ)))) θ 0).re := by
  intro x B Q hV θ
  let T (α : Plane) := inwardQuadraticNormalizedTilt ε c (10 * N) Λ R Q (x, α)
  let W (α : Plane) := (B - 1 / V α) / ε ^ 2
  have he (α : Plane) : T (α + φ) = W α := by
    have hg := P.eventually_inwardQuadraticNormalizedTilt_eq_reciprocal
      (ε := ε) (c := c) v hfar k hactive R (α + φ)
    exact (mem_of_mem_nhds hg).trans (congrArg (fun u ↦ (B - 1 / u) / ε ^ 2) (hV α))
  have hW₁ t : Function.Periodic (fun s ↦ W (s, t)) T₂ :=
    fun s ↦ congrArg (fun u ↦ (B - 1 / u) / ε ^ 2) (hp₁ t s)
  have hW₂ s : Function.Periodic (fun t ↦ W (s, t)) T₂ :=
    fun t ↦ congrArg (fun u ↦ (B - 1 / u) / ε ^ 2) (hp₂ s t)
  have hT (α : Plane) : T α = W (α - φ) := by
    simpa only [sub_add_cancel] using he (α - φ)
  have hT₁ t : Function.Periodic (fun s ↦ T (s, t)) T₂ := by
    intro s
    simp only [hT]
    change W (s + T₂ - φ.1, t - φ.2) = W (s - φ.1, t - φ.2)
    rw [add_sub_right_comm]
    exact hW₁ (t - φ.2) (s - φ.1)
  have hT₂ s : Function.Periodic (fun t ↦ T (s, t)) T₂ := by
    intro t
    simp only [hT]
    change W (s - φ.1, t + T₂ - φ.2) = W (s - φ.1, t - φ.2)
    rw [add_sub_right_comm]
    exact hW₂ (s - φ.1) (t - φ.2)
  change B + ε ^ 3 * (latticeReconstruct 1 (latticeTemporalPrimitive (10 * N)
    (torusTiltLatticeCoeff (fun α ↦ (T α : ℂ)))) (θ + φ) 0).re = _
  rw [← inward_torus_temporal_primitive_translate hT₁ hT₂ (10 * N) φ θ]
  simp_rw [he, W]

/-- At constant height, the round graph identity reduces to the reciprocal
tilt times the radial velocity derivative, the temporal derivative, and
the round Laplacian of the potential restricted to that height. -/
theorem inward_round_graph_identity_const_height {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G R : ℝ × E → ℝ} (hG : ContDiff ℝ 2 G) (hR : ContDiff ℝ 1 R)
    (hGR : ∀ z, R z = 2 * fderiv ℝ G z (1, 0))
    (J ε L B : ℝ) (p d₀ d₁ d₂ dᵣ : E) :
    flatGraphResidual ε B (R (B, p)) (fderiv ℝ R (B, p) (1, 0)) L
      (fderiv ℝ R (B, p) (0, d₀))
      (inwardRoundLaplacian J ε G (B, p) (0, d₁) (0, d₂) (0, dᵣ)) =
    (B - 1 / R (B, p)) * fderiv ℝ R (B, p) (1, 0) +
      fderiv ℝ (fun z ↦ R (B, z)) p d₀ / ε + 2 * L +
      inwardRoundLaplacian J ε (fun z ↦ G (B, z)) p d₁ d₂ dᵣ / (2 * ε ^ 2) := by
  have hz (x : E) : (0 : E →L[ℝ] ℝ) x = 0 := rfl
  simpa only [Function.comp_def, inwardRoundTilt, inwardRoundFluxDiv,
    show inwardRoundLaplacian J ε (fun _ : E ↦ B) p d₁ d₂ dᵣ = 0 by
      simp [inwardRoundLaplacian, graphSecond, fderiv_const_apply],
    fderiv_const_apply, hz, zero_div, sub_zero, zero_pow
      (by decide : (2 : ℕ) ≠ 0), zero_add, mul_zero, add_zero] using
    inward_round_graph_identity hG hR (B := fun _ ↦ B) contDiff_const hGR J ε L p d₀ d₁ d₂ dᵣ

/-- At a constant quadratic height the normalized reciprocal sign is
determined by the model residual, the Laplacian of the restricted potential,
and the radial derivative of the velocity. The identity keeps the latter
as a factor, so no division by that derivative is needed. -/
theorem inward_round_const_height_sign_error_mul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G R : ℝ × E → ℝ} (hG : ContDiff ℝ 2 G) (hR : ContDiff ℝ 1 R)
    (hGR : ∀ z, R z = 2 * fderiv ℝ G z (1, 0))
    {ε : ℝ} (hε : ε ≠ 0) (J ℓ B AStar : ℝ) (p d₀ d₁ d₂ dᵣ : E) :
    let U := R (B, p)
    let U₁ := fderiv ℝ R (B, p) (1, 0)
    let Γ := -(B - 1 / U) / ε ^ 2
    let M := flatGraphResidual ε B U U₁ (ε ^ 2 * ℓ)
      (fderiv ℝ R (B, p) (0, d₀))
      (inwardRoundLaplacian J ε G (B, p) (0, d₁) (0, d₂) (0, dᵣ))
    (Γ - (AStar - 2 * ℓ)) * (-U₁) =
      M / ε ^ 2 - fderiv ℝ (fun z ↦ R (B, z)) p d₀ / ε ^ 3 -
        (inwardRoundLaplacian J ε (fun z ↦ G (B, z)) p d₁ d₂ dᵣ /
          (2 * ε ^ 4) + AStar) + (AStar - 2 * ℓ) * (1 + U₁) := by
  intro U U₁ Γ M
  dsimp only [U, U₁, Γ, M]
  rw [inward_round_graph_identity_const_height hG hR hGR]
  field_simp [hε]
  ring

/-- The constant-height sign identity in spherical coordinates. Its terms
are intrinsic, so it applies to a slow potential at any sphere point,
including points outside every projection chart. -/
theorem inward_sphere_const_height_sign_error_mul
    {F : ℝ × Space → ℝ} (hF : ContDiff ℝ 2 F)
    {ε : ℝ} (hε : ε ≠ 0) (J ℓ B AStar t : ℝ) (y : UnitSphere) :
    let R (z : ℝ × Space) := 2 * fderiv ℝ F z (1, 0)
    let U := R (B, (y : Space))
    let U₁ := fderiv ℝ R (B, (y : Space)) (1, 0)
    let Γ := -(B - 1 / U) / ε ^ 2
    (Γ - (AStar - 2 * ℓ)) * (-U₁) =
      acousticModelGraphRhs J (ε ^ 2 * ℓ) 0 (fun z ↦ F z.2) t B y / ε ^ 2 -
        (sphericalLaplaceAtRadius J (fun z ↦ F (B, z)) y / (2 * ε ^ 2) + AStar) +
        (AStar - 2 * ℓ) * (1 + U₁) := by
  intro R U U₁ Γ
  let π := ContinuousLinearMap.snd ℝ ℝ (ℝ × Space)
  let w : ℝ × ℝ × Space := (t, B, (y : Space))
  have hr : phaseGraphRadial (fun z : ℝ × ℝ × Space ↦ F z.2) = R ∘ π := by
    funext z
    unfold phaseGraphRadial
    change 2 * fderiv ℝ (F ∘ π) z (0, 1, 0) = _
    rw [fderiv_comp z (hF.differentiable (by decide) _) π.differentiableAt,
      ContinuousLinearMap.fderiv]
    rfl
  have hR : Differentiable ℝ R := by
    have hd := (hF.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
    exact (differentiable_const _).mul (hd.clm_apply (differentiable_const _))
  have htime : fderiv ℝ (R ∘ π) w (1, 0, 0) = 0 := by
    rw [fderiv_comp w (hR _) π.differentiableAt, ContinuousLinearMap.fderiv]
    change fderiv ℝ R (B, (y : Space)) 0 = 0
    exact map_zero _
  have hrad : fderiv ℝ (R ∘ π) w (0, 1, 0) = U₁ := by
    rw [fderiv_comp w (hR _) π.differentiableAt, ContinuousLinearMap.fderiv]
    rfl
  unfold acousticModelGraphRhs
  dsimp only
  rw [hr, htime, hrad]
  change (Γ - (AStar - 2 * ℓ)) * (-U₁) =
    (0 + (B - 1 / U) * U₁ + sphericalLaplaceAtRadius J (fun z ↦ F (B, z)) y / 2 +
      0 * U + 2 * (ε ^ 2 * ℓ)) / ε ^ 2 -
      (sphericalLaplaceAtRadius J (fun z ↦ F (B, z)) y / (2 * ε ^ 2) + AStar) +
      (AStar - 2 * ℓ) * (1 + U₁)
  dsimp only [Γ]
  field_simp [hε]
  ring

/-- At constant quadratic height, rapid velocity differences survive
reciprocal evaluation and division by epsilon squared. The velocity jets
are measured on the same physical domain as the normalized difference. -/
theorem exists_norm_inward_const_height_reciprocal_sub_jets_le
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε : ι → ℝ} (hε : ∀ i, 0 < ε i) (c₀ : ℝ)
    (s X : ι → Set E) (U V : ι → E → ℝ)
    (hs : ∀ i, UniqueDiffOn ℝ (s i))
    (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (s i)) (hV : ∀ i, ContDiffOn ℝ ∞ (V i) (s i))
    (hUp : ∀ i x, x ∈ s i → 1 / 2 ≤ U i x) (hVp : ∀ i x, x ∈ s i → 1 / 2 ≤ V i x)
    (hUJet : ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ i x, x ∈ s i →
      ‖iteratedFDerivWithin ℝ n (U i) (s i) x‖ ≤ C)
    (hVJet : ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ i x, x ∈ s i →
      ‖iteratedFDerivWithin ℝ n (V i) (s i) x‖ ≤ C)
    (hsub : ∀ n : ℕ, ∀ q : ℝ, ∃ C ≥ (0 : ℝ), ∀ i, ∀ x ∈ X i, x ∈ s i →
      ‖iteratedFDerivWithin ℝ n (fun y ↦ U i y - V i y) (s i) x‖ ≤ C * ε i ^ q)
    (n : ℕ) (q : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ i, ∀ x ∈ X i, x ∈ s i →
      ‖iteratedFDerivWithin ℝ n (fun y ↦
        ((1 + ε i ^ 2 * c₀ - 1 / U i y) - (1 + ε i ^ 2 * c₀ - 1 / V i y)) /
          ε i ^ 2) (s i) x‖ ≤ C * ε i ^ q := by
  simpa only [graphTilt, planarNormSq, zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_add, zero_div, sub_zero, add_zero] using
    (exists_norm_normalized_graphTilt_sub_jets_le_rpow ε hε s X
      (fun i _ ↦ 1 + ε i ^ 2 * c₀) (fun _ _ ↦ 0) U V (fun _ _ ↦ (0, 0))
      hs hU hV hUp hVp hUJet hVJet hsub n q)

/-- On the entire packet exterior, the leading spherical heat contribution
to the sign differs from `AStar - 2 * ℓ` by exactly one half of the heat
trace discrepancy, including after any scaled rotation word. -/
theorem InwardPacketData.scaledSphereWord_exterior_heat_sign
    {aStar J D d ℓ : ℝ} {N Λ : ℕ} (P : InwardPacketData N Λ aStar J D d)
    (v : UnitSphere)
    (hfar : ∀ i q, q ∈ P.packets i → (d / 10 + 1) / J ≤ dist v q)
    (H : UnitSphere → ℝ) (w : List (Fin 3 × Fin 3)) :
    let AStar := aStar / ((Λ : ℝ) ^ 2 * N)
    |scaledSphereWord J w (fun y ↦
      -(2 * ℓ + (J ^ 2)⁻¹ * sphereLaplacian H y / 2) - (AStar - 2 * ℓ)) v| =
    |scaledSphereWord J w (fun y ↦ P.correction y - (J ^ 2)⁻¹ * sphereLaplacian H y) v| / 2 := by
  intro AStar
  have hg := (P.eventually_tapered_envelope_eq_zero_and_correction_eq_const v hfar).mono
    (fun _ hy ↦ hy.2)
  obtain ⟨s, hs, hso, hvs⟩ := mem_nhds_iff.mp hg
  have he : EqOn (fun y : UnitSphere ↦
      -(2 * ℓ + (J ^ 2)⁻¹ * sphereLaplacian H y / 2) - (AStar - 2 * ℓ))
      (fun y ↦ (1 / 2 : ℝ) * (P.correction y - (J ^ 2)⁻¹ * sphereLaplacian H y)) s := by
    intro y hy
    dsimp only
    rw [show P.correction y = -2 * AStar from hs hy]
    ring
  rw [scaledSphereWord_eqOn_of_isOpen J w hso he hvs, scaledSphereWord_const_mul,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  ring

/-- The exterior slow sign error, as a spherical germ, is the sum of the
normalized model residual, the first heat-trace error, the displaced
potential Laplacian error, and the radial velocity error. -/
theorem InwardPacketData.eventually_sphere_const_height_sign_error_mul_eq
    {aStar J D d ℓ B t ε : ℝ} {N Λ : ℕ} (P : InwardPacketData N Λ aStar J D d)
    (y : UnitSphere)
    (hy : ∀ i q, q ∈ P.packets i → (d / 10 + 1) / J ≤ dist y q)
    {F : ℝ × Space → ℝ} (hF : ContDiff ℝ 2 F) (hε : ε ≠ 0)
    (H : UnitSphere → ℝ) :
    let AStar := aStar / ((Λ : ℝ) ^ 2 * N)
    let R (z : ℝ × Space) := 2 * fderiv ℝ F z (1, 0)
    let U₁ (z : UnitSphere) := fderiv ℝ R (B, (z : Space)) (1, 0)
    let Γ (z : UnitSphere) := -(B - 1 / R (B, (z : Space))) / ε ^ 2
    (fun z ↦ (Γ z - (AStar - 2 * ℓ)) * (-U₁ z)) =ᶠ[𝓝 y]
      (fun z ↦ acousticModelGraphRhs J (ε ^ 2 * ℓ) 0 (fun w ↦ F w.2) t B z / ε ^ 2 +
        (P.correction z - (J ^ 2)⁻¹ * sphereLaplacian H z) / 2 -
        (sphericalLaplaceAtRadius J (fun x ↦ F (B, x)) z / ε ^ 2 -
          (J ^ 2)⁻¹ * sphereLaplacian H z) / 2 + (AStar - 2 * ℓ) * (1 + U₁ z)) := by
  intro AStar R U₁ Γ
  filter_upwards [P.eventually_tapered_envelope_eq_zero_and_correction_eq_const y hy] with z hz
  have hsign := inward_sphere_const_height_sign_error_mul hF hε J ℓ B AStar t z
  change (Γ z - (AStar - 2 * ℓ)) * (-U₁ z) = _ at hsign
  change (Γ z - (AStar - 2 * ℓ)) * (-U₁ z) = _
  rw [hsign, show P.correction z = -2 * AStar from hz.2]
  ring

/-- The selected first heat coefficient supplies a uniform exterior sign
trace on the whole sphere, in every prescribed scaled rotation order. -/
theorem exists_inward_selected_exterior_heat_sign_word_bound
    {N Λ : ℕ} (hN : 1 ≤ N) (hΛ : 4 ≤ Λ)
    (B C : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m) :
    ∃ K : ℕ → ℝ, (∀ n, 0 ≤ K n) ∧
      ∀ {ε J d : ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ d →
        let D := ε ^ (-1 / 256 : ℝ)
        let D₁ := ε ^ (-1 / 128 : ℝ)
        let a := 1 - ε ^ (1 / 8 : ℝ)
        120 * D ≤ D₁ → D₁ ≤ J →
        ∀ {aStar : ℝ} (P : InwardPacketData N Λ aStar J D d) (hD : 1 ≤ D),
          (∀ k m x, ‖iteratedFDeriv ℝ m (P.envelope k) x‖ ≤ C m) →
          (∀ m x, ‖iteratedFDeriv ℝ m (fun z : Space =>
            ((Λ : ℝ) ^ 2 * N) * P.correction z) x‖ ≤ B m * ((d / J)⁻¹) ^ m) →
          ∀ H₀ : InwardSmoothBackground a,
            inward_adjusted_heat_rule J D₁ P.correction 0
              (globalFirstHeatSource N Λ P.centers P.envelope P.radius_ge_one hD) H₀ →
            ∀ (ℓ : ℝ) (n : ℕ) (w : List (Fin 3 × Fin 3)), w.length ≤ n →
            ∀ y : UnitSphere,
              (∀ i q, q ∈ P.packets i → (d / 10 + 1) / J ≤ dist y q) →
              |scaledSphereWord J w (fun z : UnitSphere =>
                -(2 * ℓ + (J ^ 2)⁻¹ * sphereLaplacian
                  (fun v : UnitSphere ↦ H₀.value (1, v)) z / 2) -
                (aStar / ((Λ : ℝ) ^ 2 * N) - 2 * ℓ)) y| ≤ K n * ε ^ (1 / 256 : ℝ) := by
  obtain ⟨K, hK, htrace⟩ := exists_inward_selected_heatTrace_word_bound hN hΛ B C hC
  refine ⟨fun n ↦ K n / 2, fun n ↦ div_nonneg (hK n) (by norm_num), ?_⟩
  intro ε J d hε hε₁ hd D D₁ a hDD₁ hD₁J aStar P hD henv hcorr H₀ hheat ℓ n w hw y hy
  rw [P.scaledSphereWord_exterior_heat_sign y hy (fun v : UnitSphere ↦ H₀.value (1, v)) w,
    div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (htrace hε hε₁ hd hDD₁ hD₁J P hD henv hcorr H₀ hheat n w hw y) (by norm_num)

namespace InwardSequenceStage

variable {a aStar J D d : ℝ} {N Λ M : ℕ}
variable (P : InwardPacketData N Λ aStar J D d)

/-- The physical exterior height uses the temporal primitive of the
reciprocal of the history velocity on the constant quadratic sphere. -/
@[expose] noncomputable def exteriorReciprocalHeight
    (T : InwardSequenceStage a (fun _ : Unit ↦ P.count))
    (A : IncidentLabels N Λ) (r : ℕ) (ε K c₀ : ℝ) (Gb : ℝ → ℝ)
    (y : UnitSphere) (θ : Plane) : ℝ :=
  let B := 1 + ε ^ 2 * c₀
  B + ε ^ 3 * (latticeReconstruct 1 (latticeTemporalPrimitive (10 * N)
    (torusTiltLatticeCoeff (fun α ↦
      (((B - 1 / T.physicalVelocity P A r ε K Gb (B, J • (y : Space), α)) / ε ^ 2 : ℝ) : ℂ))))
    θ 0).re

/-- At a packet-exterior chart point, the cubic graph reconstructed in the
chart is the physical reciprocal graph. In particular, two overlapping
chart evaluations there agree in the original angles. -/
theorem inwardInitialHeight_eq_exteriorReciprocalHeight
    (T : InwardSequenceStage a (fun _ : Unit ↦ P.count))
    (A : IncidentLabels N Λ) (r : ℕ) (ε K c₀ : ℝ) (Gb : ℝ → ℝ)
    {V : Plane × ℝ × Space → ℝ} (hVs : ContDiff ℝ ∞ V)
    (hV : EqOn V (fun z ↦ T.physicalPotential P A r ε K Gb (z.2.1, J • z.2.2, z.1))
      ((univ : Set Plane) ×ˢ (Ici a ×ˢ (univ : Set Space))))
    (hGb : ContDiffOn ℝ ∞ Gb (Ici a))
    (hfast : ∀ k j, j ≤ r + 2 → RapidProfile a univ (T.fast () k j).representative)
    (hD : 0 < D) (hB : a ≤ 1 + ε ^ 2 * c₀)
    (y : UnitSphere) (hy : ∀ i q, q ∈ P.packets i → (d / 10 + 1) / J ≤ dist y q)
    (k : Fin P.count) (hk : dist y (P.centers k) ≤ 4 * D / J) :
    let x := frameProjection (P.centers k) (J • (y : Space))
    let ρ := (Λ : ℝ) / (A.P : ℝ) / ε
    let G := inwardPacketPhasePotential hD (P.centers k) J ρ V
    let R (w : ℝ × (Plane × Plane)) := 2 * fderiv ℝ G w (1, 0)
    let Q (w : Plane × Plane) := angularPotential N (incidentAmplitude N Λ (P.envelope k) w.2) w.1
    x ∈ frameChartDisk J → frameChartPlanarNorm x ≤ 5 * D →
    ∀ θ, inwardInitialHeight ε c₀ N Λ R Q (θ + ρ • x, x) =
      T.exteriorReciprocalHeight P A r ε K c₀ Gb y θ := by
  intro x ρ G R Q hx hx₅ θ
  let B := 1 + ε ^ 2 * c₀
  let U (α : Plane) := T.physicalVelocity P A r ε K Gb (B, J • (y : Space), α)
  have hJ := zero_lt_one.trans_le P.radius_ge_one
  have hchart : J • (frameChartDirection (P.centers k) J x : Space) = J • (y : Space) := by
    rw [smul_frameChartDirection hJ _ hx, frameChart_frameProjection_of_mem_inward_taper P k y hk]
  have hrad (α : Plane) : R (B, (α + ρ • x, x)) = U α := by
    have he := two_mul_fderiv_inwardPacketPhasePotential_eq_physicalVelocity
      (ι := Unit) (a := fun _ ↦ a) (J := fun _ ↦ J) (D := fun _ ↦ D)
      (P := fun _ ↦ P) (u := ()) T A r ε K Gb k hVs hV hGb hfast hD
      (t := B) hB hx hx₅ (α + ρ • x)
    change R (B, (α + ρ • x, x)) =
      T.physicalVelocity P A r ε K Gb
        (B, J • (frameChartDirection (P.centers k) J x : Space), α + ρ • x - ρ • x) at he
    rw [hchart, add_sub_cancel_right] at he
    exact he
  have hGs : ContDiffOn ℝ ∞ (T.physicalPotential P A r ε K Gb) (Ici a ×ˢ univ) :=
    T.contDiffOn_physicalPotential P A r ε K hGb hfast
  have hu (α : Plane) : U α =
      2 * derivWithin (fun s ↦ T.physicalPotential P A r ε K Gb (s, J • (y : Space), α))
        (Ici a) B :=
    inwardGraphRadial_eq_derivWithin hGs hB (J • (y : Space), α)
  have hU₁ t : Function.Periodic (fun s ↦ U (s, t)) T₂ := by
    intro s
    change U (s + T₂, t) = U (s, t)
    rw [hu, hu]
    apply congrArg (fun f ↦ 2 * derivWithin f (Ici a) B)
    exact funext fun b ↦ T.physicalPotential_periodic_fst P A r ε K Gb b (J • (y : Space)) t s
  have hU₂ s : Function.Periodic (fun t ↦ U (s, t)) T₂ := by
    intro t
    change U (s, t + T₂) = U (s, t)
    rw [hu, hu]
    apply congrArg (fun f ↦ 2 * derivWithin f (Ici a) B)
    exact funext fun b ↦ T.physicalPotential_periodic_snd P A r ε K Gb b (J • (y : Space)) s t
  have henv : P.envelope k x = 0 :=
    (mem_of_mem_nhds (P.eventually_envelope_eq_zero_and_correction_eq_const y hy k hk)).1
  have hQ : Q (θ + ρ • x, x) = 0 := by
    simp only [Q, incidentAmplitude, henv, mul_zero, zero_div, angularPotential, zero_mul,
      Finset.sum_const_zero]
  simp only [inwardInitialHeight, hQ, zero_add, inwardInitialCorrector]
  exact P.inward_quadratic_corrected_height_eq_physical_reciprocal
    (ε := ε) (c := c₀) y hy k hk (fun p ↦ R (p.1, (p.2.2, p.2.1))) U (ρ • x)
    hU₁ hU₂ hrad θ

/-- Beyond all angular tapers the physical velocity is independent of both
angles. The reciprocal height there has zero cubic correction. -/
theorem exteriorReciprocalHeight_eq_const_of_outer
    (T : InwardSequenceStage a (fun _ : Unit ↦ P.count))
    (A : IncidentLabels N Λ) (r : ℕ) (ε K c₀ : ℝ) (Gb : ℝ → ℝ)
    (hGb : ContDiffOn ℝ ∞ Gb (Ici a))
    (hfast : ∀ k j, j ≤ r + 2 → RapidProfile a univ (T.fast () k j).representative)
    (hB : a ≤ 1 + ε ^ 2 * c₀)
    (y : UnitSphere) (hy : ∀ k, 4 * D / J ≤ dist y (P.centers k)) (θ : Plane) :
    T.exteriorReciprocalHeight P A r ε K c₀ Gb y θ = 1 + ε ^ 2 * c₀ := by
  let B := 1 + ε ^ 2 * c₀
  let U (α : Plane) := T.physicalVelocity P A r ε K Gb (B, J • (y : Space), α)
  have hpot (t : ℝ) (α : Plane) :
      T.physicalPotential P A r ε K Gb (t, J • (y : Space), α) =
        T.physicalPotential P A r ε K Gb (t, J • (y : Space), 0) := by
    have hs (β : Plane) : T.physicalPotential P A r ε K Gb (t, J • (y : Space), β) =
        inwardTaperedGraph K Gb (T.sphereSlow P r ε) (t, (y : Space), β) := by
      rw [T.physicalPotential_smul P A r ε K Gb t y β]
      unfold inwardTaperedGraph
      rw [T.sphereCorrection_eq_sphereSlow P A r ε (t, (y : Space), β) (fun k ↦ hy k)]
    exact (hs α).trans ((hs 0).symm)
  have hU (α : Plane) : U α = U 0 := by
    have hG : ContDiffOn ℝ ∞ (T.physicalPotential P A r ε K Gb) (Ici a ×ˢ univ) :=
      T.contDiffOn_physicalPotential P A r ε K hGb hfast
    change inwardGraphRadial a (T.physicalPotential P A r ε K Gb) (B, J • (y : Space), α) =
      inwardGraphRadial a (T.physicalPotential P A r ε K Gb) (B, J • (y : Space), 0)
    rw [inwardGraphRadial_eq_derivWithin hG hB, inwardGraphRadial_eq_derivWithin hG hB]
    exact congrArg (fun f ↦ 2 * derivWithin f (Ici a) B) (funext fun t ↦ hpot t α)
  let b : ℂ := ((B - 1 / U 0) / ε ^ 2 : ℝ)
  have hzero : latticeTemporalPrimitive (10 * N)
      (torusTiltLatticeCoeff (fun _ : Plane ↦ b)) = 0 := by
    rw [← latticeTemporalPrimitive_torusTiltLatticeCoeff_sub_const
      (f := fun _ : Plane ↦ b) contDiff_const b (10 * N)]
    simp only [sub_self]
    funext q
    simp [latticeTemporalPrimitive, torusTiltLatticeCoeff, torusTiltCoeff,
      AddCircle.fourierCoeffOn_eq_integral]
  change B + ε ^ 3 * (latticeReconstruct 1 (latticeTemporalPrimitive (10 * N)
      (torusTiltLatticeCoeff (fun α ↦ (((B - 1 / U α) / ε ^ 2 : ℝ) : ℂ)))) θ 0).re = B
  simp_rw [hU]
  change B + ε ^ 3 * (latticeReconstruct 1 (latticeTemporalPrimitive (10 * N)
      (torusTiltLatticeCoeff (fun _ : Plane ↦ b))) θ 0).re = B
  rw [hzero]
  simp [latticeReconstruct, latticeSeries]

variable {D₁ : Unit → ℝ} {hN : 0 < N} {hΛ : 4 ≤ Λ}
variable {p : Unit → ∀ k, InitialProfile a (incidentLabels hN hΛ) (P.envelope k)}
variable {c : ℕ → ℝ} {ℓ : ℝ} {S : ℕ → InwardSequenceStage a (fun _ : Unit ↦ P.count)}

/-- The patched slow model differs from the exterior model by the sum of
the retained heat defects, weighted by their potential powers and the
radial cutoff. This identity also holds on both edges of an annulus. -/
theorem History.acousticModelGraphRhs_sphereSlow_sub_exterior_eq_heat_defect
    (hist : History (fun _ : Unit ↦ P) D₁ hN hΛ p c ℓ M S) {r : ℕ} (hr : r ≤ M)
    (hfirst : SolvesInwardSphericalHeat J
      (inwardStepHeatSource P (incidentLabels hN hΛ) c ℓ 2 ((S r).fast ()) ((S r).slow ()))
      ((S r).slow () 0))
    (ε K L δ : ℝ) (Ω : Plane) (Gb : ℝ → ℝ) (t : ℝ) (κ : Ici a) (y : UnitSphere) :
    acousticModelGraphRhs J L δ
        (inwardPhysicalTaperedGraph K ε Ω Gb ((S r).sphereSlow P r ε)) t κ y -
      exteriorSlowModelRhs P (S r) c ℓ r ε K L δ Gb κ y =
      (-2 * inwardRadialCutoff ((κ : ℝ) / K)) *
        ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
          (inwardStepHeatSource P (incidentLabels hN hΛ) c ℓ (j + 2)
              ((S r).fast ()) ((S r).slow ()) κ y -
            (inwardSlowHeatSource a c ℓ
              (fun n (w : ℝ × Space) ↦ (((S r).slow () n).value w : ℂ))
              (j + 2) κ y).re) := by
  rw [hist.acousticModelGraphRhs_sphereSlow_eq_inwardSlowPatchedModelRhs P hr hfirst]
  simp only [inwardSlowPatchedModelRhs, exteriorSlowModelRhs]
  rw [show ∀ (u x y : ℝ), u + x - (u + y) = x - y by intros; ring]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- A uniform coefficient bound for the heat defect gains two powers in the
acoustic slow model, since every retained term is a potential coefficient. -/
theorem History.abs_acousticModelGraphRhs_sphereSlow_sub_exterior_le
    (hist : History (fun _ : Unit ↦ P) D₁ hN hΛ p c ℓ M S) {r : ℕ} (hr : r ≤ M)
    (hfirst : SolvesInwardSphericalHeat J
      (inwardStepHeatSource P (incidentLabels hN hΛ) c ℓ 2 ((S r).fast ()) ((S r).slow ()))
      ((S r).slow () 0))
    {ε C : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (K L δ : ℝ) (Ω : Plane) (Gb : ℝ → ℝ) (t : ℝ) (κ : Ici a) (y : UnitSphere)
    (hdefect : ∀ j ≤ r,
      |inwardStepHeatSource P (incidentLabels hN hΛ) c ℓ (j + 2)
          ((S r).fast ()) ((S r).slow ()) κ y -
        (inwardSlowHeatSource a c ℓ
          (fun n (w : ℝ × Space) ↦ (((S r).slow () n).value w : ℂ))
          (j + 2) κ y).re| ≤ C) :
    |acousticModelGraphRhs J L δ
        (inwardPhysicalTaperedGraph K ε Ω Gb ((S r).sphereSlow P r ε)) t κ y -
      exteriorSlowModelRhs P (S r) c ℓ r ε K L δ Gb κ y| ≤
      2 * (r + 1 : ℕ) * (ε ^ 2 * C) := by
  rw [hist.acousticModelGraphRhs_sphereSlow_sub_exterior_eq_heat_defect P hr hfirst,
    abs_mul, abs_mul,
    abs_of_nonneg (show 0 ≤ inwardRadialCutoff ((κ : ℝ) / K) from Real.smoothTransition.nonneg _)]
  rw [abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [mul_assoc (2 : ℝ) (↑(r + 1) : ℝ)]
  refine mul_le_mul ?_ ?_ (abs_nonneg _) (by norm_num : 0 ≤ (2 : ℝ))
  · exact mul_le_of_le_one_right (by norm_num) (Real.smoothTransition.le_one _)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ Finset.range (r + 1), ε ^ 2 * C := by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul, abs_of_nonneg (pow_nonneg hε _), pow_add,
          mul_comm (ε ^ j) (ε ^ 2), mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg ε)
        exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hε hε₁)).trans
          (hdefect j (Finset.mem_range_succ_iff.mp hj))
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The order-zero annular heat-defect estimate transfers to the difference
of the acoustic slow model and the exterior formula at the same point. -/
theorem exists_acousticModelGraphRhs_sphereSlow_sub_exterior_annulus_le
    {ι : Type*} {a ε D D₁ J d : ι → ℝ} {aStar : ℝ} {N Λ M : ℕ}
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
    (hN : 0 < N) (hΛ : 4 ≤ Λ) (c : ℕ → ℝ) (ℓ : ℝ)
    (p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k))
    (S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count))
    (ha : ∀ u, 0 ≤ a u) (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hD : ∀ u, D u = ε u ^ (-(1 / 256 : ℝ)))
    (hD₁ : ∀ u, 1 ≤ D₁ u) (hscale : ∀ u, D₁ u ≤ ε u ^ (-(1 / 128 : ℝ)))
    (hJ : ∀ u, 12 * D u ≤ J u)
    (hS : ∀ u k, (tsupport ((P u).envelope k)).Nonempty)
    (hbound : ∀ n q b s : ℕ, ∃ B ≥ (0 : ℝ),
      (∀ r ≤ M, ∀ u k j, j ≤ r + 2 → ∀ l ≤ n, ∀ w ≤ q, ∀ z : profileDomain (a u),
        profileSlowWeight (tsupport ((P u).envelope k)) b s z *
          ((S u r).fast () k j).jetSeminorm l w z ≤ B * D₁ u ^ (8 * j)) ∧
      (∀ r ≤ M, ∀ u j, j ≤ r → ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n →
        ∀ t ≥ a u, ∀ y : UnitSphere,
          |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
            (fun s ↦ ((S u r).slow () j).value (s, x)) (Ici (a u)) t) y| ≤
            B * D₁ u ^ (8 * j + 2) / (1 + t / D₁ u ^ 2) ^ b))
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (hfirst : ∀ u r, r ≤ M → SolvesInwardSphericalHeat (J u)
      (inwardStepHeatSource (P u) (incidentLabels hN hΛ) c ℓ 2
        ((S u r).fast ()) ((S u r).slow ())) ((S u r).slow () 0))
    (q : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ u r, r ≤ M → ∀ k (κ : Ici (a u)) (y : UnitSphere),
      3 * D u ≤ dist (J u • (y : Space)) (J u • ((P u).centers k : Space)) →
      dist (J u • (y : Space)) (J u • ((P u).centers k : Space)) ≤ 4 * D u →
      ∀ (K L δ : ℝ) (Ω : Plane) (Gb : ℝ → ℝ) (t : ℝ),
        |acousticModelGraphRhs (J u) L δ
            (inwardPhysicalTaperedGraph K (ε u) Ω Gb ((S u r).sphereSlow (P u) r (ε u))) t κ y -
          exteriorSlowModelRhs (P u) (S u r) c ℓ r (ε u) K L δ Gb κ y| ≤ C * ε u ^ (q + 2) := by
  obtain ⟨C, hC, hdefect⟩ := exists_inward_heat_defect_annulus_le_rpow P (incidentLabels hN hΛ)
    c ℓ S ha hε hε₁ hD hD₁ hscale hJ hS hbound 0 0 q
  refine ⟨2 * (M + 1 : ℕ) * C, by positivity, ?_⟩
  intro u r hr k κ y hlo hhi K L δ Ω Gb t
  have h := (hist u).abs_acousticModelGraphRhs_sphereSlow_sub_exterior_le (P u) hr
    (hfirst u r hr) (hε u).le (hε₁ u) K L δ Ω Gb t κ y (C := C * ε u ^ q) (fun j hj ↦ by
      have hs := hdefect r hr (j + 2) (by omega) (by omega) u k κ y hlo hhi [] (by simp)
      simpa only [iteratedDerivWithin_zero, scaledSphereWord, Function.comp_def,
        Complex.ofRealCLM_apply] using hs)
  refine h.trans ?_
  rw [Real.rpow_add (hε u), Real.rpow_two]
  calc
    _ ≤ 2 * (M + 1 : ℕ) * (ε u ^ 2 * (C * ε u ^ q)) := by
      gcongr
      exact mul_nonneg (sq_nonneg _) (mul_nonneg hC (Real.rpow_nonneg (hε u).le _))
    _ = _ := by ring

/-- Strictly beyond every angular taper, all local mixed jets of the slow
acoustic model agree with the closed-slab exterior model at any interior
radius. The pullback may be taken in ambient physical coordinates. -/
theorem History.iteratedFDerivWithin_sphereSlow_model_eq_exterior_of_outer
    (hist : History (fun _ : Unit ↦ P) D₁ hN hΛ p c ℓ M S) {r : ℕ} (hr : r ≤ M)
    (hfirst : SolvesInwardSphericalHeat J
      (inwardStepHeatSource P (incidentLabels hN hΛ) c ℓ 2 ((S r).fast ()) ((S r).slow ()))
      ((S r).slow () 0))
    (ε K : ℝ) (Ω : Plane) {Gb : ℝ → ℝ} (hGb : ContDiffOn ℝ ∞ Gb (Ici a))
    (t : ℝ) {x : ℝ × Space} (hx : a < x.1)
    (hcont : ContinuousAt (fun z : ℝ × Space ↦ (sphereNormalize (J⁻¹ • z.2) : Space)) x)
    (houter : ∀ k, 4 * D / J < dist (sphereNormalize (J⁻¹ • x.2)) (P.centers k))
    (s : Set (ℝ × Space)) (n : ℕ) :
    iteratedFDerivWithin ℝ n (fun z : ℝ × Space ↦
      acousticModelGraphRhs J (ε ^ 2 * ℓ) 0
        (inwardPhysicalTaperedGraph K ε Ω Gb ((S r).sphereSlow P r ε))
        t z.1 (sphereNormalize (J⁻¹ • z.2))) s x =
    iteratedFDerivWithin ℝ n (fun z : ℝ × Space ↦
      exteriorSlowModelRhsWithin P (S r) c ℓ r ε K Gb
        z.1 (sphereNormalize (J⁻¹ • z.2))) s x := by
  let y (z : ℝ × Space) := sphereNormalize (J⁻¹ • z.2)
  have hnear : ∀ᶠ z in 𝓝 x, a < z.1 ∧ ∀ k, 4 * D / J < dist (y z) (P.centers k) := by
    apply (continuous_fst.continuousAt.eventually (Ioi_mem_nhds hx)).and
    exact eventually_all.mpr fun k ↦ by
      simpa only [Subtype.dist_eq] using
        (hcont.dist (continuousAt_const (y := (P.centers k : Space)))).eventually
          (Ioi_mem_nhds (show 4 * D / J < dist (y x : Space) (P.centers k : Space) from houter k))
  have he : (fun z : ℝ × Space ↦ acousticModelGraphRhs J (ε ^ 2 * ℓ) 0
      (inwardPhysicalTaperedGraph K ε Ω Gb ((S r).sphereSlow P r ε)) t z.1 (y z)) =ᶠ[𝓝 x]
      (fun z : ℝ × Space ↦ exteriorSlowModelRhsWithin P (S r) c ℓ r ε K Gb z.1 (y z)) := by
    filter_upwards [hnear] with z hz
    let κ : Ici a := ⟨z.1, hz.1.le⟩
    exact (hist.acousticModelGraphRhs_sphereSlow_eq_inwardSlowPatchedModelRhs P hr hfirst
      ε K (ε ^ 2 * ℓ) 0 Ω Gb t κ (y z)).trans
      ((inwardSlowPatchedModelRhs_eq_exteriorSlowModelRhs P (incidentLabels hN hΛ)
        (S r) c ℓ r ε K (ε ^ 2 * ℓ) 0 Gb κ (y z) (fun k ↦ (hz.2 k).le)).trans
        (exteriorSlowModelRhsWithin_eq_of_lt P (S r) hGb c ℓ r ε K hz.1 (y z)).symm)
  exact (he.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq he.eq_of_nhds n

/-- The evaluated exterior remainder controls the acoustic slow model in
mixed physical jets above the initial radius and beyond every angular taper. -/
theorem exists_acousticModelGraphRhs_sphereSlow_exterior_mixedJet_le
    {ι : Type*} {a J D ε α : ι → ℝ} {aStar d ℓ : ℝ} {N Λ m : ℕ}
    {c : ℕ → ℝ} (hc : c 0 = 1)
    (hrec : ∀ j : ℕ, 0 < j →
      (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0))
    (hℓ : 0 < ℓ) (hm : 1 ≤ m) (n : ℕ) (A : ℝ) (hA : A + 1 ≤ (m : ℝ))
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d)
    (hN : 0 < N) (hΛ : 4 ≤ Λ)
    (p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k))
    (S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count))
    (v : ι → ℝ → ℝ)
    (ha : ∀ u, a u ∈ Icc (1 / 2 : ℝ) 1)
    (hJ : ∀ u, 1 ≤ J u) (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hα : ∀ u, 0 < α u) (hα₁ : ∀ u, α u < 1 / 2)
    (hround : ∀ u, |1 / α u - ε u ^ 2 * ℓ * Real.exp (1 / ε u)| ≤ 1 / 2)
    (hv : ∀ u, ContDiff ℝ ∞ (v u))
    (hode : ∀ u t, 0 < t →
      DifferentiableAt ℝ (v u) t ∧ 0 < v u t ∧ v u t < 1 - α u ∧ 0 < deriv (v u) t ∧
        ((1 - (1 + 2 * α u) * (v u t) ^ 2) / (1 - (v u t) ^ 2)) * deriv (v u) t =
          2 * (1 - α u) - 2 * v u t * (Real.cosh t / Real.sinh t))
    (hcmp : ∀ u t, 0 < t → (1 - α u) * radialReference t ≤ v u t ∧ v u t ≤ radialReference t) :
    let r := 2 * m - 2
    (∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ ε u ^ (-1 / 128 : ℝ)) hN hΛ
      (fun _ ↦ p u) c ℓ r (S u)) →
    (∀ u, SolvesInwardSphericalHeat (J u)
      (inwardStepHeatSource (P u) (incidentLabels hN hΛ) c ℓ 2 ((S u r).fast ()) ((S u r).slow ()))
      ((S u r).slow () 0)) →
    (∀ q b : ℕ, ∃ B ≥ (0 : ℝ), ∀ u j, j ≤ r → ∀ l (w : List (Fin 3 × Fin 3)),
      l + w.length ≤ q → ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
          (fun k ↦ ((S u r).slow () j).value (k, x)) (Ici (a u)) t) y| ≤
          B * (ε u ^ (-1 / 128 : ℝ)) ^ (8 * j + 2) /
            (1 + t / (ε u ^ (-1 / 128 : ℝ)) ^ 2) ^ b) →
    ∃ C ≥ (0 : ℝ), ∃ δ > (0 : ℝ), ∀ u, ε u < δ →
      ∀ k ≤ n, ∀ t ∈ Ioc (a u) (2 * radialCut (ε u)), ∀ y : UnitSphere,
        (∀ j, 4 * D u / J u < dist y ((P u).centers j)) →
        ∀ (τ : ℝ) (Ω : Plane),
        let Gb := inwardRadialPotential (α u) (ε u ^ 2 * ℓ) (v u)
        ‖iteratedFDerivWithin ℝ k (fun z : ℝ × Space ↦
          acousticModelGraphRhs (J u) (ε u ^ 2 * ℓ) 0
            (inwardPhysicalTaperedGraph (radialCut (ε u)) (ε u) Ω Gb
              ((S u r).sphereSlow (P u) r (ε u))) τ z.1
            (sphereNormalize ((J u)⁻¹ • z.2)))
          (Icc (a u) (2 * radialCut (ε u)) ×ˢ univ) (t, J u • (y : Space))‖ ≤ C * ε u ^ A := by
  intro r hist hfirst hb
  obtain ⟨C, hC, δ, hδ, hmodel⟩ :=
    exists_exteriorSlowModelRhsWithin_mixedJet_le hc hrec hℓ hm n A hA
      P hN hΛ p S v ha hJ hε hε₁ hα hα₁ hround hv hode hcmp hist hfirst hb
  refine ⟨C, hC, δ, hδ, ?_⟩
  intro u hu k hk t ht y hy τ Ω Gb
  have hJ₀ : 0 < J u := zero_lt_one.trans_le (hJ u)
  have hrad : ContDiffOn ℝ ∞ Gb (Ici (a u)) :=
    (contDiffOn_inwardRadialPotential (hα u)
      (mul_pos (pow_pos (hε u) 2) hℓ) (hv u)).mono
        (fun _ h ↦ (by norm_num : (0 : ℝ) < 1 / 2).trans_le ((ha u).1.trans h))
  let x : ℝ × Space := (t, J u • (y : Space))
  have hscale : (J u)⁻¹ • x.2 = (y : Space) := by
    change (J u)⁻¹ • (J u • (y : Space)) = (y : Space)
    rw [smul_smul, inv_mul_cancel₀ hJ₀.ne', one_smul]
  have hyne : (y : Space) ≠ 0 :=
    norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp y.property).trans_ne one_ne_zero)
  have hlin : Continuous (fun z : ℝ × Space ↦ (J u)⁻¹ • z.2) :=
    (continuous_const (y := (J u)⁻¹)).smul continuous_snd
  have hne : (J u)⁻¹ • x.2 ≠ 0 := hscale.symm ▸ hyne
  have hcont : ContinuousAt (fun z : ℝ × Space ↦ (sphereNormalize ((J u)⁻¹ • z.2) : Space)) x :=
    ContinuousAt.comp (f := fun z : ℝ × Space ↦ (J u)⁻¹ • z.2)
      (contDiffAt_sphereNormalize hne).continuousAt hlin.continuousAt
  have houter : ∀ j, 4 * D u / J u < dist (sphereNormalize ((J u)⁻¹ • x.2)) ((P u).centers j) := by
    rw [hscale, sphereNormalize_coe]
    exact hy
  rw [(hist u).iteratedFDerivWithin_sphereSlow_model_eq_exterior_of_outer (P u)
    le_rfl (hfirst u) (ε u) (radialCut (ε u)) Ω hrad τ ht.1 hcont houter]
  exact hmodel u hu k hk t ⟨ht.1.le, ht.2⟩ y hy

local notation "inwardStartTime" => (fun e : ℝ ↦ 1 - e ^ (1 / 8 : ℝ))

open SlowProfile

/-- At the constant quadratic height throughout the packet exterior, the
physical and slow normalized reciprocal tilts differ by an arbitrarily
small power of epsilon. The velocity budget is used two powers higher. -/
theorem History.exists_uniform_const_height_reciprocal_sub_le_rpow
    {ι : Type*} {ε J D D₁ : ι → ℝ} {aStar d : ℝ} {N Λ M : ℕ}
    {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d)
    {p : ∀ u k, InitialProfile (inwardStartTime (ε u)) (incidentLabels hN hΛ) ((P u).envelope k)}
    {S : ∀ u, ℕ → InwardSequenceStage (inwardStartTime (ε u)) (fun _ : Unit ↦ (P u).count)}
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hd : 0 < d) (hdD : ∀ u, d ≤ D u) (hDge : ∀ u, 1 ≤ D u)
    (hJ : ∀ u, 12 * D u ≤ J u)
    (hc : c 0 = 1)
    (hrec : ∀ (n : ℕ), 0 < n →
      (n : ℝ) * radialStationaryLogCoeff c n = c n - (if n = 1 then 2 else 0))
    (hforcing : ∀ u k, let A := incidentLabels hN hΛ
      resonantModes A.P A.d Λ (firstInwardForcing A.P A.d Λ (p u k).F0 (p u k).qIn) = 0)
    (hquarter : ∀ u k (j : AngularIndex N), ∀ t ∈ Ici (inwardStartTime (ε u)), ∀ y,
      |angularTemporal N j * incidentAmplitude N Λ ((P u).envelope k) y *
        burgIntegral (angularDamping N Λ j) t| ≤ 1 / 4)
    (H₀ : ∀ u, InwardSmoothBackground (inwardStartTime (ε u)))
    (hinit : ∀ u (ha : 0 ≤ inwardStartTime (ε u)),
      let a := inwardStartTime (ε u)
      let A := incidentLabels hN hΛ
      let Gb := radialPotentialCoeff a c ℓ
      let V := fun k (_ : ℕ) ↦ (H₀ u).chart ((P u).centers k)
        (P u).chart_pos (P u).chart_lt (P u).chart_inside
      let F := fun k ↦ (p u k).firstInwardInput
      let R := fun k ↦ inwardResonantKnownResidual A ℓ 2 (F k) (V k) Gb
      ∃ hR : ∀ k, RapidProfile a univ (R k).representative,
        let G := fun k ↦ inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
          (inwardAxialPotentialUpdate A.P A.d Λ 2 (F k) (V k) Gb) (V k) Gb
          (IncidentLabels.incidentTransportVelocity hN hΛ ((P u).envelope_smooth k)
            ((P u).envelope_compact k) (hquarter u k) ha (hR k))
        S u 0 = initial (fun _ : Unit ↦ P u) (fun _ ↦ p u)
          (fun _ k ↦ G k 1) (fun _ k ↦ G k 2) (fun _ ↦ H₀ u))
    (hD₁ : ∀ u, 1 ≤ D₁ u) (hscale : ∀ u, D₁ u ≤ ε u ^ (-(1 / 128 : ℝ)))
    (hbound : ∀ n j s : ℕ, ∃ B ≥ (0 : ℝ), ∀ r ≤ M, ∀ u k m, m ≤ r + 2 →
      ∀ i ≤ n, ∀ l ≤ j, ∀ z : profileDomain (inwardStartTime (ε u)),
        profileSlowWeight (tsupport ((P u).envelope k)) 0 s z *
          ((S u r).fast () k m).jetSeminorm i l z ≤ B * D₁ u ^ (8 * m))
    (K : ι → ℝ) (Gb : ι → ℝ → ℝ) (hGb : ∀ i, ContDiffOn ℝ ∞ (Gb i) (Ici (inwardStartTime (ε i))))
    (c₀ : ℝ) :
    ∃ δ > (0 : ℝ), ∀ q : ℝ, ∃ C ≥ (0 : ℝ),
      ∀ u, ε u ≤ δ → ∀ r ≤ M, ∀ (y : UnitSphere) (θ : Plane),
        let B := 1 + ε u ^ 2 * c₀
        let w : InwardSpherePoint := (B, J u • (y : Space), θ)
        let U := (S u r).physicalVelocity (P u) (incidentLabels hN hΛ) r (ε u) (K u) (Gb u) w
        let V := inwardGraphRadial (inwardStartTime (ε u)) (inwardTaperedGraph (K u) (Gb u)
          ((S u r).physicalSlow (P u) r (ε u))) w
        inwardStartTime (ε u) ≤ B → |B - 1| ≤ ε u ^ (1 / 8 : ℝ) → B / K u < 1 / 4 →
        (∀ k p, p ∈ (P u).packets k → (d / 10 + 1) / J u ≤ dist y p) →
        1 / 2 ≤ U → 1 / 2 ≤ V →
        |((B - 1 / U) - (B - 1 / V)) / ε u ^ 2| ≤ C * ε u ^ q := by
  obtain ⟨δ, hδ, hfast⟩ := History.exists_uniform_physicalVelocity_sub_taperedSlow_exterior_jets
    P hist hε hε₁ hd hdD hDge hJ hc hrec hforcing hquarter H₀ hinit hD₁ hscale hbound K Gb hGb
  refine ⟨δ, hδ, fun q ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := hfast 0 (q + 2)
  refine ⟨4 * C, mul_nonneg (by norm_num) hC, ?_⟩
  intro u hu r hr y θ B w U V hB hBwidth hBcut hy hU hV
  have hU₀ : 0 < U := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hU
  have hV₀ : 0 < V := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hV
  have hdiff : |U - V| ≤ C * ε u ^ (q + 2) := by
    simpa only [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] using
      hb u hu r hr y B θ hB hBwidth hBcut hy
  have hrecip : 1 / (U * V) ≤ 4 := by
    apply (div_le_iff₀ (mul_pos hU₀ hV₀)).2
    have h := mul_le_mul hU hV (by norm_num : (0 : ℝ) ≤ 1 / 2) hU₀.le
    linarith only [h]
  rw [show (B - 1 / U) - (B - 1 / V) = (U - V) * (1 / (U * V)) by
    field_simp [hU₀.ne', hV₀.ne']
    ring, abs_div, abs_mul, abs_of_nonneg (one_div_nonneg.mpr (mul_nonneg hU₀.le hV₀.le)),
    abs_of_nonneg (sq_nonneg (ε u))]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul hdiff hrecip (one_div_nonneg.mpr (mul_nonneg hU₀.le hV₀.le))
      (mul_nonneg hC (Real.rpow_nonneg (hε u).le _))) (sq_nonneg (ε u))).trans_eq ?_
  rw [Real.rpow_add (hε u), Real.rpow_two]
  field_simp [(hε u).ne']

end InwardSequenceStage

end NLW
