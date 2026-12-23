module

public import NLW.Acoustic.OuterChartRefTraces
public import NLW.Acoustic.OuterChartRefMass
public import NLW.Acoustic.OuterExactModelClose
public import NLW.Acoustic.OuterExactCaps
public import NLW.Acoustic.OuterSlowPoint
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.OuterSlowCoefEntry
import all NLW.Acoustic.FiniteNonlinearTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The scalars of the background in a cap

Section 6.3, for the proof of (6.9). The scalar functions which determine the matrices of the
outgoing system over a general graph are read from the background of a height and a potential in the
frame of a cap. They are expressed by the derivatives of the height along the section, in the
evolution parameter, the clock and the three rotations divided by `J`, and by the derivatives of the
potential at fixed height. The terms with derivatives of the speed of the graph cancel in the
reaction coefficient.
-/

public section

open Set Matrix
open scoped BigOperators ContDiff InnerProductSpace

namespace NLW

local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Angles" => ℝ × ℝ
local notation "Letter" => AcousticMixedLetter

/-- The derivative along the clock. -/
@[expose] noncomputable def outerChartRefClock (J : ℝ) (Ω : Angles) (f : Phys → ℝ) (z : Phys) : ℝ :=
  Ω.1 * dampingAmbientWord J f [some (.inl 0)] z + Ω.2 * dampingAmbientWord J f [some (.inl 1)] z

/-- The time coefficient in terms of the derivatives of the height `h` and the velocity `R`. -/
@[expose] noncomputable def outerChartRefTimeFun (ε J : ℝ) (Ω : Angles) (h R : Phys → ℝ) (z : Phys) : ℝ :=
  (R z)⁻¹ - h z + ε⁻¹ * outerChartRefClock J Ω h z -
    ε⁻¹ ^ 2 / 4 * ∑ j : Fin 3, dampingAmbientWord J h [some (.inr j)] z ^ 2

/-- The reaction coefficient in terms of the derivatives of the height `h`, the velocity `R` and its
derivative `R'` at fixed angles and direction. -/
@[expose] noncomputable def outerChartRefReactionFun (ε J : ℝ) (h R R' : Phys → ℝ) (z : Phys) : ℝ :=
  -dampingAmbientWord J h [none] z * (R' z * (R z)⁻¹ ^ 2 -
    ε⁻¹ ^ 2 / 4 * ∑ j : Fin 3, dampingAmbientWord J h [some (.inr j), some (.inr j)] z)

variable {ε J : ℝ} {Ω : Angles} {h : Phys → ℝ}

private theorem gen_clock (f : Phys → ℝ) (z : Phys) :
    fderiv ℝ f z (acousticPhysicalSectionGenerators J Ω z.2.2 1) = outerChartRefClock J Ω f z := by
  have h₁ : acousticPhysicalSectionGenerators J Ω z.2.2 1 =
      Ω.1 • dampingVelocity J (some (.inl 0)) z + Ω.2 • dampingVelocity J (some (.inl 1)) z := by
    change ((0, (Ω, 0)) : Phys) = Ω.1 • ((0, (tracePhaseVelocity 0, 0)) : Phys) +
      Ω.2 • ((0, (tracePhaseVelocity 1, 0)) : Phys)
    refine Prod.ext (by simp) (Prod.ext (Prod.ext ?_ ?_) (by simp))
    · simp [tracePhaseVelocity]
    · simp [tracePhaseVelocity]
  rw [h₁, map_add, map_smul, map_smul]
  rfl

private theorem gen_time (f : Phys → ℝ) (z : Phys) :
    fderiv ℝ f z (acousticPhysicalSectionGenerators J Ω z.2.2 0) = dampingAmbientWord J f [none] z := rfl

private theorem gen_rotation (f : Phys → ℝ) (z : Phys) (j : Fin 3) :
    fderiv ℝ f z (acousticPhysicalSectionGenerators J Ω z.2.2 j.succ.succ) =
      dampingAmbientWord J f [some (.inr j)] z := rfl

/-- The derivative of the height rate along a generator is the time derivative of the shear. -/
private theorem rate_symm (hh : ContDiff ℝ ∞ h) (z : Phys) (k : Fin 4) :
    fderiv ℝ (fun z ↦ fderiv ℝ h z (1, (0, 0), 0)) z (acousticPhysicalSectionGenerators J Ω z.2.2 k.succ) =
      fderiv ℝ (fun z ↦ acousticPhysicalSectionGradient J Ω h z k) z (1, (0, 0), 0) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ h) z :=
    ((hh.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) z
  have hsymm := (hh.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)
  have h₁ : fderiv ℝ (fun z ↦ fderiv ℝ h z (1, (0, 0), 0)) z
      (acousticPhysicalSectionGenerators J Ω z.2.2 k.succ) =
      fderiv ℝ (fderiv ℝ h) z (acousticPhysicalSectionGenerators J Ω z.2.2 k.succ) (1, (0, 0), 0) := by
    rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const _ z)).fderiv]
    simp
  have hg : DifferentiableAt ℝ (fun z : Phys ↦ acousticPhysicalSectionGenerators J Ω z.2.2 k.succ) z :=
    (contDiff_acousticPhysicalSectionGenerators J Ω k.succ).contDiffAt.differentiableAt (by simp)
  have h₂ : fderiv ℝ (fun z ↦ acousticPhysicalSectionGradient J Ω h z k) z (1, (0, 0), 0) =
      fderiv ℝ (fderiv ℝ h) z (1, (0, 0), 0) (acousticPhysicalSectionGenerators J Ω z.2.2 k.succ) := by
    change fderiv ℝ (fun z ↦ fderiv ℝ h z (acousticPhysicalSectionGenerators J Ω z.2.2 k.succ)) z _ = _
    rw [(hd.hasFDerivAt.clm_apply hg.hasFDerivAt).fderiv]
    have h₃ : fderiv ℝ (fun z : Phys ↦ acousticPhysicalSectionGenerators J Ω z.2.2 k.succ) z (1, (0, 0), 0) = 0 := by
      have h₄ : HasDerivAt (fun s : ℝ ↦ z + s • ((1, (0, 0), 0) : Phys)) ((1, (0, 0), 0) : Phys) 0 := by
        have := ((hasDerivAt_id' (0 : ℝ)).smul_const ((1, (0, 0), 0) : Phys)).const_add z
        rwa [one_smul] at this
      have h₅ : HasFDerivAt (fun z : Phys ↦ acousticPhysicalSectionGenerators J Ω z.2.2 k.succ)
          (fderiv ℝ (fun z : Phys ↦ acousticPhysicalSectionGenerators J Ω z.2.2 k.succ) z)
            (z + (0 : ℝ) • ((1, (0, 0), 0) : Phys)) := by
        rw [zero_smul, add_zero]
        exact hg.hasFDerivAt
      have h₆ := h₅.comp_hasDerivAt (0 : ℝ) h₄
      have h₇ : ((fun z : Phys ↦ acousticPhysicalSectionGenerators J Ω z.2.2 k.succ) ∘
          fun s : ℝ ↦ z + s • ((1, (0, 0), 0) : Phys)) = fun _ ↦ acousticPhysicalSectionGenerators J Ω z.2.2 k.succ := by
        funext s
        have h₈ : (z + s • ((1, (0, 0), 0) : Phys)).2.2 = z.2.2 := by
          change z.2.2 + s • (0 : Space) = _
          rw [smul_zero, add_zero]
        simp only [Function.comp_apply, h₈]
      rw [h₇] at h₆
      exact h₆.unique (hasDerivAt_const _ _)
    simp [h₃]
  rw [h₁, h₂]
  exact hsymm _ _

/-- The velocity read from the profile `G` on the graph. -/
@[expose] noncomputable def outerChartRefVelocity (J : ℝ) (h G : Phys → ℝ) (z : Phys) : ℝ :=
  2 * dampingAmbientWord J G [none] (h z, z.2)

/-- The derivative of the velocity at fixed angles and direction, on the graph. -/
@[expose] noncomputable def outerChartRefVelocity' (J : ℝ) (h G : Phys → ℝ) (z : Phys) : ℝ :=
  2 * dampingAmbientWord J G [none, none] (h z, z.2)

variable {G : Phys → ℝ}

private theorem profile_radial (pole : UnitSphere) (y : Space) (q : Phys) :
    acousticPhysicalProfileDifferential ε J Ω G q (acousticCapPhysicalDirections pole y 0) =
      dampingAmbientWord J G [none] q := by
  change fderiv ℝ G q (acousticPhysicalProfileDirections ε J Ω ((1, 0), 0)) = fderiv ℝ G q (1, 0)
  refine congrArg _ (Prod.ext rfl (Prod.ext ?_ ?_))
  · change (0 : ℝ) • (ε⁻¹ • Ω) = 0
    exact zero_smul ℝ _
  · change (ε * J)⁻¹ • (0 : Space) = 0
    exact smul_zero _

private theorem profile_radial₂ (hG : ContDiff ℝ ∞ G) (pole : UnitSphere) (y : Space) (q : Phys) :
    acousticPhysicalProfileHessian ε J Ω G q (acousticCapPhysicalDirections pole y 0)
      (acousticCapPhysicalDirections pole y 0) = dampingAmbientWord J G [none, none] q := by
  have hv : acousticPhysicalProfileDirections ε J Ω ((1, 0), 0) = ((1, 0) : Phys) := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · change (0 : ℝ) • (ε⁻¹ • Ω) = 0
      exact zero_smul ℝ _
    · change (ε * J)⁻¹ • (0 : Space) = 0
      exact smul_zero _
  have hd : DifferentiableAt ℝ (fderiv ℝ G) q :=
    ((hG.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) q
  have h₁ : dampingAmbientWord J G [none, none] q = fderiv ℝ (fderiv ℝ G) q (1, 0) (1, 0) := by
    change fderiv ℝ (fun z ↦ fderiv ℝ G z (1, 0)) q (1, 0) = _
    rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const _ q)).fderiv]
    simp
  rw [h₁]
  change fderiv ℝ (fderiv ℝ G) q (acousticPhysicalProfileDirections ε J Ω ((1, 0), 0))
    (acousticPhysicalProfileDirections ε J Ω ((1, 0), 0)) - (_ * _) * ⟪(0 : Space), (0 : Space)⟫_ℝ = _
  rw [hv, inner_zero_right, mul_zero, sub_zero]

/-- The velocity entry of the background. -/
theorem outerChartRef_capBackground_velocity (pole : UnitSphere) (y : Space) (z : Phys) :
    (acousticCapBackground pole y (acousticPhysicalTensorBackground .outgoing ε J Ω h G z)).2.1.1.1 =
      outerChartRefVelocity J h G z := by
  change 2 * acousticPhysicalProfileDifferential ε J Ω G (h z, z.2) (acousticCapPhysicalDirections pole y 0) = _
  rw [profile_radial]
  rfl

private theorem kernel_shear (J : ℝ) (h : Phys → ℝ) (z : Phys) :
    ∑ j : Fin 3, shiftedRotationKernel z.2.2 j * acousticPhysicalSectionGradient J Ω h z j.succ = 0 := by
  have h₁ := congrArg (fderiv ℝ h z) (outerChartRef_kernel_generators J Ω z.2.2)
  rw [map_sum, map_zero] at h₁
  refine Eq.trans (Finset.sum_congr rfl fun l _ ↦ ?_) h₁
  rw [map_smul]
  rfl

/-- The projection of the slopes to the frame. -/
private theorem slope_sums (pole y : UnitSphere) {r : ℝ} (hy : (y : Space) ∈ acousticSphericalCap pole r)
    {a : Fin 3 → ℝ} (ha : ∑ j, shiftedRotationKernel (y : Space) j * a j = 0) :
    (∀ j, ∑ i, acousticCapRotationCoordinates pole (y : Space) i j *
      ∑ k, acousticCapRotationCoordinates pole (y : Space) i k * a k = a j) ∧
    (∑ k, acousticCapRotationCoordinates pole (y : Space) 0 k * a k) ^ 2 +
      (∑ k, acousticCapRotationCoordinates pole (y : Space) 1 k * a k) ^ 2 = ∑ j, a j ^ 2 := by
  have hG := outerChartRef_frame_gram pole y hy
  change ∀ j l : Fin 3, ∑ k : Fin 2, acousticCapRotationCoordinates pole (y : Space) k j *
    acousticCapRotationCoordinates pole (y : Space) k l = _ at hG
  set X := acousticCapRotationCoordinates pole (y : Space)
  set n := shiftedRotationKernel (y : Space)
  have h₁ (j : Fin 3) : ∑ i, X i j * ∑ k, X i k * a k = a j := by
    have h₂ : ∑ i, X i j * ∑ k, X i k * a k = ∑ k, (∑ i, X i j * X i k) * a k := by
      simp only [Fin.sum_univ_two, Fin.sum_univ_three]
      ring
    have h₃ : ∑ k, (∑ i, X i j * X i k) * a k = ∑ k, (if j = k then 1 else 0) * a k - n j * ∑ k, n k * a k := by
      simp only [hG, Fin.sum_univ_three]
      ring
    rw [h₂, h₃, ha]
    simp
  refine ⟨h₁, ?_⟩
  have h₂ : (∑ k, X 0 k * a k) ^ 2 + (∑ k, X 1 k * a k) ^ 2 = ∑ j, a j * ∑ i, X i j * ∑ k, X i k * a k := by
    simp only [Fin.sum_univ_two, Fin.sum_univ_three]
    ring
  rw [h₂]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [h₁, sq]

/-- The terms with derivatives of the speed of the graph cancel in the reaction coefficient. Here
`P` is the rate of the height, `K`, `C` the shears and the other letters are derivatives. -/
private theorem reaction_algebra {ε P : ℝ} (hε : ε ≠ 0) (hP : P ≠ 0) (κ ρ H P₀ C C₀ : ℝ)
    (K K₀ KK : Fin 3 → ℝ) (tr : ℝ)
    (htr : tr = 2 * (κ - ρ) * (P⁻¹ * (-P₀ / P ^ 2)) +
        (-(ε⁻¹ * (P⁻¹ * (P⁻¹ * C₀ + C * (-P₀ / P ^ 2)))) + (-(ε⁻¹ * (P⁻¹ * C * (-P₀ / P ^ 2))) +
          ε⁻¹ * (-C₀ / P ^ 2))) -
          ε⁻¹ ^ 2 / 2 * ∑ j : Fin 3, ((P⁻¹ * KK j + K j * (-K₀ j / P ^ 2)) -
            P⁻¹ * K j * (P⁻¹ * K₀ j + K j * (-P₀ / P ^ 2)))) :
    outerChartRefReaction ε (-P) (ρ - κ + ε⁻¹ * C - ε⁻¹ ^ 2 / 4 * ∑ j, K j ^ 2) (-P₀ / (2 * ε))
      (H * ρ ^ 2) tr K (Fin.cases (-C₀ / (2 * ε)) fun j ↦ -K₀ j / (2 * ε)) =
        -P * (H * ρ ^ 2 - ε⁻¹ ^ 2 / 4 * ∑ j, KK j) := by
  have hT : ∑ i : Fin 4, outerChartRefTransport ε (-P) K i *
      Fin.cases (motive := fun _ ↦ ℝ) (-C₀ / (2 * ε)) (fun j ↦ -K₀ j / (2 * ε)) i =
        -P * ε⁻¹ * (-C₀ / (2 * ε)) + ∑ j : Fin 3, -(-P * K j) / (2 * ε ^ 2) * (-K₀ j / (2 * ε)) := by
    rw [Fin.sum_univ_succ]
    rfl
  rw [htr, outerChartRefReaction, hT]
  simp only [Fin.sum_univ_three]
  field_simp
  ring

/-- Section 6.3, for the proof of (6.9): the geometry and the scalars of the background of a height
`h` with nonzero rate and a potential `G` with nonzero velocity, in the frame of a cap. -/
theorem outerChartRef_capBackground (hε : ε ≠ 0) (hh : ContDiff ℝ ∞ h) (hG : ContDiff ℝ ∞ G)
    (hrate : ∀ x, fderiv ℝ h x (1, (0, 0), 0) ≠ 0) (pole y : UnitSphere) {r : ℝ}
    (hy : (y : Space) ∈ acousticSphericalCap pole r) (t : ℝ) (θ : Angles)
    (hR : outerChartRefVelocity J h G (t, θ, (y : Space)) ≠ 0) :
    let z : Phys := (t, θ, (y : Space))
    let b := acousticCapBackground pole y (acousticPhysicalTensorBackground .outgoing ε J Ω h G z)
    OuterChartRefGeometry b ∧ b.1.1.1.1 = -dampingAmbientWord J h [none] z ∧
      b.2.1.1.1 = outerChartRefVelocity J h G z ∧
      (∀ j, outerChartRefSlopeOf b j = dampingAmbientWord J h [some (.inr j)] z) ∧
      outerChartRefTimeOf ε b = outerChartRefTimeFun ε J Ω h (outerChartRefVelocity J h G) z ∧
      outerChartRefReactionOf ε b = outerChartRefReactionFun ε J h (outerChartRefVelocity J h G)
        (outerChartRefVelocity' J h G) z ∧
      b.1.2.1.1 0 = -(outerChartRefClock J Ω (dampingAmbientWord J h [none]) z) / (2 * ε) ∧
      (∀ j : Fin 3, b.1.2.1.1 j.succ = -(dampingAmbientWord J h [some (.inr j), none] z) / (2 * ε)) ∧
      ∀ L, outerChartRefResidualOf L b = outerExactModel (ε * J) L (ε⁻¹ • Ω) G (h z, z.2) := by
  intro z b
  let P : Phys → ℝ := fun z ↦ fderiv ℝ h z (1, (0, 0), 0)
  let sh : Phys → Fin 4 → ℝ := acousticPhysicalSectionGradient J Ω h
  have hP : ContDiff ℝ ∞ P := (hh.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hsh : ContDiff ℝ ∞ sh := contDiff_acousticPhysicalSectionGradient J Ω hh
  have hP₀ : P z ≠ 0 := hrate z
  have hd₁ : b.1.1.1.1 = -P z := rfl
  have hR₁ : b.2.1.1.1 = outerChartRefVelocity J h G z := by
    change 2 * acousticPhysicalProfileDifferential ε J Ω G (h z, z.2) (acousticCapPhysicalDirections pole y 0) = _
    rw [profile_radial]
    rfl
  have hH : b.2.1.2 0 = outerChartRefVelocity' J h G z := by
    change 2 * acousticPhysicalProfileHessian ε J Ω G (h z, z.2) (acousticCapPhysicalDirections pole y 0)
      (acousticCapPhysicalDirections pole y 0) = _
    rw [profile_radial₂ hG]
    rfl
  have hker : ∑ j : Fin 3, shiftedRotationKernel (y : Space) j * sh z j.succ = 0 := kernel_shear J h z
  obtain ⟨hs₁, hs₂⟩ := slope_sums pole y hy hker
  have hslope (j : Fin 3) : outerChartRefSlopeOf b j = sh z j.succ := hs₁ j
  have htime : outerChartRefTimeOf ε b = outerChartRefTimeFun ε J Ω h (outerChartRefVelocity J h G) z := by
    change outerChartRefTime ε (h z) b.2.1.1.1 (acousticCapRotationCoordinates pole y) (sh z) = _
    rw [hR₁, outerChartRefTime, outerChartRefTimeFun]
    have h₁ : sh z 0 = outerChartRefClock J Ω h z := gen_clock h z
    have h₂ : ∑ j : Fin 3, sh z j.succ ^ 2 = ∑ j : Fin 3, dampingAmbientWord J h [some (.inr j)] z ^ 2 := rfl
    rw [← h₂, ← hs₂, ← h₁]
    ring
  have hne (z : Phys) : acousticPhysicalHeightSpeed .outgoing ε h z ≠ 0 := neg_ne_zero.mpr (hrate z)
  have hsp : ContDiff ℝ ∞ (acousticPhysicalHeightSpeed .outgoing ε h) := hP.neg
  obtain ⟨htr, htr₀⟩ := outerChartRef_trace_connection (ε := ε) (J := J) (Ω := Ω) hsp hsh hne pole y hy t θ
    hker (h z) b.2.1.1.1
  have hPd : DifferentiableAt ℝ P z := hP.contDiffAt.differentiableAt (by simp)
  have hb (w : Phys) : fderiv ℝ (fun z ↦ FiniteGraphNormalization.outgoing.b ε
      (acousticPhysicalHeightSpeed .outgoing ε h z)) z w = -fderiv ℝ P z w / (2 * ε) := by
    have e : (fun z ↦ FiniteGraphNormalization.outgoing.b ε (acousticPhysicalHeightSpeed .outgoing ε h z)) =
        fun z ↦ -(2 * ε)⁻¹ * P z := funext fun z ↦ by
      change -P z / (2 * ε) = _
      ring
    rw [e, fderiv_const_mul hPd]
    change -(2 * ε)⁻¹ * fderiv ℝ P z w = _
    ring
  refine ⟨⟨neg_ne_zero.mpr hP₀, hR₁ ▸ hR, outerSlowFrame_capBackground pole y hy _, htr⟩, hd₁, hR₁, hslope,
    htime, ?_, ?_⟩
  swap
  · refine ⟨?_, fun j ↦ hb _, fun L ↦ ?_⟩
    · exact (hb _).trans (congrArg (fun a ↦ -a / (2 * ε)) (gen_clock P z))
    · rw [← outerSlowModelEntry_eq_outerExactModel L Ω θ y pole hy .outgoing (hG.contDiffAt.of_le (by simp))]
      change _ = outerSlowModelEntry L b
      simp only [outerChartRefResidualOf, outerSlowModelEntry, outerSlowTimeEntry]
      ring
  -- The reaction.
  have hshd (k : Fin 4) : DifferentiableAt ℝ (fun z ↦ sh z k) z :=
    (contDiff_pi.mp hsh k).contDiffAt.differentiableAt (by simp)
  have hinv : HasFDerivAt (fun z ↦ (P z)⁻¹) (-(P z ^ 2)⁻¹ • fderiv ℝ P z) z :=
    (hasDerivAt_inv hP₀).comp_hasFDerivAt z hPd.hasFDerivAt
  have hr (w : Phys) : fderiv ℝ (fun z ↦ (-acousticPhysicalHeightSpeed .outgoing ε h z)⁻¹) z w =
      -fderiv ℝ P z w / P z ^ 2 := by
    have e : (fun z ↦ (-acousticPhysicalHeightSpeed .outgoing ε h z)⁻¹) = fun z ↦ (P z)⁻¹ :=
      funext fun z ↦ congrArg (·⁻¹) (neg_neg (P z))
    rw [e, hinv.fderiv]
    simp [div_eq_mul_inv, mul_comm]
  have hS (k : Fin 4) (w : Phys) : fderiv ℝ (fun z ↦ (-acousticPhysicalHeightSpeed .outgoing ε h z)⁻¹ *
      sh z k) z w = (P z)⁻¹ * fderiv ℝ (fun z ↦ sh z k) z w + sh z k * (-fderiv ℝ P z w / P z ^ 2) := by
    have e : (fun z ↦ (-acousticPhysicalHeightSpeed .outgoing ε h z)⁻¹ * sh z k) = fun z ↦ (P z)⁻¹ * sh z k :=
      funext fun z ↦ congrArg (·⁻¹ * sh z k) (neg_neg (P z))
    have h₁ := (hinv.mul (hshd k).hasFDerivAt).fderiv
    have h₂ : fderiv ℝ (fun z ↦ (P z)⁻¹) z w = -fderiv ℝ P z w / P z ^ 2 := by
      rw [hinv.fderiv]
      simp [div_eq_mul_inv, mul_comm]
    rw [hinv.fderiv] at h₂
    rw [e]
    refine (congrArg (fun T : Phys →L[ℝ] ℝ ↦ T w) h₁).trans ?_
    rw [add_apply, smul_apply, smul_apply, h₂, smul_eq_mul, smul_eq_mul]
  have hsym (k : Fin 4) : fderiv ℝ P z (acousticPhysicalSectionGenerators J Ω (y : Space) k.succ) =
      fderiv ℝ (fun z ↦ sh z k) z (1, (0, 0), 0) := rate_symm hh z k
  change outerChartRefReaction ε (-P z) (outerChartRefTimeOf ε b) (fderiv ℝ (fun z ↦
    FiniteGraphNormalization.outgoing.b ε (acousticPhysicalHeightSpeed .outgoing ε h z)) z (1, (0, 0), 0))
      (b.2.1.2 0 / b.2.1.1.1 ^ 2) _ (outerChartRefSlopeOf b) (fun k ↦ fderiv ℝ (fun z ↦
        FiniteGraphNormalization.outgoing.b ε (acousticPhysicalHeightSpeed .outgoing ε h z)) z
          (acousticPhysicalSectionGenerators J Ω (y : Space) k.succ)) = _
  have key := reaction_algebra hε hP₀ (h z) (outerChartRefVelocity J h G z)⁻¹
    (outerChartRefVelocity' J h G z) (fderiv ℝ P z (1, (0, 0), 0)) (sh z 0)
    (fderiv ℝ (fun z ↦ sh z 0) z (1, (0, 0), 0)) (fun j ↦ sh z j.succ)
    (fun j ↦ fderiv ℝ (fun z ↦ sh z j.succ) z (1, (0, 0), 0))
    (fun j ↦ fderiv ℝ (fun z ↦ sh z j.succ) z (acousticPhysicalSectionGenerators J Ω (y : Space) j.succ.succ))
    (outerChartRefTrace (h z) b.2.1.1.1 b.1.2.2.1 0) (by
      refine htr₀.trans ?_
      have h₀ : acousticPhysicalSectionGenerators J Ω (y : Space) 0 = (1, (0, 0), 0) := rfl
      have h₁ : (1 : Fin 5) = (0 : Fin 4).succ := rfl
      simp only [hr, hS, h₀, h₁, hsym, hR₁, one_div,
        show -acousticPhysicalHeightSpeed .outgoing ε h z = P z from neg_neg _,
        show ((t, θ, (y : Space)) : Phys) = z from rfl])
  have hYb : (fun k ↦ fderiv ℝ (fun z ↦ FiniteGraphNormalization.outgoing.b ε
      (acousticPhysicalHeightSpeed .outgoing ε h z)) z (acousticPhysicalSectionGenerators J Ω (y : Space) k.succ)) =
      Fin.cases (-fderiv ℝ (fun z ↦ sh z 0) z (1, (0, 0), 0) / (2 * ε))
        (fun j ↦ -fderiv ℝ (fun z ↦ sh z j.succ) z (1, (0, 0), 0) / (2 * ε)) := by
    funext k
    rw [hb, hsym]
    exact Fin.cases rfl (fun j ↦ rfl) k
  rw [hYb, hb, htime, hH, hR₁, show outerChartRefSlopeOf b = fun j ↦ sh z j.succ from funext hslope]
  have h₁ : sh z 0 = outerChartRefClock J Ω h z := gen_clock h z
  have h₂ : outerChartRefTimeFun ε J Ω h (outerChartRefVelocity J h G) z =
      (outerChartRefVelocity J h G z)⁻¹ - h z + ε⁻¹ * sh z 0 - ε⁻¹ ^ 2 / 4 * ∑ j : Fin 3, sh z j.succ ^ 2 := by
    rw [h₁]
    rfl
  have h₃ : outerChartRefVelocity' J h G z / outerChartRefVelocity J h G z ^ 2 =
      outerChartRefVelocity' J h G z * (outerChartRefVelocity J h G z)⁻¹ ^ 2 := by
    rw [div_eq_mul_inv, inv_pow]
  rw [h₂, h₃]
  rw [hR₁] at key
  exact key

end NLW
