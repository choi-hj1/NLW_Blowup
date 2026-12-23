module

public import NLW.Acoustic.SeedTrialOpField
public import NLW.Acoustic.SeedTrialOpCoefficients

/-! # The denominators of the trial operator in the ball

Proof of Lemma 6.2 in the ball. In the trial ball the two denominators stay above one half of their
values at the background, at every point of the ball and in every orthonormal frame. The jets of the
background and of a field at a point are defined here, and the change of the operator is written
with the coefficients of `SeedTrialOpCoefficients`.
-/

public section

open Filter Finset Set
open scoped BigOperators ContDiff Matrix Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Slow" => Angles × Space

/-- The denominators do not see a rotation of the frame. -/
theorem seedTrialOpGap_rotate {n : ℕ} {O : Matrix (Fin n) (Fin n) ℝ} (hO : Oᵀ * O = 1)
    {α c t : ℝ} {p v : SeedFirstJet n} (h : SeedTrialOpGap α c p v t) :
    SeedTrialOpGap α c (seedTrialOpRotateFirst O p) (seedTrialOpRotateFirst O v) t := by
  constructor
  · rw [seedJetSegment_rotate, seedSpacelike_rotate hO, seedSpacelike_rotate hO]
    exact h.space
  · rw [seedJetSegment_rotate]
    exact h.time

/-- The denominators in the recentered chart are those at the image point. -/
theorem seedTrialOpGap_comp_boost {α κ t : ℝ} (e b : OrthonormalBasis (Fin 3) ℝ Space)
    {g f : ST → ℝ} {c : Space} {z : ST}
    (hg : DifferentiableAt ℝ g (z.1, joinedHyperboloidBoost z.2 c))
    (hf : DifferentiableAt ℝ f (z.1, joinedHyperboloidBoost z.2 c)) :
    SeedTrialOpGap α κ
        (acousticInteriorCartesianFirst e (fun w => g (w.1, joinedHyperboloidBoost w.2 c)) z)
        (acousticInteriorCartesianFirst e (fun w => f (w.1, joinedHyperboloidBoost w.2 c)) z) t ↔
      SeedTrialOpGap α κ (acousticInteriorCartesianFirst b g (z.1, joinedHyperboloidBoost z.2 c))
        (acousticInteriorCartesianFirst b f (z.1, joinedHyperboloidBoost z.2 c)) t := by
  obtain ⟨e', he⟩ := exists_basis_boost e z.2 c
  rw [acousticInteriorCartesianFirst_comp_boost he hg,
    acousticInteriorCartesianFirst_comp_boost he hf]
  constructor
  · intro h
    rw [acousticInteriorCartesianFirst_rotate b e' g, acousticInteriorCartesianFirst_rotate b e' f]
    exact seedTrialOpGap_rotate (seedTrialOpBasisMatrix_transpose_mul b e') h
  · intro h
    rw [acousticInteriorCartesianFirst_rotate e' b g, acousticInteriorCartesianFirst_rotate e' b f]
    exact seedTrialOpGap_rotate (seedTrialOpBasisMatrix_transpose_mul e' b) h

/-- The first jet of the background at a point of the ball. -/
@[expose] noncomputable def seedTrialOpBallBase (g : ℝ → ℝ) (b : OrthonormalBasis (Fin 3) ℝ Space)
    (z : Slow) : SeedFirstJet 3 :=
  acousticInteriorCartesianFirst b (fun q : ST => hyperboloidReferenceHeight g q.2) (0, z.2)

/-- The covariant Hessian of the background at a point of the ball. -/
@[expose] noncomputable def seedTrialOpBallHessian (g : ℝ → ℝ)
    (b : OrthonormalBasis (Fin 3) ℝ Space) (z : Slow) : SeedHessianJet 3 :=
  acousticInteriorCartesianSecond b (fun q : ST => hyperboloidReferenceHeight g q.2) (0, z.2)

/-- The first jet of a field along the clock orbit at a point of the ball. -/
@[expose] noncomputable def seedTrialOpBallFirst (ε : ℝ) (Ω : Angles)
    (b : OrthonormalBasis (Fin 3) ℝ Space) (v : Slow → ℝ) (z : Slow) : SeedFirstJet 3 :=
  acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω v z.1) (0, z.2)

/-- The covariant second jet of a field along the clock orbit at a point of the ball. -/
@[expose] noncomputable def seedTrialOpBallSecond (ε : ℝ) (Ω : Angles)
    (b : OrthonormalBasis (Fin 3) ℝ Space) (v : Slow → ℝ) (z : Slow) : SeedHessianJet 3 :=
  acousticInteriorCartesianSecond b (seedInputsOrbit ε Ω v z.1) (0, z.2)

/-- The denominators on the trial segment of `v` are nondegenerate at `z`. -/
@[expose] def SeedTrialOpBallGap (α ε : ℝ) (Ω : Angles) (g : ℝ → ℝ)
    (b : OrthonormalBasis (Fin 3) ℝ Space) (v : Slow → ℝ) (z : Slow) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, SeedTrialOpGap α (α * ε / 2) (seedTrialOpBallBase g b z)
    (seedTrialOpBallFirst ε Ω b v z) t

/-- Proof of Lemma 6.2 in the ball: the change of the operator in the ball has the coefficients
`seedTrialOpDeltaSecond` and `seedTrialOpDeltaFirst` in the orthonormal frame, at every point where
the denominators are nondegenerate. -/
theorem seedInputsBallTrial_sub_zero {α ε : ℝ} {Ω : Angles} {g : ℝ → ℝ}
    {b : OrthonormalBasis (Fin 3) ℝ Space} {v : Slow → ℝ} {z : Slow}
    (hv : SeedTrialOpBallGap α ε Ω g b v z) (h0 : SeedTrialOpBallGap α ε Ω g b 0 z)
    (u : Slow → ℝ) :
    let P := seedTrialOpBallBase g b z
    let V := seedTrialOpBallFirst ε Ω b v z
    let q := seedTrialOpBallFirst ε Ω b u z
    let β := seedTrialOpDeltaFirst α (α * ε / 2) P V (seedTrialOpBallHessian g b z)
    seedInputsBallTrial α ε 0 Ω g b v u z - seedInputsBallTrial α ε 0 Ω g b 0 u z =
      seedContract (seedTrialOpBallSecond ε Ω b u z) (seedTrialOpDeltaSecond α (α * ε / 2) P V) +
        (q.1 * β.1 + ∑ i, q.2 i * β.2 i) := by
  have hz : seedTrialOpBallFirst ε Ω b (0 : Slow → ℝ) z = 0 := by
    have h : seedInputsOrbit ε Ω (0 : Slow → ℝ) z.1 = fun _ => 0 := rfl
    simp only [seedTrialOpBallFirst, acousticInteriorCartesianFirst, h, fderiv_fun_const,
      zero_apply]
    rfl
  intro P V q β
  rw [seedInputsBallTrial_zero, seedInputsBallTrial_zero]
  change seedTrialOperator α (α * ε / 2) P V q (seedTrialOpBallHessian g b z)
      (seedTrialOpBallSecond ε Ω b u z) - seedTrialOperator α (α * ε / 2) P
        (seedTrialOpBallFirst ε Ω b 0 z) q (seedTrialOpBallHessian g b z)
          (seedTrialOpBallSecond ε Ω b u z) = _
  rw [hz]
  refine seedTrialOperator_sub_zero hv (fun t ht => ?_) q _ _
  have h := h0 t ht
  rwa [hz] at h

/-- Proof of Lemma 6.2 in the ball: for all small `ε` and every admissible exponent, a trial field
whose first derivatives along the clock and the frame at a point with `ρ ≤ ρ_+ + 1` are at most one
there has nondegenerate denominators at the point. -/
theorem eventually_seedTrialOpBallGap (ℓ Ω₀ : ℝ) (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      let α : ℝ := 2 / ((p : ℝ) - 1)
      let L := ε ^ 2 * ℓ
      ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → Function.Even g →
        (∀ x ≠ 0, HasDerivAt (deriv g) (radialField α x (deriv g x)) x) →
        ∀ (b : OrthonormalBasis (Fin 3) ℝ Space) (Ω : Angles), ‖Ω‖ ≤ Ω₀ →
        ∀ v : Slow → ℝ, ContDiff ℝ 1 v →
        ∀ (θ : Angles) (x : Space), Real.arsinh ‖x‖ ≤ radialXi α L (radialCut ε) + 1 →
        SeedTrialOpChartJets 0 1 ε Ω b v θ x → SeedTrialOpBallGap α ε Ω g b v (θ, x) := by
  obtain ⟨k, hsetup⟩ := exists_seedTrialOp_setup 0
  filter_upwards [hsetup 0 ℓ Ω₀ hℓ] with ε hs₀
  intro p hp hround α L g hg hge hode b Ω hΩ v hv θ x hx hv1
  have hv' : ContDiff ℝ (0 + 1 : ℕ) v := by simpa using hv
  obtain ⟨-, -, -, hchart, -⟩ := (hs₀ p hp hround).2.2 g hg hge hode b Ω hΩ v v hv' hv' θ x hx
    hv1 hv1 0 (by rw [sub_self]; exact .zero 0 le_rfl ε Ω b θ x)
  have hG : ContDiff ℝ ∞ (fun q : ST => hyperboloidReferenceHeight g q.2) :=
    (contDiff_hyperboloidReferenceHeight hg hge).comp contDiff_snd
  have hO : ContDiff ℝ 1 (seedInputsOrbit ε Ω v θ) :=
    hv.comp (((contDiff_fst.smul contDiff_const).add contDiff_const).prodMk contDiff_snd)
  intro t ht
  have h8 := (seedTrialOpGap_comp_boost (t := t) (α := α) (κ := α * ε / 2) b b (c := -x)
    (z := ((0 : ℝ), (0 : Space))) (hG.differentiable (by simp) _)
      (hO.differentiable one_ne_zero _)).mp (hchart t ht)
  dsimp only at h8
  rwa [seedLocal_boost_pole] at h8

end NLW
