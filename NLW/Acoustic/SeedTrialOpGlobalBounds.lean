module

public import NLW.Acoustic.SeedTrialOpGlobal
public import NLW.Acoustic.SeedTrialOpTurnJet
import all NLW.Radial.JoinedRegularizationCompact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounds for the coefficients of the ball operator in the global frame

Proof of Lemma 6.2 in the ball. The coefficients in the global frame of the ball are polynomially
bounded with all derivatives of a fixed order in the hyperbolic chart recentered at each point with
`ρ ≤ ρ_+ + 1`, and they depend on the trial field in a Lipschitz way with polynomial constants. In
the chart the global frame differs from the frame of the chart by a rotation with bounded
derivatives.
-/

public section

set_option linter.concreteInstances false

open Filter Finset Set
open scoped BigOperators ContDiff Matrix RealInnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Slow" => Angles × Space

/-- The rotation between the frame of the chart recentered at `x` and the global frame. -/
@[expose] noncomputable def seedTrialOpTurnMatrix (b : OrthonormalBasis (Fin 3) ℝ Space)
    (x w : Space) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ⟪seedTrialOpTurn x w (b i), b j⟫

/-- The rotation is the matrix between two orthonormal bases, and it carries the jets in
the global frame to those in the chart. -/
private theorem exists_basis_turn (b : OrthonormalBasis (Fin 3) ℝ Space) (x w : Space) :
    ∃ e : OrthonormalBasis (Fin 3) ℝ Space, seedTrialOpBasisMatrix e b = seedTrialOpTurnMatrix b x w ∧
      ∀ i, interiorHyperbolicFrameMap (joinedHyperboloidBoost w (-x)) (e i) =
        fderiv ℝ (fun z => joinedHyperboloidBoost z (-x)) w (interiorHyperbolicFrameMap w (b i)) := by
  obtain ⟨e, he⟩ := exists_basis_boost b w (-x)
  refine ⟨e, ?_, he⟩
  have h (i : Fin 3) : e i = seedTrialOpTurn x w (b i) := by
    have h₁ := (he i).trans (interiorHyperbolicFrameMap_turn x w (b i)).symm
    have h₂ := interiorHyperbolicMetric_frameMap (joinedHyperboloidBoost w (-x))
      (e i - seedTrialOpTurn x w (b i)) (e i - seedTrialOpTurn x w (b i))
    rw [map_sub, h₁, sub_self, interiorHyperbolicMetric] at h₂
    simp only [inner_zero_right, mul_zero, zero_div, sub_zero] at h₂
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h₂.symm)
  exact Matrix.ext fun i j => by
    change ⟪e i, b j⟫ = ⟪seedTrialOpTurn x w (b i), b j⟫
    rw [h]

/-- The jets of the background and of a trial field in the chart recentered at `x` are the
rotated jets in the global frame at the image point. -/
theorem seedTrialOp_jets_turn {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hge : Function.Even g)
    {v : Slow → ℝ} (hv : ContDiff ℝ 1 v) (ε : ℝ) (Ω : Angles)
    (b : OrthonormalBasis (Fin 3) ℝ Space) (x : Space) (z : Slow) :
    (seedTrialOpTurnMatrix b x z.2)ᵀ * seedTrialOpTurnMatrix b x z.2 = 1 ∧
      acousticInteriorCartesianFirst b (seedTrialOpChartBase g x) (0, z.2) =
        seedTrialOpRotateFirst (seedTrialOpTurnMatrix b x z.2)
          (seedTrialOpBallBase g b (z.1, joinedHyperboloidBoost z.2 (-x))) ∧
      seedTrialOpChartFirst ε Ω b x v z = seedTrialOpRotateFirst (seedTrialOpTurnMatrix b x z.2)
        (seedTrialOpBallFirst ε Ω b v (z.1, joinedHyperboloidBoost z.2 (-x))) ∧
      acousticInteriorCartesianSecond b (seedTrialOpChartBase g x) (0, z.2) =
        seedTrialOpRotateSecond (seedTrialOpTurnMatrix b x z.2)
          (seedTrialOpBallHessian g b (z.1, joinedHyperboloidBoost z.2 (-x))) := by
  obtain ⟨e, hO, he⟩ := exists_basis_turn b x z.2
  have hG : ContDiff ℝ ∞ (fun q : ST => hyperboloidReferenceHeight g q.2) :=
    (contDiff_hyperboloidReferenceHeight hg hge).comp contDiff_snd
  have hV : ContDiff ℝ 1 (seedInputsOrbit ε Ω v z.1) :=
    hv.comp (((contDiff_fst.smul contDiff_const).add contDiff_const).prodMk contDiff_snd)
  have h₁ := acousticInteriorCartesianFirst_comp_boost (e := b) (e' := e) (c := -x)
    (z := ((0 : ℝ), z.2)) he (hG.differentiable (by simp) (0, joinedHyperboloidBoost z.2 (-x)))
  have h₂ := acousticInteriorCartesianFirst_comp_boost (e := b) (e' := e) (c := -x)
    (z := ((0 : ℝ), z.2)) he (hV.differentiable one_ne_zero (0, joinedHyperboloidBoost z.2 (-x)))
  have h₃ := acousticInteriorCartesianSecond_comp_boost (e := b) (e' := e) (c := -x)
    (z := ((0 : ℝ), z.2)) he (hG.contDiffAt.of_le (by simp))
  rw [acousticInteriorCartesianFirst_rotate e b, hO] at h₁ h₂
  rw [acousticInteriorCartesianSecond_rotate e b, hO] at h₃
  exact ⟨hO ▸ seedTrialOpBasisMatrix_transpose_mul e b, h₁, h₂, h₃⟩

/-- The operator at an image point in the global frame is the operator in the chart with
rotated test jets. -/
theorem seedTrialOperator_turn {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hge : Function.Even g)
    {v : Slow → ℝ} (hv : ContDiff ℝ 1 v) (α ε : ℝ) (Ω : Angles)
    (b : OrthonormalBasis (Fin 3) ℝ Space) (x : Space) (z : Slow) (q : SeedFirstJet 3)
    (K : SeedHessianJet 3) :
    seedTrialOperator α (α * ε / 2) (seedTrialOpBallBase g b (z.1, joinedHyperboloidBoost z.2 (-x)))
        (seedTrialOpBallFirst ε Ω b v (z.1, joinedHyperboloidBoost z.2 (-x))) q
        (seedTrialOpBallHessian g b (z.1, joinedHyperboloidBoost z.2 (-x))) K =
      seedTrialOperator α (α * ε / 2)
        (acousticInteriorCartesianFirst b (seedTrialOpChartBase g x) (0, z.2))
        (seedTrialOpChartFirst ε Ω b x v z)
        (seedTrialOpRotateFirst (seedTrialOpTurnMatrix b x z.2) q)
        (acousticInteriorCartesianSecond b (seedTrialOpChartBase g x) (0, z.2))
        (seedTrialOpRotateSecond (seedTrialOpTurnMatrix b x z.2) K) := by
  obtain ⟨hO, h₁, h₂, h₃⟩ := seedTrialOp_jets_turn hg hge hv ε Ω b x z
  rw [h₁, h₂, h₃]
  exact (seedTrialOperator_rotate hO α (α * ε / 2) _ _ q _ K).symm

section Rotated

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Rotated test jets with polynomially bounded entries. -/
theorem exists_seedTrialOpArg_rotate (m j k : ℕ) : ∃ N : ℕ, ∀ [SeedTrialOpWeight] {Λ : ℝ}
    {O : D → Matrix (Fin 3) (Fin 3) ℝ} {q : D → SeedFirstJet 3} {K : D → SeedHessianJet 3} {x : D},
    seedTrialOpThreshold m ≤ Λ → 3 ≤ Λ → (∀ a c, SeedTrialOpJet m (fun y => O y a c) x (Λ ^ j)) →
    SeedTrialOpArg m (Λ ^ k) q K x →
    SeedTrialOpArg m (Λ ^ N) (fun y => seedTrialOpRotateFirst (O y) (q y))
      (fun y => seedTrialOpRotateSecond (O y) (K y)) x := by
  refine ⟨(((j + k + 1 + 1) + j + 1) + 1) + (j + k + 1 + 1) + k, ?_⟩
  intro _ Λ O q K x ht h3 hO hK
  have h1 : 1 ≤ Λ := by linarith
  have h0 : 0 ≤ Λ := by linarith
  have hcard : (Fintype.card (Fin 3) : ℝ) ≤ Λ := by simpa using h3
  have hO' := fun a c => SeedTrialOpPair.same (hO a c) h0 (le_refl (0 : ℝ))
  have fin {i : ℕ} {f : D → ℝ} (hf : SeedTrialOpPair m Λ 0 i f f x)
      (hi : i ≤ (((j + k + 1 + 1) + j + 1) + 1) + (j + k + 1 + 1) + k) :
      SeedTrialOpJet m f x (Λ ^ ((((j + k + 1 + 1) + j + 1) + 1) + (j + k + 1 + 1) + k)) :=
    hf.left.mono (pow_le_pow_right₀ h1 hi)
  have hvec {f : D → Fin 3 → ℝ} (hf : ∀ c, SeedTrialOpJet m (fun y => f y c) x (Λ ^ k)) (a : Fin 3) :
      SeedTrialOpPair m Λ 0 (j + k + 1 + 1) (fun y => ∑ c, O y a c * f y c)
        (fun y => ∑ c, O y a c * f y c) x :=
    SeedTrialOpPair.sum (fun c => (hO' a c).mul (SeedTrialOpPair.same (hf c) h0 le_rfl) ht le_rfl)
      hcard h0 le_rfl
  have hmat (a c : Fin 3) := SeedTrialOpPair.sum (fun d =>
    (SeedTrialOpPair.sum (fun e => (hO' a e).mul (SeedTrialOpPair.same (hK.hess e d) h0 le_rfl)
      ht le_rfl) hcard h0 le_rfl).mul (hO' c d) ht le_rfl) hcard h0 le_rfl
  exact ⟨hK.time.mono (pow_le_pow_right₀ h1 (by omega)), fun a => fin (hvec hK.space a) (by omega),
    fun a c => fin (hmat a c) (by omega), fun a => fin (hvec hK.mixed a) (by omega),
    hK.second.mono (pow_le_pow_right₀ h1 (by omega))⟩

end Rotated

/-- The coefficients of the second and of the first order of the ball operator of `v`, at
the points of the chart recentered at `x`. -/
private theorem coeff_boost {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hge : Function.Even g)
    {v : Slow → ℝ} (hv : ContDiff ℝ 1 v) (α ε : ℝ) (Ω : Angles)
    (b : OrthonormalBasis (Fin 3) ℝ Space) (x : Space) :
    (∀ k l z, seedBoostField x (seedTrialOpBallCoeff₂ α ε Ω g b v k l) z =
      seedTrialOperator α (α * ε / 2)
        (acousticInteriorCartesianFirst b (seedTrialOpChartBase g x) (0, z.2))
        (seedTrialOpChartFirst ε Ω b x v z)
        (seedTrialOpRotateFirst (seedTrialOpTurnMatrix b x z.2) 0)
        (acousticInteriorCartesianSecond b (seedTrialOpChartBase g x) (0, z.2))
        (seedTrialOpRotateSecond (seedTrialOpTurnMatrix b x z.2) (seedTrialOpUnitSecond k l))) ∧
    ∀ k z, seedBoostField x (seedTrialOpBallCoeff₁ α ε Ω g b v k) z =
      seedTrialOperator α (α * ε / 2)
        (acousticInteriorCartesianFirst b (seedTrialOpChartBase g x) (0, z.2))
        (seedTrialOpChartFirst ε Ω b x v z)
        (seedTrialOpRotateFirst (seedTrialOpTurnMatrix b x z.2) (seedTrialOpUnitFirst k))
        (acousticInteriorCartesianSecond b (seedTrialOpChartBase g x) (0, z.2))
        (seedTrialOpRotateSecond (seedTrialOpTurnMatrix b x z.2) (seedTrialOpConnection
          (fun j => seedTrialOpCoordinate b j (joinedHyperboloidBoost z.2 (-x))) k)) :=
  ⟨fun _ _ z => seedTrialOperator_turn hg hge hv α ε Ω b x z _ _,
    fun _ z => seedTrialOperator_turn hg hge hv α ε Ω b x z _ _⟩

/-- The unit jets are bounded. -/
theorem seedTrialOpArg_unitSecond [SeedTrialOpWeight] {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] (m : ℕ) {Λ : ℝ}
    (hΛ : 1 ≤ Λ) (r : ℕ) (x : D) (k l : Option (Fin 3)) : SeedTrialOpArg m (Λ ^ r) (fun _ : D => 0)
      (fun _ => seedTrialOpUnitSecond k l) x := by
  have cst {c : ℝ} (hc : |c| ≤ 1) : SeedTrialOpJet m (fun _ : D => c) x (Λ ^ r) :=
    SeedTrialOpJet.const (hc.trans (one_le_pow₀ hΛ))
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  have h1 : |(1 : ℝ)| ≤ 1 := by simp
  have hs (i a : Fin 3) : |(Pi.single i (1 / 2) : Fin 3 → ℝ) a| ≤ 1 := by
    rw [Pi.single_apply]
    split_ifs
    · rw [abs_of_pos (by norm_num)]
      norm_num
    · exact h0
  refine ⟨cst h0, fun _ => cst h0, fun i j => cst ?_, fun i => cst ?_, cst ?_⟩ <;>
  rcases k with _ | k <;> rcases l with _ | l <;>
  first
  | exact h0
  | exact h1
  | exact hs _ _
  | (simp only [seedTrialOpUnitSecond]; split_ifs <;> first | exact h0 | exact h1)

/-- The test jets of the coefficients of first order are bounded. -/
theorem seedTrialOpArg_unitFirst [SeedTrialOpWeight] {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] (m : ℕ) {Λ : ℝ}
    (hΛ : 2 ≤ Λ) (r : ℕ) (x : D) {y : D → Fin 3 → ℝ}
    (hy : ∀ j, SeedTrialOpJet m (fun z => y z j) x (Λ ^ r)) (k : Option (Fin 3)) :
    SeedTrialOpArg m (Λ ^ (r + 1)) (fun _ : D => seedTrialOpUnitFirst k)
      (fun z => seedTrialOpConnection (y z) k) x := by
  have h1Λ : 1 ≤ Λ := by linarith
  have cst {c : ℝ} (s : ℕ) (hc : |c| ≤ 1) : SeedTrialOpJet m (fun _ : D => c) x (Λ ^ s) :=
    SeedTrialOpJet.const (hc.trans (one_le_pow₀ h1Λ))
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  have h1 : |(1 : ℝ)| ≤ 1 := by simp
  have hif (P : Prop) [Decidable P] (j : Fin 3) :
      SeedTrialOpJet m (fun z => if P then y z j else 0) x (Λ ^ r) := by
    split_ifs
    exacts [hy j, cst r h0]
  have hsum : Λ ^ r + Λ ^ r ≤ Λ ^ (r + 1) := by
    rw [pow_succ']
    nlinarith [pow_nonneg (by linarith : 0 ≤ Λ) r]
  cases k with
  | none => exact ⟨cst _ h1, fun _ => cst _ h0, fun _ _ => cst _ h0, fun _ => cst _ h0, cst _ h0⟩
  | some k =>
    refine ⟨cst _ h0, fun i => cst _ ?_, fun i j => ?_, fun _ => cst _ h0, cst _ h0⟩
    · simp only [seedTrialOpUnitFirst, Pi.single_apply]
      split_ifs <;> assumption
    · exact ((hif (i = j) k).sub (hif (i = k) j)).mono hsum

/-- Lemma 6.2: the coefficients of the ball operator in the global frame. There is an exponent `N`,
which depends only on `m`, such that for all small `ε`, every admissible exponent `p`, every point
with `ρ ≤ ρ_+ + 1`, every weight, and trial fields `v, w` whose first derivatives have derivatives
through order `m` at most one (times the weight) in the chart recentered at the point, the
derivatives of the coefficients through order `m` are at most `ε ^ (-N)` there, and those of the
difference of the coefficients for `v` and for `w` are at most `ε ^ (-N)` times the bound `η` for `v
- w`. -/
theorem exists_seedTrialOpBallCoeff_pair (m : ℕ) : ∃ N : ℕ, ∀ ℓ Ω₀ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      let α : ℝ := 2 / ((p : ℝ) - 1)
      let L := ε ^ 2 * ℓ
      ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → Function.Even g →
        (∀ x ≠ 0, HasDerivAt (deriv g) (radialField α x (deriv g x)) x) →
        ∀ (b : OrthonormalBasis (Fin 3) ℝ Space) (Ω : Angles), ‖Ω‖ ≤ Ω₀ →
        ∀ v w : Slow → ℝ, ContDiff ℝ (m + 1 : ℕ) v → ContDiff ℝ (m + 1 : ℕ) w →
        ∀ (θ : Angles) (x : Space), Real.arsinh ‖x‖ ≤ radialXi α L (radialCut ε) + 1 →
        ∀ [SeedTrialOpWeight], SeedTrialOpChartJets m 1 ε Ω b v θ x →
        SeedTrialOpChartJets m 1 ε Ω b w θ x →
        ∀ η : ℝ, SeedTrialOpChartJets m η ε Ω b (v - w) θ x →
        (∀ k l, SeedTrialOpPair m ε⁻¹ η N
          (seedBoostField x (seedTrialOpBallCoeff₂ α ε Ω g b v k l))
          (seedBoostField x (seedTrialOpBallCoeff₂ α ε Ω g b w k l)) (θ, 0)) ∧
        ∀ k, SeedTrialOpPair m ε⁻¹ η N
          (seedBoostField x (seedTrialOpBallCoeff₁ α ε Ω g b v k))
          (seedBoostField x (seedTrialOpBallCoeff₁ α ε Ω g b w k)) (θ, 0) := by
  obtain ⟨k₀, hsetup⟩ := exists_seedTrialOp_setup m
  obtain ⟨N₁, C₁, hturn⟩ := exists_seedTrialOpTurn_jet m
  obtain ⟨N₂, C₂, hcoord⟩ := exists_boost_div_time_jet m
  obtain ⟨N₃, hrot⟩ := exists_seedTrialOpArg_rotate (D := Slow) m N₁ (N₂ + 1)
  obtain ⟨N, hN⟩ := exists_seedTrialOperator_lipschitz (n := 3) (E := Slow) m (k₀ + N₃)
  refine ⟨N, fun ℓ Ω₀ hℓ => ?_⟩
  filter_upwards [hsetup (max C₁ C₂) ℓ Ω₀ hℓ] with ε hs₀
  intro p hp hround α L g hg hge hode b Ω hΩ v w hv hw θ x hx _ hv1 hw1 η hη
  obtain ⟨hbig, -, hs₁⟩ := hs₀ p hp hround
  obtain ⟨hs, hP, hF, hgv, hgw⟩ := hs₁ g hg hge hode b Ω hΩ v w hv hw θ x hx hv1 hw1 η hη
  have h1 : 1 ≤ ε⁻¹ := hs.one_le
  have h3 : 3 ≤ ε⁻¹ := by simpa using hs.card
  have hv' : ContDiff ℝ 1 v := hv.of_le (by exact_mod_cast Nat.le_add_left 1 m)
  have hw' : ContDiff ℝ 1 w := hw.of_le (by exact_mod_cast Nat.le_add_left 1 m)
  have hO (a c : Fin 3) : SeedTrialOpJet m (fun z : Slow => seedTrialOpTurnMatrix b x z.2 a c) (θ, 0)
      (ε⁻¹ ^ N₁) :=
    (hturn ε⁻¹ ((le_max_left _ _).trans hbig) x (b a) (b c) (b.norm_eq_one a).le
      (b.norm_eq_one c).le θ).weighted
  have hy (j : Fin 3) : SeedTrialOpJet m
      (fun z : Slow => seedTrialOpCoordinate b j (joinedHyperboloidBoost z.2 (-x))) (θ, 0)
      (ε⁻¹ ^ N₂) :=
    (hcoord ε⁻¹ ((le_max_right _ _).trans hbig) x (b j) (b.norm_eq_one j).le θ).weighted
  have key {q : Slow → SeedFirstJet 3} {K : Slow → SeedHessianJet 3} {F G : Slow → ℝ}
      (hq : SeedTrialOpArg m (ε⁻¹ ^ (N₂ + 1)) q K (θ, 0))
      (hf : ∀ z, F z = seedTrialOperator α (α * ε / 2)
        (acousticInteriorCartesianFirst b (seedTrialOpChartBase g x) (0, z.2))
        (seedTrialOpChartFirst ε Ω b x v z)
        (seedTrialOpRotateFirst (seedTrialOpTurnMatrix b x z.2) (q z))
        (acousticInteriorCartesianSecond b (seedTrialOpChartBase g x) (0, z.2))
        (seedTrialOpRotateSecond (seedTrialOpTurnMatrix b x z.2) (K z)))
      (hh : ∀ z, G z = seedTrialOperator α (α * ε / 2)
        (acousticInteriorCartesianFirst b (seedTrialOpChartBase g x) (0, z.2))
        (seedTrialOpChartFirst ε Ω b x w z)
        (seedTrialOpRotateFirst (seedTrialOpTurnMatrix b x z.2) (q z))
        (acousticInteriorCartesianSecond b (seedTrialOpChartBase g x) (0, z.2))
        (seedTrialOpRotateSecond (seedTrialOpTurnMatrix b x z.2) (K z))) :
      SeedTrialOpPair m ε⁻¹ η N F G (θ, 0) := by
    have hle : ε⁻¹ ^ N₃ ≤ ε⁻¹ ^ (k₀ + N₃) * 1 := by
      rw [mul_one]
      exact pow_le_pow_right₀ h1 (Nat.le_add_left _ _)
    have hA := hrot hs.threshold h3 hO hq
    have hA' : SeedTrialOpArg m (ε⁻¹ ^ (k₀ + N₃) * 1) _ _ ((θ, 0) : Slow) :=
      ⟨hA.time.mono hle, fun i => (hA.space i).mono hle, fun i j => (hA.hess i j).mono hle,
        fun i => (hA.mixed i).mono hle, hA.second.mono hle⟩
    have hP' := hP.mono h1 (Nat.le_add_right k₀ N₃)
    have hF' := hF.mono h1 hs.eta (Nat.le_add_right k₀ N₃)
    obtain ⟨hl, hd⟩ := hN hs hP' hF' hgv hgw one_pos hA'
    have hr := (hN hs hP' ⟨hF'.time.symm, fun i => (hF'.space i).symm⟩ hgw hgv one_pos hA').1
    rw [mul_one] at hl hr hd
    refine ⟨hl.congr (Eventually.of_forall hf), hr.congr (Eventually.of_forall hh),
      (hd.mono ?_).congr (Eventually.of_forall fun z => congrArg₂ (· - ·) (hf z) (hh z))⟩
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hs.eta hs.eps_le) (pow_nonneg hs.nonneg N)
  obtain ⟨hv₂, hv₁⟩ := coeff_boost hg hge hv' α ε Ω b x
  obtain ⟨hw₂, hw₁⟩ := coeff_boost hg hge hw' α ε Ω b x
  exact ⟨fun k l => key (seedTrialOpArg_unitSecond m h1 _ _ k l) (hv₂ k l) (hw₂ k l),
    fun k => key (seedTrialOpArg_unitFirst m hs.two_le _ _ hy k) (hv₁ k) (hw₁ k)⟩

end NLW
