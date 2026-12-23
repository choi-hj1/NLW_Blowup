module

public import NLW.Acoustic.SeedLinearizedGlobal
public import NLW.Acoustic.SeedTrialOpSetup
import NLW.Acoustic.SeedTrialOpGlobalBounds
import NLW.Acoustic.SeedTrialOpTurnJet
import NLW.Acoustic.SeedCartesianAxisEquation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Bounds of the coefficients of the true linearization on the ball

Section 6.5. Let the first and the covariant second derivatives of `v` have derivatives through
order `m` at most one in the chart recentered at a point of the ball `ξ ≤ ρ_+ + 1`. Then the
coefficients of the linearization at `g_b + (α ε / 2) v` in the frame `∂_τ, E_1, E_2, E_3`, and
those of its damping term, have derivatives through order `m` in this chart which are at most a
fixed power of `ε⁻¹`, and they depend on `v` with a polynomial Lipschitz constant.
-/

public section

open Filter Finset Set
open scoped BigOperators ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Slow" => Angles × Space

private theorem cast_le_infty (n : ℕ) : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top

/-- The second jets in the chart are linear in the field. -/
private theorem chartSecond_sub {v w : Slow → ℝ} (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w) (ε : ℝ)
    (Ω : Angles) (b : OrthonormalBasis (Fin 3) ℝ Space) (x : Space) (z : Slow) :
    seedTrialOpChartSecond ε Ω b x (v - w) z =
      seedTrialOpChartSecond ε Ω b x v z - seedTrialOpChartSecond ε Ω b x w z := by
  have ho {f : Slow → ℝ} (hf : ContDiff ℝ 2 f) :
      ContDiffAt ℝ 2 (seedInputsOrbit ε Ω (seedBoostField x f) z.1) ((0 : ℝ), z.2) :=
    ((contDiff_seedBoostField x (cast_le_infty 2) hf).comp
      (((contDiff_fst.smul contDiff_const).add contDiff_const).prodMk contDiff_snd)).contDiffAt
  have h := acousticInteriorCartesianSecond_seed_add b (ho hv) (ho hw) (-1)
  have he : (fun q : ST => seedInputsOrbit ε Ω (seedBoostField x v) z.1 q +
      -1 * seedInputsOrbit ε Ω (seedBoostField x w) z.1 q) =
        seedInputsOrbit ε Ω (seedBoostField x (v - w)) z.1 := funext fun q => by
    change _ + -1 * _ = v _ - w _
    rw [neg_one_mul, ← sub_eq_add_neg]
    rfl
  rw [he, neg_one_smul, ← sub_eq_add_neg] at h
  exact h

/-- The derivatives through order `m` of the first and of the covariant second jets of a field in the
chart recentered at `x` are at most `η` at `θ`. -/
structure SeedLinearizedChartJets (m : ℕ) (η ε : ℝ) (Ω : Angles) (b : OrthonormalBasis (Fin 3) ℝ Space)
    (v : Slow → ℝ) (θ : Angles) (x : Space) : Prop where
  first : SeedTrialOpChartJets m η ε Ω b v θ x
  second : SeedLinearizedSecond m η (seedTrialOpChartSecond ε Ω b x v) ((θ, 0) : Slow)

/-- Section 6.5: the coefficients of the linearization at `g_b + (α ε / 2) v` in the global frame of
the ball. The exponent `N` depends only on `m`. For all small `ε`, every admissible exponent `p`,
every point with `ξ ≤ ρ_+ + 1`, and fields `v, w` whose first and second jets have derivatives
through order `m` at most one in the chart recentered at the point, the derivatives of the
coefficients through order `m` are at most `ε ^ (-N)` there, and those of the differences are at
most `ε ^ (-N) η`, where `η > 0` bounds the same derivatives of the jets of `v - w`. The same holds
for the variation of the damping term. -/
theorem exists_seedLinearizedBall_pair (m : ℕ) : ∃ N : ℕ, ∀ ℓ Ω₀ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      let α : ℝ := 2 / ((p : ℝ) - 1)
      let L := ε ^ 2 * ℓ
      ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → Function.Even g →
        (∀ x ≠ 0, HasDerivAt (deriv g) (radialField α x (deriv g x)) x) →
        ∀ (b : OrthonormalBasis (Fin 3) ℝ Space) (Ω : Angles), ‖Ω‖ ≤ Ω₀ →
        ∀ v w : Slow → ℝ, ContDiff ℝ (m + 2 : ℕ) v → ContDiff ℝ (m + 2 : ℕ) w →
        ∀ (θ : Angles) (x : Space), Real.arsinh ‖x‖ ≤ radialXi α L (radialCut ε) + 1 →
        SeedLinearizedChartJets m 1 ε Ω b v θ x → SeedLinearizedChartJets m 1 ε Ω b w θ x →
        ∀ η : ℝ, 0 < η → SeedLinearizedChartJets m η ε Ω b (v - w) θ x →
        (∀ k l, SeedTrialOpPair m ε⁻¹ η N (seedBoostField x (seedLinearizedBall₂ α ε Ω g b v k l))
          (seedBoostField x (seedLinearizedBall₂ α ε Ω g b w k l)) (θ, 0)) ∧
        (∀ k, SeedTrialOpPair m ε⁻¹ η N (seedBoostField x (seedLinearizedBall₁ α ε Ω g b v k))
          (seedBoostField x (seedLinearizedBall₁ α ε Ω g b w k)) (θ, 0)) ∧
        ∀ k, SeedTrialOpPair m ε⁻¹ η N (seedBoostField x (seedLinearizedBallD α ε Ω g b v k))
          (seedBoostField x (seedLinearizedBallD α ε Ω g b w k)) (θ, 0) := by
  obtain ⟨k₀, hsetup⟩ := exists_seedTrialOp_setup m
  obtain ⟨N₁, C₁, hturn⟩ := exists_seedTrialOpTurn_jet m
  obtain ⟨N₂, C₂, hcoord⟩ := exists_boost_div_time_jet m
  obtain ⟨N₃, hrot⟩ := exists_seedTrialOpArg_rotate (D := Slow) m N₁ (N₂ + 1)
  obtain ⟨N₄, hN₄⟩ := exists_seedLinearizedValue_pair (n := 3) (D := Slow) m (k₀ + N₃ + 5)
  obtain ⟨N₅, hN₅⟩ := exists_seedTrialOp_chirp_pair (n := 3) (D := Slow) m (k₀ + N₃ + 5)
  refine ⟨N₄ + N₅, fun ℓ Ω₀ hℓ => ?_⟩
  filter_upwards [hsetup (max C₁ C₂) ℓ Ω₀ hℓ] with ε hs₀
  intro p hp hround α L g hg hge hode b Ω hΩ v w hv hw θ x hx hv1 hw1 η hη hvw
  obtain ⟨hbig, -, hs₁⟩ := hs₀ p hp hround
  have hle₁ : m + 1 ≤ m + 2 := Nat.le_succ _
  have hv₁ : ContDiff ℝ (m + 1 : ℕ) v := hv.of_le (by exact_mod_cast hle₁)
  have hw₁ : ContDiff ℝ (m + 1 : ℕ) w := hw.of_le (by exact_mod_cast hle₁)
  have hv₂ : ContDiff ℝ 2 v := hv.of_le (by exact_mod_cast Nat.le_add_left 2 m)
  have hw₂ : ContDiff ℝ 2 w := hw.of_le (by exact_mod_cast Nat.le_add_left 2 m)
  obtain ⟨hs, hP, hF, hgv, hgw⟩ := hs₁ g hg hge hode b Ω hΩ v w hv₁ hw₁ θ x hx hv1.first hw1.first η
    hvw.first
  have h1 : 1 ≤ ε⁻¹ := hs.one_le
  have h0 : 0 ≤ ε⁻¹ := hs.nonneg
  have h3 : 3 ≤ ε⁻¹ := by simpa using hs.card
  have hb₁ : C₁ ≤ ε⁻¹ := (le_max_left _ _).trans hbig
  have hb₂ : C₂ ≤ ε⁻¹ := (le_max_right _ _).trans hbig
  have hup {a c : ℕ} (h : a ≤ c) : ε⁻¹ ^ a ≤ ε⁻¹ ^ c := pow_le_pow_right₀ h1 h
  -- the second jets of the fields in the chart
  have hsecond {f : Slow → ℝ} {S : ℝ} (hS₀ : 0 ≤ S) (hS : SeedLinearizedChartJets m S ε Ω b f θ x) :
      SeedLinearizedSecond m (ε⁻¹ ^ (k₀ + N₃ + 5) * S) (seedTrialOpChartSecond ε Ω b x f)
        ((θ, 0) : Slow) := by
    have hle : S ≤ ε⁻¹ ^ (k₀ + N₃ + 5) * S := le_mul_of_one_le_left hS₀ (one_le_pow₀ h1)
    exact ⟨fun i j => (hS.second.hess i j).mono hle, fun i => (hS.second.mixed i).mono hle,
      hS.second.time.mono hle⟩
  have htwo : SeedLinearizedTwo m ε⁻¹ η (k₀ + N₃ + 5) (seedTrialOpChartSecond ε Ω b x v)
      (seedTrialOpChartSecond ε Ω b x w) ((θ, 0) : Slow) := by
    have h₁ := hsecond zero_le_one hv1
    have h₂ := hsecond zero_le_one hw1
    rw [mul_one] at h₁ h₂
    refine ⟨h₁, h₂, ?_⟩
    have h₃ := hsecond hη.le hvw
    rwa [show seedTrialOpChartSecond ε Ω b x (v - w) = fun y =>
      seedTrialOpChartSecond ε Ω b x v y - seedTrialOpChartSecond ε Ω b x w y from
        funext fun y => chartSecond_sub hv₂ hw₂ ε Ω b x y] at h₃
  have hP' := hP.mono h1 (by omega : k₀ ≤ k₀ + N₃ + 5)
  have hF' := hF.mono h1 hs.eta (by omega : k₀ ≤ k₀ + N₃ + 5)
  have hmem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hO (a c : Fin 3) : SeedTrialOpJet m (fun z : Slow => seedTrialOpTurnMatrix b x z.2 a c) (θ, 0)
      (ε⁻¹ ^ N₁) :=
    hturn ε⁻¹ hb₁ x (b a) (b c) (b.norm_eq_one a).le (b.norm_eq_one c).le θ
  have hy (j : Fin 3) : SeedTrialOpJet m
      (fun z : Slow => seedTrialOpCoordinate b j (joinedHyperboloidBoost z.2 (-x))) (θ, 0)
      (ε⁻¹ ^ N₂) :=
    hcoord ε⁻¹ hb₂ x (b j) (b.norm_eq_one j).le θ
  have htest {q : Slow → SeedFirstJet 3} {K : Slow → SeedHessianJet 3}
      (hq : SeedTrialOpArg m (ε⁻¹ ^ (N₂ + 1)) q K (θ, 0)) :
      SeedTrialOpTest m (k₀ + N₃ + 5) ε⁻¹
        (fun z => seedTrialOpRotateFirst (seedTrialOpTurnMatrix b x z.2) (q z))
        (fun z => seedTrialOpRotateSecond (seedTrialOpTurnMatrix b x z.2) (K z))
        ((θ, 0) : Slow) := by
    have hA := hrot hs.threshold h3 hO hq
    have hle : ε⁻¹ ^ N₃ ≤ ε⁻¹ ^ (k₀ + N₃ + 5) := hup (by omega)
    exact ⟨hA.time.mono hle, fun i => (hA.space i).mono hle, fun i j => (hA.hess i j).mono hle,
      fun i => (hA.mixed i).mono hle, hA.second.mono hle⟩
  have hN {a : ℕ} (h : a ≤ N₄ + N₅) {f f' : Slow → ℝ}
      (hf : SeedTrialOpPair m ε⁻¹ η a f f' (θ, 0)) : SeedTrialOpPair m ε⁻¹ η (N₄ + N₅) f f' (θ, 0) :=
    hf.mono h1 hη.le h
  refine ⟨fun k l => hN (Nat.le_add_right _ _) ?_, fun k => hN (Nat.le_add_right _ _) ?_,
    fun k => hN (Nat.le_add_left _ _) ?_⟩
  · refine (hN₄ hη hs hP' hF' (hgv 1 hmem) (hgw 1 hmem) htwo
      (htest (seedTrialOpArg_unitSecond m h1 _ _ k l))).congr
        (Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
    · exact (seedLinearizedValue_turn hg hge hv₂ α ε Ω b x z _ _).1
    · exact (seedLinearizedValue_turn hg hge hw₂ α ε Ω b x z _ _).1
  · refine (hN₄ hη hs hP' hF' (hgv 1 hmem) (hgw 1 hmem) htwo
      (htest (seedTrialOpArg_unitFirst m hs.two_le _ _ hy k))).congr
        (Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
    · exact (seedLinearizedValue_turn hg hge hv₂ α ε Ω b x z _ _).1
    · exact (seedLinearizedValue_turn hg hge hw₂ α ε Ω b x z _ _).1
  · have h := (hN₅ (τ := fun _ => 1) hs (.const abs_one.le) hP' hF' (hgv 1 hmem) (hgw 1 hmem)
      (htest (seedTrialOpArg_unitFirst m hs.two_le _ _ hy k))).eta_mono h0
        (mul_le_of_le_one_left hη.le hs.eps_le)
    refine h.congr (Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
    · exact (seedLinearizedValue_turn hg hge hv₂ α ε Ω b x z _ 0).2
    · exact (seedLinearizedValue_turn hg hge hw₂ α ε Ω b x z _ 0).2

end NLW
