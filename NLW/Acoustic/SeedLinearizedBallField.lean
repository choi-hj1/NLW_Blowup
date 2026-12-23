module

public import NLW.Acoustic.SeedLinearizedBallSmall
public import NLW.Acoustic.SeedTrialOpCenter
public import NLW.Acoustic.SeedTrialOpJoinedPoint
import NLW.Acoustic.SeedTrialOpChart
import all NLW.Acoustic.SeedTrialOpBallPeriodic
import all NLW.Acoustic.SeedTrialOpBallLocal
import NLW.Acoustic.SeedTrialOpBallOperator
import NLW.Acoustic.SeedTrialOpJoinedSmall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The part of the true linearization on the ball for smooth functions

Section 5 and Section 6.5. The derivatives through order `m + 2` at the center of a chart of a
function on the ball bound the derivatives through order `m` of its first and covariant second jets.
Hence the part on the ball of the shifted linearization, and its change with the trial field, the
damping and the shift, are small operators of order `m` with polynomial loss.
-/

public section

open Filter Finset Set
open scoped BigOperators ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Ball" => joinedSmoothAlgebra Slow
local notation "stdBasis" => EuclideanSpace.basisFun (Fin 3) ℝ

private theorem cast_le_infty (n : ℕ) : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top

/-- The first and second jets of a function in the chart recentered at a point are bounded by its
derivatives at the center, through two more orders, with a factor `ε ^ (-4)` from the clock. -/
theorem exists_seedLinearizedBallJets_of_center (m : ℕ) : ∃ C ≥ (1 : ℝ), ∀ (q : JoinedParams),
    ‖q.Ω‖ ≤ 1 / q.ε → ∀ (f : Ball) (θ : Angles) (x : Space) {η : ℝ},
      smallCenterFrameJet smallCoordinates q.Ω (m + 2) f (θ, x) ≤ η →
        SeedLinearizedBallJets q m (C * q.ε⁻¹ ^ 4 * η) f θ x := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_seedTrialOpChartJets_of_center m
  obtain ⟨C₂, hC₂, h₂⟩ := exists_iteratedFDeriv_orbitSecond_le m
  refine ⟨C₁ + C₂, by linarith, fun q hΩ f θ x η hη => ?_⟩
  have hε := q.eps_pos
  have h1 : 1 ≤ q.ε⁻¹ := (one_le_inv₀ hε).2 q.eps_lt_one.le
  have h0 : 0 ≤ q.ε⁻¹ := zero_le_one.trans h1
  have hη₀ : 0 ≤ η := (smallCenterFrameJet_nonneg _ _ _ _ _).trans hη
  have hC₁₀ : 0 ≤ C₁ := zero_le_one.trans hC₁
  have hC₂₀ : 0 ≤ C₂ := zero_le_one.trans hC₂
  have hmono {i j : ℕ} (hij : i ≤ j) : smallCenterFrameJet smallCoordinates q.Ω i f (θ, x) ≤
      smallCenterFrameJet smallCoordinates q.Ω j f (θ, x) := by
    unfold smallCenterFrameJet smallFrameJet
    exact sum_le_sum fun k _ => smallJet_mono _ _ hij _
  have hle₁ : C₁ * q.ε⁻¹ * η ≤ (C₁ + C₂) * q.ε⁻¹ ^ 4 * η := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) ?_ h0 (by positivity)) hη₀
    exact le_self_pow₀ h1 (by norm_num)
  have hle₂ : C₂ * (q.ε⁻¹ ^ 2) ^ 2 * η ≤ (C₁ + C₂) * q.ε⁻¹ ^ 4 * η := by
    rw [← pow_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg h0 _)) hη₀
  refine ⟨(h₁ stdBasis hε q.eps_lt_one.le q.Ω f θ x fun i hi => ?_).mono hle₁, ?_⟩
  · exact ((hmono (by omega)).trans hη).trans_eq (mul_one η).symm
  · have hV : ContDiff ℝ (m + 2 : ℕ) (seedBoostField x f) :=
      contDiff_seedBoostField x (cast_le_infty _) ((joinedSmoothAlgebra_contDiff f).of_le (cast_le_infty _))
    have hΩ' : ‖q.ε⁻¹ • q.Ω‖ ≤ q.ε⁻¹ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg h0, pow_two]
      exact mul_le_mul_of_nonneg_left (hΩ.trans_eq (one_div _)) h0
    have hjet (i : ℕ) (hi : i ≤ m + 2) : ‖iteratedFDeriv ℝ i (seedBoostField x f) (θ, 0)‖ ≤ η := by
      refine (norm_iteratedFDeriv_le_smallJet i (smallChart x f) (θ, 0)).trans (le_trans ?_ hη)
      refine le_trans ?_ (hmono hi)
      exact single_le_sum (f := fun k => smallJet (smallPoint (θ, 0)) (smallBallField smallCoordinates) i
        (smallBallFrame q.Ω k (smallChart x f))) (fun _ _ => smallJet_nonneg _ _ _ _) (mem_univ none)
    obtain ⟨⟨s₁, s₂, s₃⟩, hb⟩ := h₂ stdBasis q.ε q.Ω θ hV (one_le_pow₀ h1) hΩ' hjet
    exact ⟨fun i j => .of_forall_le (s₁ i j).contDiffAt fun n hn => ((hb n hn).1 i j).trans hle₂,
      fun i => .of_forall_le (s₂ i).contDiffAt fun n hn => ((hb n hn).2.1 i).trans hle₂,
      .of_forall_le s₃.contDiffAt fun n hn => (hb n hn).2.2.trans hle₂⟩

/-- The derivatives through order `m + 2` in the centered charts at the points with `κ > 0.9 K` of two functions
and of their difference, with two dampings and two shifts. -/
structure SeedLinearizedBallTwo (m c : ℕ) (q : JoinedParams) (f f' : Ball) (δ δ' γ γ' η : ℝ) : Prop where
  periodic : f ∈ joinedLinearBallPeriodic
  periodic' : f' ∈ joinedLinearBallPeriodic
  left : ∀ y : Slow, 9 / 10 * q.K < q.ballKappa y.2 →
    smallCenterFrameJet smallCoordinates q.Ω (m + 2) f y ≤ q.ε ^ c
  right : ∀ y : Slow, 9 / 10 * q.K < q.ballKappa y.2 →
    smallCenterFrameJet smallCoordinates q.Ω (m + 2) f' y ≤ q.ε ^ c
  pos : 0 < η
  sub : ∀ y : Slow, 9 / 10 * q.K < q.ballKappa y.2 →
    smallCenterFrameJet smallCoordinates q.Ω (m + 2) (f - f') y ≤ η
  delta : |δ| ≤ 1
  delta' : |δ'| ≤ 1
  gamma : |γ| ≤ 1
  gamma' : |γ'| ≤ 1
  delta_sub : |δ - δ'| ≤ η
  gamma_sub : |γ - γ'| ≤ η

/-- The coefficients of the part on the ball are symmetric and periodic. -/
private theorem change_periodic {q : JoinedParams} {g : ℝ → ℝ} {f : Ball} {δ γ : ℝ}
    (hf : f ∈ joinedLinearBallPeriodic) :
    (∀ k l, seedTrialOpBallCut q (seedLinearizedChange₂ q g f k l) ∈ joinedLinearBallPeriodic) ∧
      (∀ k, seedTrialOpBallCut q (seedLinearizedChange₁ q g f δ γ k) ∈ joinedLinearBallPeriodic) ∧
        seedTrialOpBallCut q (seedLinearizedChange₀ q g f δ γ) ∈ joinedLinearBallPeriodic := by
  have h₂ (i : Fin 2) (z : Slow) : (z + joinedLinearTorusUnit i).2 = z.2 := add_zero _
  have hs {v : Slow → ℝ} (h : ∀ i y, v (y + joinedLinearTorusUnit i) = v y) (i : Fin 2) (z : Slow) :
      seedTrialOpBallSecond q.ε q.Ω stdBasis v (z + joinedLinearTorusUnit i) =
        seedTrialOpBallSecond q.ε q.Ω stdBasis v z := by
    have h₁ : seedInputsOrbit q.ε q.Ω v (z + joinedLinearTorusUnit i).1 = seedInputsOrbit q.ε q.Ω v z.1 := by
      funext w
      refine Eq.trans ?_ (h i (w.1 • (q.ε⁻¹ • q.Ω) + z.1, w.2))
      refine congrArg v (Prod.ext ?_ (add_zero _).symm)
      exact (add_assoc _ _ _).symm
    rw [seedTrialOpBallSecond, seedTrialOpBallSecond, h₁, h₂]
  have e₂ {v : Slow → ℝ} (h : ∀ i y, v (y + joinedLinearTorusUnit i) = v y) (k l : Option (Fin 3))
      (i : Fin 2) (z : Slow) : seedLinearizedBall₂ q.α q.ε q.Ω g stdBasis v k l (z + joinedLinearTorusUnit i) =
        seedLinearizedBall₂ q.α q.ε q.Ω g stdBasis v k l z := by
    simp only [seedLinearizedBall₂, first_shift h, hs h, (base_shift stdBasis i z).1,
      (base_shift stdBasis i z).2]
  have e₁ {v : Slow → ℝ} (h : ∀ i y, v (y + joinedLinearTorusUnit i) = v y) (k : Option (Fin 3))
      (i : Fin 2) (z : Slow) : seedLinearizedBall₁ q.α q.ε q.Ω g stdBasis v k (z + joinedLinearTorusUnit i) =
        seedLinearizedBall₁ q.α q.ε q.Ω g stdBasis v k z := by
    simp only [seedLinearizedBall₁, first_shift h, hs h, (base_shift stdBasis i z).1,
      (base_shift stdBasis i z).2, h₂]
  have eD {v : Slow → ℝ} (h : ∀ i y, v (y + joinedLinearTorusUnit i) = v y) (k : Option (Fin 3))
      (i : Fin 2) (z : Slow) : seedLinearizedBallD q.α q.ε q.Ω g stdBasis v k (z + joinedLinearTorusUnit i) =
        seedLinearizedBallD q.α q.ε q.Ω g stdBasis v k z := by
    simp only [seedLinearizedBallD, first_shift h, (base_shift stdBasis i z).1]
  have h₀ : ∀ i y, (0 : Slow → ℝ) (y + joinedLinearTorusUnit i) = (0 : Slow → ℝ) y := fun _ _ => rfl
  refine ⟨fun k l => cut_mem fun i z => ?_, fun k => cut_mem fun i z => ?_, cut_mem fun i z => ?_⟩
  · simp only [seedLinearizedChange₂, e₂ hf, e₂ h₀]
  · simp only [seedLinearizedChange₁, e₂ hf, e₁ hf, e₁ h₀, eD hf]
  · simp only [seedLinearizedChange₀, e₂ hf, e₁ hf, eD hf]

private theorem change_symm {q : JoinedParams} {g : ℝ → ℝ} {f : Slow → ℝ} (k l : Option (Fin 3)) :
    seedTrialOpBallCut q (seedLinearizedChange₂ q g f k l) =
      seedTrialOpBallCut q (seedLinearizedChange₂ q g f l k) := by
  have h (v : Slow → ℝ) (z : Slow) : seedLinearizedBall₂ q.α q.ε q.Ω g stdBasis v k l z =
      seedLinearizedBall₂ q.α q.ε q.Ω g stdBasis v l k z := by
    rw [seedLinearizedBall₂, seedLinearizedBall₂, seedLinearizedValue, seedLinearizedValue,
      acousticInteriorVariation, acousticInteriorVariation, contract_unitSecond_comm (fun i j => ?_) k l]
    simp only [seedTensor, mul_comm, eq_comm]
  refine congrArg _ (funext fun z => ?_)
  rw [seedLinearizedChange₂, seedLinearizedChange₂, h, h 0]

/-- Section 6.5, the part on the ball: for two smooth periodic functions whose derivatives through
order `m + 2` in the centered charts are at most `ε ^ c` for `κ > 0.9 K`, two dampings and two
shifts in `[-1, 1]`, the denominators do not vanish, and the change of the operator is small of
order `m` with the bound `ε ^ (-c) η`. The number `η > 0` bounds the same derivatives of the
difference of the functions and the differences of the dampings and shifts. The derivatives of the
coefficients of the change are bounded by the same number. The exponent `c` depends only on `m`. -/
theorem exists_seedLinearizedBallPart_sub (m : ℕ) : ∃ c : ℕ, ∀ ℓ Ω₀ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ →
      ∀ g : ℝ → ℝ, SeedTrialOpProfile q g → ∀ (f f' : Ball) (δ δ' γ γ' η : ℝ),
        SeedLinearizedBallTwo m c q f f' δ δ' γ γ' η →
          SeedTrialOpBallAdmissible q g f ∧
          (seedLinearizedBallPart q g f δ γ + (-1 : ℝ) • seedLinearizedBallPart q g f' δ' γ').Small q m
            (ε⁻¹ ^ c * η) ∧
          SeedTrialOpCoeffSup q m (seedLinearizedBallPart q g f δ γ +
            (-1 : ℝ) • seedLinearizedBallPart q g f' δ' γ') (ε⁻¹ ^ c * η) := by
  obtain ⟨N, hN⟩ := exists_seedLinearizedChange_pair m
  obtain ⟨C, hC₁, hC⟩ := exists_seedLinearizedBallJets_of_center m
  obtain ⟨c₁, h₁⟩ := exists_seedTrialOpJoined_small m
  obtain ⟨c₂, h₂⟩ := exists_seedTrialOpJoined_sup m
  refine ⟨N + c₁ + c₂ + 5, fun ℓ Ω₀ hℓ => ?_⟩
  have hinf : Tendsto (fun ε : ℝ => ε⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  filter_upwards [hN ℓ Ω₀ hℓ, h₁ ℓ Ω₀ hℓ, eventually_seedTrialOpBallAdmissible ℓ Ω₀ hℓ,
    eventually_joinedLinearOrderSmall (m + 2) (2 * Ω₀) hℓ, hinf.eventually_ge_atTop C]
    with ε hN h₁ hadm hsm hCε p hp hpε q hε hq hα hΩ g hg f f' δ δ' γ γ' η H
  have hΩ₁ : |q.Ω.1| ≤ ‖q.Ω‖ := norm_fst_le q.Ω
  have hΩ₂ : |q.Ω.2| ≤ ‖q.Ω‖ := norm_snd_le q.Ω
  have hs := hsm p hp hpε q hε hq hα (by linarith)
  subst hε
  have hε := q.eps_pos
  have h1 : 1 ≤ q.ε⁻¹ := (one_le_inv₀ hε).2 q.eps_lt_one.le
  have h0 : 0 ≤ q.ε⁻¹ := zero_le_one.trans h1
  have hC₀ : 0 ≤ C := zero_le_one.trans hC₁
  have hη := H.pos
  have hΩ' : ‖q.Ω‖ ≤ 1 / q.ε := by
    rw [one_div, Prod.norm_def]
    have h₃ := hs.omega.trans hs.omega_le
    exact max_le (by rw [Real.norm_eq_abs]; linarith [abs_nonneg q.Ω.2])
      (by rw [Real.norm_eq_abs]; linarith [abs_nonneg q.Ω.1])
  -- the jets in the charts
  have hone : C * q.ε⁻¹ ^ 4 * q.ε ^ (N + c₁ + c₂ + 5) ≤ 1 := by
    have h₃ : C * q.ε⁻¹ ^ 4 ≤ q.ε⁻¹ ^ (N + c₁ + c₂ + 5) := by
      refine (mul_le_mul_of_nonneg_right hCε (pow_nonneg h0 4)).trans ?_
      rw [← pow_succ']
      exact pow_le_pow_right₀ h1 (by omega)
    refine (mul_le_mul_of_nonneg_right h₃ (pow_nonneg hε.le _)).trans_eq ?_
    rw [← mul_pow, inv_mul_cancel₀ hε.ne', one_pow]
  have hjet {e : Ball} (he : ∀ y : Slow, 9 / 10 * q.K < q.ballKappa y.2 →
      smallCenterFrameJet smallCoordinates q.Ω (m + 2) e y ≤ q.ε ^ (N + c₁ + c₂ + 5)) (θ : Angles) (x : Space)
      (hx : 9 / 10 * q.K < q.ballKappa x) : SeedLinearizedBallJets q m 1 e θ x := by
    have h₃ := hC q hΩ' e θ x (he (θ, x) hx)
    exact ⟨h₃.first.mono hone, ⟨fun i j => (h₃.second.hess i j).mono hone,
      fun i => (h₃.second.mixed i).mono hone, h₃.second.time.mono hone⟩⟩
  have hadm' {e : Ball} (he : ∀ y : Slow, 9 / 10 * q.K < q.ballKappa y.2 →
      smallCenterFrameJet smallCoordinates q.Ω (m + 2) e y ≤ q.ε ^ (N + c₁ + c₂ + 5)) :
      SeedTrialOpBallAdmissible q g e :=
    hadm p hp hpε q rfl hq hα hΩ g hg e (joinedSmoothAlgebra_contDiff e) fun θ x hx =>
      have h₃ := (hjet he θ x hx).first
      ⟨h₃.time.order_mono (Nat.zero_le m), fun j => (h₃.space j).order_mono (Nat.zero_le m)⟩
  set η' := C * q.ε⁻¹ ^ 4 * η with hη'
  have hle : η ≤ η' := le_mul_of_one_le_left hη.le (one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ h1))
  have hη'₀ : 0 < η' := hη.trans_le hle
  have key (θ : Angles) (x : Space) := hN p hp hpε q rfl hq hα hΩ g hg f f' (joinedSmoothAlgebra_contDiff f)
    (joinedSmoothAlgebra_contDiff f') (hadm' H.left) (hadm' H.right) δ δ' γ γ' η' H.delta H.delta' H.gamma
      H.gamma' hη'₀ (H.delta_sub.trans hle) (H.gamma_sub.trans hle) θ x fun hx =>
        ⟨hjet H.left θ x hx, hjet H.right θ x hx, hC q hΩ' (f - f') θ x (H.sub (θ, x) hx)⟩
  obtain ⟨p₂, p₁, p₀⟩ := change_periodic (q := q) (g := g) (δ := δ) (γ := γ) H.periodic
  obtain ⟨r₂, r₁, r₀⟩ := change_periodic (q := q) (g := g) (δ := δ') (γ := γ') H.periodic'
  have hper {e e' : Ball} (he : e ∈ joinedLinearBallPeriodic) (he' : e' ∈ joinedLinearBallPeriodic) :
      e + (-1 : ℝ) • e' ∈ joinedLinearBallPeriodic := add_mem he (Subalgebra.smul_mem _ he' _)
  have hdiff {e e' : Ball} {θ : Angles} {x : Space}
      (h : SeedTrialOpPair m q.ε⁻¹ η' N (seedBoostField x (e : Slow → ℝ)) (seedBoostField x (e' : Slow → ℝ))
        (θ, 0)) : SeedTrialOpJet m (seedBoostField x ((e + (-1 : ℝ) • e' : Ball) : Slow → ℝ)) (θ, 0)
          (q.ε⁻¹ ^ N * η') := by
    refine h.diff.congr (Eventually.of_forall fun z => ?_)
    change (e : Slow → ℝ) _ + -1 * (e' : Slow → ℝ) _ = (e : Slow → ℝ) _ - (e' : Slow → ℝ) _
    ring
  have hB : 0 ≤ q.ε⁻¹ ^ N * η' := by positivity
  have hfinal {a : ℕ} (ha : a ≤ c₁ + c₂) : q.ε⁻¹ ^ a * (q.ε⁻¹ ^ N * η') ≤
      q.ε⁻¹ ^ (N + c₁ + c₂ + 5) * η := by
    calc q.ε⁻¹ ^ a * (q.ε⁻¹ ^ N * η') = C * (q.ε⁻¹ ^ (a + N + 4) * η) := by rw [hη']; ring
      _ ≤ q.ε⁻¹ * (q.ε⁻¹ ^ (a + N + 4) * η) := mul_le_mul_of_nonneg_right hCε (by positivity)
      _ = q.ε⁻¹ ^ (a + N + 5) * η := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by omega)) hη.le
  refine ⟨hadm' H.left, ?_, ?_⟩
  · rw [seedLinearizedBallPart, seedLinearizedBallPart, seedTrialOpJoined_add_smul]
    refine (h₁ p hp hpε q rfl hq hα hΩ _ _ _ _ hB (fun k l => ?_) (fun k l => hper (p₂ k l) (r₂ k l))
      (fun k => hper (p₁ k) (r₁ k)) (hper p₀ r₀) fun θ x => ⟨fun k l => hdiff ((key θ x).1 k l),
        fun k => hdiff ((key θ x).2.1 k), hdiff (key θ x).2.2⟩).of_le (by positivity) (hfinal (by omega))
    exact congrArg₂ (fun a b : Ball => a + (-1 : ℝ) • b) (change_symm k l) (change_symm k l)
  · obtain ⟨c₂', c₁', c₀'⟩ := coe_seedLinearizedChange δ γ hg (joinedSmoothAlgebra_contDiff f) (hadm' H.left)
    obtain ⟨d₂', d₁', d₀'⟩ :=
      coe_seedLinearizedChange δ' γ' hg (joinedSmoothAlgebra_contDiff f') (hadm' H.right)
    have hz {e e' : Ball} {a a' : Slow → ℝ} {y : Slow} (hy : q.ballKappa y.2 ≤ 91 / 100 * q.K)
        (he : (e : Slow → ℝ) = fun z => seedTrialOpBlend q.K (q.ballKappa z.2) * a z)
        (he' : (e' : Slow → ℝ) = fun z => seedTrialOpBlend q.K (q.ballKappa z.2) * a' z) :
        ((e + (-1 : ℝ) • e' : Ball) : Slow → ℝ) y = 0 := by
      change (e : Slow → ℝ) y + -1 * (e' : Slow → ℝ) y = 0
      rw [he, he']
      dsimp only
      rw [seedTrialOpBlend_eq_zero q.K_pos hy]
      ring
    rw [seedLinearizedBallPart, seedLinearizedBallPart, seedTrialOpJoined_add_smul]
    have h₃ := h₂ hs le_rfl (B := q.ε⁻¹ ^ N * η') ⟨fun y hy => ⟨fun k l => hz hy (c₂' k l) (d₂' k l),
      fun k => hz hy (c₁' k) (d₁' k), hz hy c₀' d₀'⟩, fun θ x => ⟨fun k l => hdiff ((key θ x).1 k l),
        fun k => hdiff ((key θ x).2.1 k), hdiff (key θ x).2.2⟩⟩
    exact ⟨fun w hw₀ hw₁ hw => by
        obtain ⟨a, b, d⟩ := h₃.outer w hw₀ hw₁ hw
        have h₄ := mul_le_mul_of_nonneg_right (hfinal (a := c₂) (by omega)) (zero_le_one (α := ℝ))
        exact ⟨fun k l => (a k l).trans h₄, fun k => (b k).trans h₄, d.trans h₄⟩, fun y hy => by
        obtain ⟨a, b, d⟩ := h₃.ball y hy
        have h₄ := mul_le_mul_of_nonneg_right (hfinal (a := c₂) (by omega)) (zero_le_one (α := ℝ))
        exact ⟨fun k l => (a k l).trans h₄, fun k => (b k).trans h₄, d.trans h₄⟩⟩

end NLW
