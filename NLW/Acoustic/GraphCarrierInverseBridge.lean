module

public import NLW.Acoustic.GraphCarrierPairingAssembly
import all NLW.Acoustic.GraphTrialEvaluatedTest
import all NLW.Acoustic.AcousticTubeRealization
import all NLW.Acoustic.AcousticLineExhaustion
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Batteries.Tactic.OpenPrivate

/-! # The early-time extension for the graph carrier inverse -/

public section

noncomputable section

namespace NLW

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

local notation "ST" => ℝ × Space

private theorem carrierBridge_affine_bound
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {n : ℕ} {f : Y → Z} (hf : ContDiff ℝ (n : ℕ∞ω) f) (L : X →L[ℝ] Y) (b : Y) (x : X) :
    ‖iteratedFDeriv ℝ n (fun y ↦ f (b + L y)) x‖ ≤
      ‖iteratedFDeriv ℝ n f (b + L x)‖ * ‖L‖ ^ n := by
  rw [show (fun y ↦ f (b + L y)) = (fun y ↦ f (b + y)) ∘ L from rfl,
    L.iteratedFDeriv_comp_right (f := fun y ↦ f (b + y))
      (hf.comp (contDiff_const.add contDiff_id)) x le_rfl]
  change ‖(iteratedFDeriv ℝ n (fun y ↦ f (b + y)) (L x)).compContinuousLinearMap
    (fun _ ↦ L)‖ ≤ _
  rw [iteratedFDeriv_comp_add_left]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDeriv ℝ n f (b + L x)).norm_compContinuousLinearMap_le (fun _ ↦ L)

private theorem carrierBridge_log_derivative {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun s ↦ f (Real.exp s)) t =
      (trialLogDerivative^[n]) f (Real.exp t) := by
  have hs (j : ℕ) : ContDiffOn ℝ ∞ ((trialLogDerivative^[j]) f) (Ioi 0) := by
    induction j with
    | zero => exact hf
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact contDiff_id.contDiffOn.mul (ih.deriv_of_isOpen isOpen_Ioi (by simp))
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih, Function.iterate_succ_apply', trialLogDerivative]
    have hd := ((hs n).contDiffAt (Ioi_mem_nhds (Real.exp_pos t))).differentiableAt (by simp)
    exact (hd.hasDerivAt.comp t (Real.hasDerivAt_exp t)).deriv.trans (mul_comm _ _)

private def carrierBridgeCutoff (z : ST) : ℝ := Real.smoothTransition (1 + z.1)

private theorem carrierBridgeCutoff_smooth : ContDiff ℝ ∞ carrierBridgeCutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_fst)

private theorem carrierBridgeCutoff_bound (j : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ z, ‖iteratedFDeriv ℝ j carrierBridgeCutoff z‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image
    (Real.smoothTransition.contDiff.continuous_iteratedFDeriv
      (show (j : ℕ∞ω) ≤ ∞ by simp)).norm.continuousOn
  let L := ContinuousLinearMap.fst ℝ ℝ Space
  have hs : ContDiff ℝ (j : ℕ∞ω) Real.smoothTransition := Real.smoothTransition.contDiff
  refine ⟨max 1 B * ‖L‖ ^ j, by positivity, fun z ↦
    (carrierBridge_affine_bound hs L 1 z).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg L) _)
  let t := 1 + L z
  change ‖iteratedFDeriv ℝ j Real.smoothTransition t‖ ≤ max 1 B
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (hB (mem_image_of_mem _ ht)).trans (le_max_right _ _)
  · have hconst (c : ℝ) (hc : ‖c‖ ≤ 1)
        (he : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ c) :
        ‖iteratedFDeriv ℝ j Real.smoothTransition t‖ ≤ max 1 B := by
      rw [(he.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]
      cases j with
      | zero => simpa only [norm_iteratedFDeriv_zero] using hc.trans (le_max_left (1 : ℝ) B)
      | succ j => rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]; exact zero_le_one.trans (le_max_left _ _)
    rcases lt_or_ge t 0 with hlo | hlo
    · apply hconst 0 (by simp)
      filter_upwards [Iio_mem_nhds hlo] with s hs
      exact Real.smoothTransition.zero_of_nonpos hs.le
    · have hhi : 1 < t := lt_of_not_ge (fun hh ↦ ht ⟨hlo, hh⟩)
      apply hconst 1 (by simp)
      filter_upwards [Ioi_mem_nhds hhi] with s hs
      exact Real.smoothTransition.one_of_one_le hs.le

section Graph

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]

private theorem carrierBridge_evaluated_perturbation (rate : E) (δ : ℝ)
    (L : E × ST →L[ℝ] G) (base : G → ℝ) (corr : ℕ → G → ℝ)
    (hb : ContDiff ℝ (1101 : ℕ) base)
    (hbB : ∀ l ≤ 1101, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ l base x‖ ≤ B)
    (hc : ∀ i ∈ Finset.Icc 2 199, ContDiff ℝ (300 : ℕ) (corr i))
    (hcB : ∀ i ∈ Finset.Icc 2 199, ∀ l ≤ 300, ∃ B : ℝ, ∀ x,
      ‖iteratedFDeriv ℝ l (corr i) x‖ ≤ B) :
    let ψ (h : ℝ) (z : ST) := graphTrialIndependentSmoothedGraph L base corr
      ((z.1 • rate, acousticScale h δ z.1), z)
    let P (z : ST) := base (L (z.1 • rate, z))
    (∀ h > 0, ContDiff ℝ (48 : ℕ) (ψ h - P)) ∧
    ∀ j ≤ (48 : ℕ), ∃ C ≥ (0 : ℝ), ∀ h > 0, ∀ z : ST, acousticScale h δ z.1 ≤ 1 →
      ‖iteratedFDeriv ℝ j (ψ h - P) z‖ ≤ C * acousticScale h δ z.1 ^ 2 := by
  intro ψ P
  obtain ⟨C, hC, hmix⟩ := exists_trialSmoothedGraph_perturbation_bound_300 base corr hb hbB hc hcB
  let S : ℝ × G → ℝ := fun q ↦ trialSmoothedGraph base corr (Real.exp q.1) q.2
  let F : ℝ × G → ℝ := fun q ↦ S q - base q.2
  let M : ST →L[ℝ] ℝ × G :=
    ((-δ) • ContinuousLinearMap.fst ℝ ℝ Space).prod (L.comp (graphTrialSlowArgument rate))
  let b (h : ℝ) : ℝ × G := (Real.log h, 0)
  have hs := contDiffOn_trialSmoothedGraph base corr hb.continuous (fun i hi ↦ (hc i hi).continuous)
  have hS : ContDiff ℝ ∞ S := hs.comp_contDiff
    ((Real.contDiff_exp.comp contDiff_fst).prodMk contDiff_snd)
    (fun q ↦ ⟨Real.exp_pos q.1, mem_univ q.2⟩)
  have hF : ContDiff ℝ (48 : ℕ) F :=
    (hS.of_le (by simp)).sub ((hb.of_le (by norm_num)).comp contDiff_snd)
  have he (h : ℝ) (hh : 0 < h) (z : ST) :
      Real.exp (b h + M z).1 = acousticScale h δ z.1 := by
    change Real.exp (Real.log h + -δ * z.1) = h * Real.exp (-δ * z.1)
    rw [Real.exp_add, Real.exp_log hh]
  have hψ (h : ℝ) (hh : 0 < h) : ψ h - P = fun z ↦ F (b h + M z) := by
    funext z
    change trialSmoothedGraph base corr (acousticScale h δ z.1) (L (z.1 • rate, z)) - _ =
      trialSmoothedGraph base corr (Real.exp (b h + M z).1) (0 + L (z.1 • rate, z)) - _
    change _ - base (L (z.1 • rate, z)) = _ - base (0 + L (z.1 • rate, z))
    rw [he h hh, zero_add]
  refine ⟨fun h hh ↦ ?_, fun j hj ↦ ?_⟩
  · rw [hψ h hh]
    exact hF.comp (contDiff_const.add M.contDiff)
  · refine ⟨2 ^ j * C * ‖M‖ ^ j, by positivity, fun h hh z hz ↦ ?_⟩
    let q := b h + M z
    let H := acousticScale h δ z.1
    have hH : H ∈ Ioc (0 : ℝ) 1 := ⟨by change 0 < acousticScale h δ z.1; rw [← he h hh z]; exact Real.exp_pos _, hz⟩
    have hslice (y : G) : ContDiffOn ℝ ∞ (fun H ↦ trialSmoothedGraph base corr H y - base y) (Ioi 0) :=
      (hs.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun _ ht ↦ ⟨ht, mem_univ _⟩)).sub contDiffOn_const
    have hjF : ‖iteratedFDeriv ℝ j F q‖ ≤ 2 ^ j * (C * H ^ 2) := by
      refine norm_iteratedFDeriv_trial_product_le ((hF.of_le (Nat.cast_le.mpr hj)).contDiffAt)
        (mul_nonneg hC (sq_nonneg H)) ?_
      intro l m hlm
      change ‖iteratedFDeriv ℝ m (fun y ↦ iteratedDeriv l (fun s ↦
        trialSmoothedGraph base corr (Real.exp s) y - base y) q.1) q.2‖ ≤ _
      simp_rw [fun y : G ↦ carrierBridge_log_derivative (hslice y) l q.1]
      dsimp only [q]
      rw [he h hh z]
      exact hmix l m (by omega) (by omega) H hH q.2
    rw [hψ h hh]
    calc
      _ ≤ ‖iteratedFDeriv ℝ j F q‖ * ‖M‖ ^ j :=
        carrierBridge_affine_bound (hF.of_le (Nat.cast_le.mpr hj)) M (b h) z
      _ ≤ (2 ^ j * (C * H ^ 2)) * ‖M‖ ^ j :=
        mul_le_mul_of_nonneg_right hjF (pow_nonneg (norm_nonneg M) _)
      _ = _ := by ring

/-- Corollary 6.7(iii): cut off only the perturbation of the unsmoothed profile. The inverse's
entire `C^48` tolerance can be met by reducing the starting scale, with no change at nonnegative
times. -/
theorem exists_graph_carrier_early_time_extension (rate : E) {δ : ℝ} (hδ : 0 ≤ δ)
    (L : E × ST →L[ℝ] G) (base : G → ℝ) (corr : ℕ → G → ℝ)
    (hb : ContDiff ℝ (1101 : ℕ) base)
    (hbB : ∀ l ≤ 1101, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ l base x‖ ≤ B)
    (hc : ∀ i ∈ Finset.Icc 2 199, ContDiff ℝ (300 : ℕ) (corr i))
    (hcB : ∀ i ∈ Finset.Icc 2 199, ∀ l ≤ 300, ∃ B : ℝ, ∀ x,
      ‖iteratedFDeriv ℝ l (corr i) x‖ ≤ B) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    let ψ (h : ℝ) (z : ST) := graphTrialIndependentSmoothedGraph L base corr
      ((z.1 • rate, acousticScale h δ z.1), z)
    let P (z : ST) := base (L (z.1 • rate, z))
    let Ω := (univ : Set ℝ) ×ˢ Metric.ball (0 : Space) R
    ∃ cap > 0, ∀ h ∈ Ioo (0 : ℝ) cap, ∃ Ψ : ST → ℝ,
      ContDiff ℝ (48 : ℕ) Ψ ∧ EqOn Ψ (ψ h) (Ici (0 : ℝ) ×ˢ univ) ∧
      EqOn Ψ P (Iic (-1 : ℝ) ×ˢ univ) ∧
      ∀ j ≤ (48 : ℕ), ∀ z ∈ Ω, ‖iteratedFDerivWithin ℝ j (Ψ - P) Ω z‖ ≤ ε := by
  classical
  intro ψ P Ω
  obtain ⟨hreg, hbound⟩ := carrierBridge_evaluated_perturbation rate δ L base corr hb hbB hc hcB
  choose C hC hCbd using hbound
  choose B hB hBbd using carrierBridgeCutoff_bound
  let D (j : Fin 49) := ∑ i ∈ Finset.range (j.val + 1),
    (j.val.choose i : ℝ) * B i * C (j.val - i) (by omega)
  have hD (j : Fin 49) : 0 ≤ D j := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB i)) (hC _ _)
  let K : ℝ := 1 + ∑ j : Fin 49, D j
  have hK : 1 ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hD j)
  let cap := min 1 (ε / K) / Real.exp δ
  refine ⟨cap, div_pos (lt_min zero_lt_one (div_pos hε (zero_lt_one.trans_le hK)))
    (Real.exp_pos _), fun h hh ↦ ?_⟩
  let v := ψ h - P
  let Ψ := P + carrierBridgeCutoff * v
  have hv : ContDiff ℝ (48 : ℕ) v := hreg h hh.1
  have hP : ContDiff ℝ (48 : ℕ) P :=
    (hb.of_le (by norm_num)).comp (L.comp (graphTrialSlowArgument rate)).contDiff
  refine ⟨Ψ, hP.add ((carrierBridgeCutoff_smooth.of_le (by simp)).mul hv), ?_, ?_, ?_⟩
  · intro z hz
    have hz' : 1 ≤ 1 + z.1 := le_add_of_nonneg_right hz.1
    simp [Ψ, carrierBridgeCutoff, Real.smoothTransition.one_of_one_le hz', v]
  · intro z hz
    have hz' : 1 + z.1 ≤ 0 := by linarith only [show z.1 ≤ -1 from hz.1]
    simp [Ψ, carrierBridgeCutoff, Real.smoothTransition.zero_of_nonpos hz']
  · intro j hj z hz
    have hΩ : IsOpen Ω := isOpen_univ.prod Metric.isOpen_ball
    rw [show Ψ - P = carrierBridgeCutoff * v from add_sub_cancel_left _ _,
      iteratedFDerivWithin_eq_iteratedFDeriv (f := carrierBridgeCutoff * v) hΩ.uniqueDiffOn
        (((carrierBridgeCutoff_smooth.of_le (by simp)).mul (hv.of_le (Nat.cast_le.mpr hj))).contDiffAt) hz]
    by_cases ht : z.1 < -1
    · have he : carrierBridgeCutoff * v =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
        filter_upwards [continuous_fst.continuousAt (Iio_mem_nhds ht)] with q hq
        have hq' : 1 + q.1 ≤ 0 := by linarith only [show q.1 < -1 from hq]
        simp [carrierBridgeCutoff, Real.smoothTransition.zero_of_nonpos hq']
      rw [(he.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]
      cases j with
      | zero => simpa only [norm_iteratedFDeriv_zero, norm_zero] using hε.le
      | succ j => simpa only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero] using hε.le
    · let H := acousticScale h δ z.1
      have hH₀ : 0 ≤ H := mul_nonneg hh.1.le (Real.exp_pos _).le
      have hH : H ≤ min 1 (ε / K) := calc
        H ≤ h * Real.exp δ := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hδ (show 0 ≤ z.1 + 1 by linarith only [le_of_not_gt ht])] )) hh.1.le
        _ ≤ _ := (le_div_iff₀ (Real.exp_pos δ)).mp hh.2.le
      have hH₁ := hH.trans (min_le_left ..)
      let k : Fin 49 := ⟨j, by omega⟩
      calc
        _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i carrierBridgeCutoff z‖ * ‖iteratedFDeriv ℝ (j - i) v z‖ :=
          norm_iteratedFDeriv_mul_le (carrierBridgeCutoff_smooth.of_le (by simp)) hv z (Nat.cast_le.mpr hj)
        _ ≤ D k * H ^ 2 := by
          dsimp only [D, k]
          rw [Finset.sum_mul]
          apply Finset.sum_le_sum
          intro i hi
          change (j.choose i : ℝ) * _ * _ ≤ (j.choose i : ℝ) * B i * C (j - i) _ * H ^ 2
          rw [mul_assoc ((j.choose i : ℝ) * B i)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hBbd i z) (Nat.cast_nonneg _))
            (hCbd (j - i) (by omega) h hh.1 z hH₁) (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (hB i))
        _ ≤ K * H := mul_le_mul
          ((Finset.single_le_sum (fun j _ ↦ hD j) (Finset.mem_univ k)).trans (le_add_of_nonneg_left zero_le_one))
          (by rw [pow_two]; exact mul_le_of_le_one_right hH₀ hH₁) (sq_nonneg _) (zero_le_one.trans hK)
        _ ≤ ε := by
          rw [mul_comm]
          exact (le_div_iff₀ (zero_lt_one.trans_le hK)).mp (hH.trans (min_le_right ..))

/-- The reflected coefficients used in the realized graph give the early-time
extension with reference profile `a,y ↦ base (a • rate,y)` on the ball. -/
theorem exists_graph_carrier_ball_early_time_extension
    (rate : E) (e : G ≃L[ℝ] E × Space) {δ r R ε : ℝ} (hδ : 0 ≤ δ) (hrR : r ≤ R)
    (hε : 0 < ε) (base : E × Space → ℝ) (corr : ℕ → E × Space → ℝ)
    (he : EqOn (trialBallCoefficientExtension e 2060 R base ∘ e.symm) base (trialBallDomain E R))
    (hreg : ∀ i ∈ insert 0 (Finset.Icc 2 199), ContDiff ℝ (1101 : ℕ)
      (trialGraphCoefficient (trialBallCoefficientExtension e 2060 R base)
        (fun l ↦ trialBallCoefficientExtension e (trialPhaseBallOrder l) R (corr l)) i))
    (hbd : ∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ j ≤ 1101, ∃ C : ℝ, ∀ x,
      ‖iteratedFDeriv ℝ j (trialGraphCoefficient (trialBallCoefficientExtension e 2060 R base)
        (fun l ↦ trialBallCoefficientExtension e (trialPhaseBallOrder l) R (corr l)) i) x‖ ≤ C) :
    let ψ (h : ℝ) (z : ST) := graphTrialIndependentSmoothedGraph (graphTrialBallGraphChart e)
      (trialBallCoefficientExtension e 2060 R base)
      (fun l ↦ trialBallCoefficientExtension e (trialPhaseBallOrder l) R (corr l))
      ((z.1 • rate, acousticScale h δ z.1), z)
    let Ω := (univ : Set ℝ) ×ˢ Metric.ball (0 : Space) r
    ∃ cap > 0, ∀ h ∈ Ioo (0 : ℝ) cap, ∃ Ψ : ST → ℝ,
      ContDiff ℝ (48 : ℕ) Ψ ∧ EqOn Ψ (ψ h) (Ici (0 : ℝ) ×ˢ univ) ∧
      ∀ j ≤ (48 : ℕ), ∀ z ∈ Ω,
        ‖iteratedFDerivWithin ℝ j (Ψ - fun q ↦ base (q.1 • rate, q.2)) Ω z‖ ≤ ε := by
  intro ψ Ω
  let B := trialBallCoefficientExtension e 2060 R base
  let c l := trialBallCoefficientExtension e (trialPhaseBallOrder l) R (corr l)
  have hb : ContDiff ℝ (1101 : ℕ) B := by
    simpa only [trialGraphCoefficient, ite_true] using hreg 0 (Finset.mem_insert_self ..)
  have hbB : ∀ j ≤ 1101, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ j B x‖ ≤ C := by
    simpa only [trialGraphCoefficient, ite_true] using hbd 0 (Finset.mem_insert_self ..)
  have hn (i : ℕ) (hi : i ∈ Finset.Icc 2 199) : i ≠ 0 := by
    have := (Finset.mem_Icc.mp hi).1
    omega
  obtain ⟨cap, hcap, h⟩ := exists_graph_carrier_early_time_extension rate hδ
    (graphTrialBallGraphChart e) B c hb hbB (fun i hi ↦ by
      have hg : ContDiff ℝ (1101 : ℕ) (c i) := by
        simpa only [trialGraphCoefficient, if_neg (hn i hi)] using hreg i (Finset.mem_insert_of_mem hi)
      exact hg.of_le (by norm_num)) (fun i hi j hj ↦ by
      simpa only [trialGraphCoefficient, if_neg (hn i hi)] using
        hbd i (Finset.mem_insert_of_mem hi) j (by omega)) hε r
  refine ⟨cap, hcap, fun h₀ hh ↦ ?_⟩
  obtain ⟨Ψ, hs, ht, _, hnear⟩ := h h₀ hh
  refine ⟨Ψ, hs, ht, fun j hj z hz ↦ ?_⟩
  have heq : EqOn (Ψ - fun q : ST ↦ base (q.1 • rate, q.2))
      (Ψ - fun q : ST ↦ B (graphTrialBallGraphChart e (q.1 • rate, q))) Ω := by
    intro q hq
    have hq' : (q.1 • rate, q.2) ∈ trialBallDomain E R :=
      ⟨mem_univ _, Metric.ball_subset_closedBall ((Metric.ball_subset_ball hrR) hq.2)⟩
    change Ψ q - base (q.1 • rate, q.2) = Ψ q - B (e.symm (q.1 • rate, q.2))
    exact congrArg (Ψ q - ·) (he hq').symm
  rw [iteratedFDerivWithin_congr heq hz]
  exact hnear j hj z hz

end Graph

section Source

open scoped ENNReal

local notation "E₀" => WithLp 2 ST
local notation "liftST" => (ContinuousLinearEquiv.symm (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space))

private theorem carrierBridge_fourier_source_jet (F : SchwartzMap E₀ ℂ) (P : ℂ →L[ℝ] ℝ)
    {j : ℕ} (hj : j ≤ 40) :
    let f := P ∘ F ∘ liftST
    MemLp (iteratedFDeriv ℝ j f) 2 volume ∧
    lpNorm (iteratedFDeriv ℝ j f) 2 volume ≤
      (‖P‖ * ‖(liftST : ST →L[ℝ] E₀)‖ ^ j *
        ((Module.finrank ℝ E₀ : ℝ) ^ j * (2 * Real.pi) ^ j)) * ‖carrierSchwartzWeightedFourier F‖ := by
  intro f
  have hF := Lp.memLp (carrierSchwartzWeightedFourier F)
  have hW := hF.ae_eq (carrier_schwartz_weighted_fourier_ae F)
  have hnorm : ‖hW.toLp _‖ = ‖carrierSchwartzWeightedFourier F‖ := by
    congr 1
    apply Lp.ext
    exact (MemLp.coeFn_toLp hW).trans (carrier_schwartz_weighted_fourier_ae F).symm
  obtain ⟨hm, hb⟩ := memLp_iteratedFDeriv_and_lpNorm_le_carrier_weighted_fourier F hj hW
  let g (x : ST) := ‖iteratedFDeriv ℝ j F (liftST x)‖
  have he : MeasurePreserving (liftST : ST → E₀) volume volume := WithLp.volume_preserving_toLp ℝ Space
  have hg : MemLp g 2 volume := hm.norm.comp_measurePreserving he
  let c := ‖P‖ * ‖(liftST : ST →L[ℝ] E₀)‖ ^ j
  have hc : 0 ≤ c := mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
  have ha (x : ST) : ‖iteratedFDeriv ℝ j f x‖ ≤ (c • g) x := by
    let L : ST →L[ℝ] E₀ := liftST
    have hs : ContDiff ℝ ∞ (F ∘ L) := (F.smooth ⊤).comp L.contDiff
    have hf : f = P ∘ (F ∘ L) := rfl
    rw [hf, P.iteratedFDeriv_comp_left hs.contDiffAt (by simp), Pi.smul_apply, smul_eq_mul]
    refine (P.norm_compContinuousMultilinearMap_le _).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg P)
    rw [L.iteratedFDeriv_comp_right (F.smooth ⊤) _ (by simp)]
    change _ ≤ ‖L‖ ^ j * ‖iteratedFDeriv ℝ j F (L x)‖
    simpa only [mul_comm, Fintype.card_fin, Finset.prod_const, Finset.card_univ] using
      (iteratedFDeriv ℝ j F (L x)).norm_compContinuousLinearMap_le (fun _ ↦ L)
  have hf : ContDiff ℝ ∞ f := P.contDiff.comp ((F.smooth ⊤).comp (ContinuousLinearEquiv.contDiff liftST))
  refine ⟨(hg.const_smul c).mono' (hf.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
    (Eventually.of_forall ha), (lpNorm_mono_real (hg.const_smul c) ha).trans ?_⟩
  have heq : lpNorm g 2 volume = lpNorm (iteratedFDeriv ℝ j F) 2 volume := by
    rw [← toReal_eLpNorm, show g = (fun x ↦ ‖iteratedFDeriv ℝ j F x‖) ∘ liftST from rfl,
      eLpNorm_comp_measurePreserving hm.norm.aestronglyMeasurable he, toReal_eLpNorm,
      lpNorm_norm hm.aestronglyMeasurable]
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hc, heq, ← hnorm]
  change c * _ ≤ c * _ * _
  rw [mul_assoc c]
  exact mul_le_mul_of_nonneg_left hb hc

/-- Section 8.2, step 2 of the proof of Lemma 8.3: multiplication of either real component of a
Schwartz source by a bounded `C^40` normalization costs only the source Fourier `H^40` norm. The
estimate uses restricted measure and needs no support condition at the spatial boundary. The
multiplier can be `(Real.sqrt (physicalGraphSigma p ψ ·))⁻¹` on the region of normalization. -/
theorem graph_carrier_normalized_source_frechet_bound {Ω : Set ST} (hΩ : IsOpen Ω)
    {B : ℝ} (hB : 0 ≤ B) (P : ℂ →L[ℝ] ℝ) : ∃ C ≥ (0 : ℝ), ∀ {s : ST → ℝ},
    ContDiffOn ℝ (40 : ℕ) s Ω →
    (∀ i ≤ 40, ∀ z ∈ Ω, ‖iteratedFDerivWithin ℝ i s Ω z‖ ≤ B) →
    ∀ (F : SchwartzMap E₀ ℂ) j, j ≤ 40 →
      let f : ST → ℝ := fun x ↦ s x * P (F (liftST x))
      MemLp (iteratedFDerivWithin ℝ j f Ω) 2 (volume.restrict Ω) ∧
      lpNorm (iteratedFDerivWithin ℝ j f Ω) 2 (volume.restrict Ω) ≤
        C * ‖carrierSchwartzWeightedFourier F‖ := by
  let L : ST →L[ℝ] E₀ := liftST
  let A (j : ℕ) := ‖P‖ * ‖L‖ ^ j * ((Module.finrank ℝ E₀ : ℝ) ^ j * (2 * Real.pi) ^ j)
  have hA j : 0 ≤ A j := by dsimp [A]; positivity
  let D (j : ℕ) := ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * B * A (j-i)
  have hD j : 0 ≤ D j := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB) (hA _)
  refine ⟨∑ j ∈ Finset.range 41, D j, Finset.sum_nonneg (fun j _ ↦ hD j), ?_⟩
  intro s hs hsB F j hj f
  let u : ST → ℝ := P ∘ F ∘ liftST
  have hu : ContDiff ℝ ∞ u := P.contDiff.comp ((F.smooth ⊤).comp L.contDiff)
  have hu₄₀ : ContDiffOn ℝ (40 : ℕ) u Ω := (hu.of_le (by simp)).contDiffOn
  let μ : Measure ST := volume.restrict Ω
  let T (i : ℕ) : ST → ℝ := ((j.choose i : ℝ) * B) • fun z ↦ ‖iteratedFDeriv ℝ (j-i) u z‖
  have hT (i : ℕ) : MemLp (T i) 2 μ ∧
      lpNorm (T i) 2 μ ≤ (j.choose i : ℝ) * B * A (j-i) * ‖carrierSchwartzWeightedFourier F‖ := by
    obtain ⟨hm, hb⟩ := carrierBridge_fourier_source_jet F P ((Nat.sub_le j i).trans hj)
    have hm' : MemLp (iteratedFDeriv ℝ (j-i) u) 2 μ := hm.mono_measure Measure.restrict_le_self
    refine ⟨hm'.norm.const_smul _, ?_⟩
    dsimp only [T]
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hB),
      lpNorm_norm hm'.aestronglyMeasurable, mul_assoc ((j.choose i : ℝ) * B)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) hB)
    refine (le_trans ?_ hb)
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact ENNReal.toReal_mono hm.eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)
  let g := iteratedFDerivWithin ℝ j f Ω
  have hg : AEStronglyMeasurable g μ :=
    ((hs.mul hu₄₀).continuousOn_iteratedFDerivWithin (Nat.cast_le.mpr hj)
      hΩ.uniqueDiffOn).aestronglyMeasurable hΩ.measurableSet
  have hmajor : MemLp (∑ i ∈ Finset.range (j+1), T i) 2 μ := memLp_finsetSum' _ (fun i _ ↦ (hT i).1)
  have hle : ∀ᵐ z ∂μ, ‖g z‖ ≤ (∑ i ∈ Finset.range (j+1), T i) z := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    rw [Finset.sum_apply]
    refine (norm_iteratedFDerivWithin_mul_le hs hu₄₀ hΩ.uniqueDiffOn hz
      (Nat.cast_le.mpr hj)).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hΩ.uniqueDiffOn
      (hu.contDiffAt.of_le (by simp)) hz]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hsB i (by have := Finset.mem_range.mp hi; omega) z hz) (Nat.cast_nonneg _)) (norm_nonneg _)
  refine ⟨hmajor.mono' hg hle, ?_⟩
  calc
    lpNorm g 2 μ ≤ lpNorm (∑ i ∈ Finset.range (j+1), T i) 2 μ := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono hmajor.eLpNorm_ne_top (eLpNorm_mono_ae_real hg hle)
    _ ≤ ∑ i ∈ Finset.range (j+1), lpNorm (T i) 2 μ := lpNorm_sum_le (fun i _ ↦ (hT i).1) (by norm_num)
    _ ≤ D j * ‖carrierSchwartzWeightedFourier F‖ := by
      dsimp only [D]
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦ (hT i).2
    _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ ↦ hD i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))) (norm_nonneg _)

open private jetRadicand jetSlope contDiff_jetRadicand contDiff_jetSlope
  jetRadicand_eq_physical jetSlope_eq_physical from NLW.Acoustic.GraphTrialEvaluatedTest

local notation "Q" => ℝ × (Space × (ST →L[ℝ] ℝ))

/-- Corollary 6.7(iii): a common positive slope and radicand margin, together with joint bounds on
the graph through order 41, yield the bounded normalization jets required for the order-40 source
estimate. The constants are uniform in the family of graphs, and no bound on the absolute time is
used. -/
theorem exists_graph_carrier_inverse_density_jet_bound (p : ℕ) {R M e d : ℝ}
    (he : 0 < e) (hd : 0 < d) :
    ∃ B ≥ (0 : ℝ), ∀ {Ω : Set ST}, IsOpen Ω → ∀ {ψ : ST → ℝ},
      ContDiffOn ℝ (41 : ℕ) ψ Ω →
      (∀ j ≤ 41, ∀ z ∈ Ω, ‖iteratedFDerivWithin ℝ j ψ Ω z‖ ≤ M) →
      (∀ z ∈ Ω, ‖z.2‖ ≤ R ∧ e ≤ phaseGraphSlope 1 ψ z ∧ d ≤ physicalGraphRadicand ψ z) →
      let s (z : ST) := (Real.sqrt (physicalGraphSigma p ψ z))⁻¹
      ContDiffOn ℝ (40 : ℕ) s Ω ∧ ∀ i ≤ 40, ∀ z ∈ Ω,
        ‖iteratedFDerivWithin ℝ i s Ω z‖ ≤ B := by
  let α : ℝ := 2 / ((p : ℝ) - 1)
  let K : Set Q := Metric.closedBall 0 (max R M) ∩ {q | e ≤ jetSlope q.2 ∧ d ≤ jetRadicand q.2}
  let U : Set Q := {q | 0 < jetSlope q.2 ∧ 0 < jetRadicand q.2}
  let s₀ (q : Q) := (Real.sqrt (trialDensitySigma α q.1
    (Real.sqrt (jetRadicand q.2) / jetSlope q.2) (jetSlope q.2)))⁻¹
  have hws : ContDiff ℝ ∞ (fun q : Q ↦ jetSlope q.2) := contDiff_jetSlope.comp contDiff_snd
  have hrs : ContDiff ℝ ∞ (fun q : Q ↦ jetRadicand q.2) := contDiff_jetRadicand.comp contDiff_snd
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    ((isClosed_le continuous_const hws.continuous).inter (isClosed_le continuous_const hrs.continuous))
  have hU : IsOpen U := (isOpen_lt continuous_const hws.continuous).inter
    (isOpen_lt continuous_const hrs.continuous)
  have hKU : K ⊆ U := fun q hq ↦ ⟨he.trans_le hq.2.1, hd.trans_le hq.2.2⟩
  have hsm : ContDiffOn ℝ ∞ s₀ U := by
    intro q hq
    have hw : 0 < jetSlope q.2 := hq.1
    have hr : 0 < jetRadicand q.2 := hq.2
    have ht := div_pos (Real.sqrt_pos.2 hr) hw
    have hc := (hrs.contDiffAt.sqrt hr.ne').div hws.contDiffAt hw.ne'
    have hp := Real.rpow_pos_of_pos ht (2 + 2 * α)
    have hx : ContDiffAt ℝ ∞ (fun q : Q ↦ Real.exp (-2 * (1-α) * q.1)) q :=
      (contDiffAt_const.mul contDiffAt_fst).exp
    have hpos := mul_pos (mul_pos (Real.exp_pos (-2 * (1-α) * q.1)) hp) hw
    exact ((((hx.mul (hc.rpow_const_of_ne ht.ne')).mul hws.contDiffAt).sqrt hpos.ne').inv
      (Real.sqrt_pos.2 hpos).ne').contDiffWithinAt
  have hbd (i : Fin 41) : ∃ C : ℝ, ∀ q ∈ K, ‖iteratedFDerivWithin ℝ i.val s₀ U q‖ ≤ C := by
    have hc := hsm.continuousOn_iteratedFDerivWithin (m := i.val) (by simp) hU.uniqueDiffOn
    have hn : ContinuousOn (fun q ↦ ‖iteratedFDerivWithin ℝ i.val s₀ U q‖) U := by
      with_unfolding_all exact ContinuousOn.norm (f := iteratedFDerivWithin ℝ i.val s₀ U) hc
    obtain ⟨C, hC⟩ := hK.bddAbove_image (hn.mono hKU)
    exact ⟨C, fun q hq ↦ hC (mem_image_of_mem _ hq)⟩
  choose C hC using hbd
  let A := ∑ i : Fin 41, max 0 (C i)
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ le_max_left ..
  let D := max 1 (max M ‖ContinuousLinearMap.snd ℝ ℝ Space‖)
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨((Nat.factorial 40 : ℕ) : ℝ) * A * D ^ 40, by positivity, ?_⟩
  intro Ω hΩ ψ hψ hψB hm s
  let J : ST → Q := fun z ↦ (ψ z, z.2, fderiv ℝ ψ z)
  have hf : ContDiffOn ℝ (40 : ℕ) (fderiv ℝ ψ) Ω := by
    have hf := hψ.fderivWithin hΩ.uniqueDiffOn (show (40 : ℕ∞ω) + 1 ≤ (41 : ℕ) by norm_num)
    exact hf.congr fun z hz ↦ (fderivWithin_of_mem_nhds (hΩ.mem_nhds hz)).symm
  have hJ : ContDiffOn ℝ (40 : ℕ) J Ω :=
    (hψ.of_le (by norm_num)).prodMk (contDiff_snd.contDiffOn.prodMk hf)
  have hψ₁ (z : ST) (hz : z ∈ Ω) : ‖fderiv ℝ ψ z‖ ≤ M := by
    have h := hψ.contDiffAt (hΩ.mem_nhds hz) |>.of_le (show (1 : ℕ∞ω) ≤ 41 by norm_num)
    simpa only [iteratedFDerivWithin_eq_iteratedFDeriv hΩ.uniqueDiffOn h hz,
      norm_iteratedFDeriv_one] using hψB 1 (by decide) z hz
  have hdiff (z : ST) (hz : z ∈ Ω) : DifferentiableAt ℝ ψ z :=
    (hψ.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by norm_num)
  have hJK : MapsTo J Ω K := by
    intro z hz
    obtain ⟨hx, hw, hr⟩ := hm z hz
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_prod_le_iff, norm_prod_le_iff]
      exact ⟨(by simpa only [norm_iteratedFDerivWithin_zero] using hψB 0 (by decide) z hz
        : ‖ψ z‖ ≤ M).trans (le_max_right ..), hx.trans (le_max_left ..),
        (hψ₁ z hz).trans (le_max_right ..)⟩
    · change e ≤ jetSlope (z.2, fderiv ℝ ψ z) ∧ d ≤ jetRadicand (z.2, fderiv ℝ ψ z)
      rw [jetSlope_eq_physical, jetRadicand_eq_physical (hdiff z hz)]
      exact ⟨hw, hr⟩
  have hJU : MapsTo J Ω U := fun z hz ↦ hKU (hJK hz)
  have heq : EqOn s (s₀ ∘ J) Ω := by
    intro z hz
    dsimp only [s, s₀, J, Function.comp_apply, physicalGraphSigma]
    rw [jetSlope_eq_physical, jetRadicand_eq_physical (hdiff z hz)]
  have hs : ContDiffOn ℝ (40 : ℕ) (s₀ ∘ J) Ω := (hsm.of_le (by simp)).comp hJ hJU
  refine ⟨hs.congr heq, fun i hi z hz ↦ ?_⟩
  rw [iteratedFDerivWithin_congr heq hz]
  have hJbd (j : ℕ) (hj₀ : 1 ≤ j) (hj : j ≤ i) :
      ‖iteratedFDerivWithin ℝ j J Ω z‖ ≤ D ^ j := by
    have hj₄₀ : (j : ℕ∞ω) ≤ 40 := Nat.cast_le.mpr (hj.trans hi)
    have hjψ : (j : ℕ∞ω) ≤ 41 := Nat.cast_le.mpr (hj.trans (hi.trans (by decide)))
    have hloc := hΩ.mem_nhds hz
    have hψa := hψ.contDiffAt hloc
    have hfa := hf.contDiffAt hloc
    have hsa : ContDiffAt ℝ (j : ℕ∞ω) (Prod.snd : ST → Space) z := contDiffAt_snd
    have hJj := (hJ.contDiffAt hloc).of_le hj₄₀
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hΩ.uniqueDiffOn hJj hz]
    change ‖iteratedFDeriv ℝ j (fun z : ST ↦ (ψ z, z.2, fderiv ℝ ψ z)) z‖ ≤ _
    have hψj := hψa.of_le hjψ
    have hfj := hfa.of_le hj₄₀
    have hψbd : ‖iteratedFDeriv ℝ j ψ z‖ ≤ M := by
      rw [← iteratedFDerivWithin_eq_iteratedFDeriv hΩ.uniqueDiffOn hψj hz]
      exact hψB j (by omega) z hz
    have hfbd : ‖iteratedFDeriv ℝ j (fderiv ℝ ψ) z‖ ≤ M := by
      rw [norm_iteratedFDeriv_fderiv,
        ← iteratedFDerivWithin_eq_iteratedFDeriv hΩ.uniqueDiffOn
          (hψa.of_le (Nat.cast_le.mpr (by omega : j + 1 ≤ 41))) hz]
      exact hψB (j + 1) (by omega) z hz
    have hsbd : ‖iteratedFDeriv ℝ j (Prod.snd : ST → Space) z‖ ≤ ‖ContinuousLinearMap.snd ℝ ℝ Space‖ := by
      let L := ContinuousLinearMap.snd ℝ ℝ Space
      change ‖iteratedFDeriv ℝ j L z‖ ≤ ‖L‖
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      cases l with
      | zero => rw [norm_iteratedFDeriv_one, L.fderiv]
      | succ l =>
        rw [← norm_iteratedFDeriv_fderiv,
          show fderiv ℝ (L : ST → Space) = fun _ ↦ L from funext fun _ ↦ L.fderiv,
          iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
        exact norm_nonneg _
    rw [iteratedFDeriv_prodMk hψj (hsa.prodMk hfj) le_rfl,
      iteratedFDeriv_prodMk hsa hfj le_rfl, ContinuousMultilinearMap.opNorm_prod,
      ContinuousMultilinearMap.opNorm_prod]
    have hM : M ≤ D := (le_max_left ..).trans (le_max_right ..)
    have hL : ‖ContinuousLinearMap.snd ℝ ℝ Space‖ ≤ D := (le_max_right ..).trans (le_max_right ..)
    exact (max_le (hψbd.trans hM) (max_le (hsbd.trans hL) (hfbd.trans hM))).trans
      (le_self_pow₀ hD (by omega))
  exact (norm_iteratedFDerivWithin_comp_le (hsm.of_le (show (40 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)) hJ
    (Nat.cast_le.mpr hi) hU.uniqueDiffOn hΩ.uniqueDiffOn hJU hz (C := A) (D := D)
    (fun j hj ↦ (hC ⟨j, by omega⟩ _ (hJK hz)).trans
      ((le_max_right _ _).trans (Finset.single_le_sum (fun k _ ↦ le_max_left 0 (C k))
        (Finset.mem_univ (⟨j, by omega⟩ : Fin 41))))) hJbd).trans (by gcongr)

open private acousticMultiIndexWord count_acousticMultiIndexWord from NLW.Acoustic.AcousticTubeRealization

private def carrierBridgeWord (w : List (Fin 4)) (f : ST → ℝ) : ST → ℝ :=
  w.foldr spacetimeBasisPartial f

private theorem carrierBridgeWord_eval {Ω : Set ST} (hΩ : IsOpen Ω) (w : List (Fin 4))
    {f : ST → ℝ} (hf : ContDiffOn ℝ (w.length : ℕ∞ω) f Ω) :
    EqOn (carrierBridgeWord w f) (fun z ↦ iteratedFDeriv ℝ w.length f z
      (fun i ↦ spacetimeBasisDirection (w.get i))) Ω := by
  induction w with
  | nil => intro z hz; exact (iteratedFDeriv_zero_apply _).symm
  | cons i w ih =>
    intro z hz
    let v (j : Fin w.length) := spacetimeBasisDirection (w.get j)
    have hle : (w.length : ℕ∞ω) ≤ ((i :: w).length : ℕ) := Nat.cast_le.mpr (by simp)
    have he : carrierBridgeWord w f =ᶠ[𝓝 z] fun y ↦ iteratedFDeriv ℝ w.length f y v :=
      Filter.mem_of_superset (hΩ.mem_nhds hz) (fun y hy ↦ ih (hf.of_le hle) hy)
    have ha : DifferentiableAt ℝ (iteratedFDeriv ℝ w.length f) z :=
      ((hf.contDiffAt (hΩ.mem_nhds hz)).differentiableAt_iteratedFDeriv
        (Nat.cast_lt.mpr (by simp)))
    have hev := ha.iteratedFDeriv_succ_apply_left' (m := Fin.cons (spacetimeBasisDirection i) v)
    change fderiv ℝ (carrierBridgeWord w f) z (spacetimeBasisDirection i) = _
    rw [(show carrierBridgeWord w f =ᶠ[𝓝 z] fun y ↦ iteratedFDeriv ℝ w.length f y v from he).fderiv_eq]
    have hcons : (fun j : Fin (w.length + 1) ↦ spacetimeBasisDirection ((i :: w).get j)) =
        Fin.cons (spacetimeBasisDirection i) v := by
      funext j
      refine Fin.cases ?_ (fun j ↦ ?_) j
      · rfl
      · simp only [Fin.cons_succ]; rfl
    change _ = iteratedFDeriv ℝ (w.length + 1) f z (fun j ↦ spacetimeBasisDirection ((i :: w).get j))
    rw [hcons]
    simpa only [Fin.tail_cons, Fin.cons_zero] using hev.symm

private theorem carrierBridgeWord_reg {Ω : Set ST} (hΩ : IsOpen Ω) (w : List (Fin 4))
    {f : ST → ℝ} {k : ℕ} (hf : ContDiffOn ℝ ((k + w.length : ℕ) : ℕ∞ω) f Ω) :
    ContDiffOn ℝ (k : ℕ∞ω) (carrierBridgeWord w f) Ω := by
  induction w generalizing k with
  | nil => simpa only [carrierBridgeWord, List.foldr_nil, List.length_nil, Nat.add_zero] using hf
  | cons i w ih =>
    have hv : ContDiffOn ℝ ((k+1 : ℕ) : ℕ∞ω) (carrierBridgeWord w f) Ω :=
      ih (by simpa only [List.length_cons, Nat.add_right_comm k 1 w.length, Nat.add_assoc] using hf)
    have hd := hv.fderivWithin (m := (k : ℕ∞ω)) hΩ.uniqueDiffOn (by simp [Nat.cast_add])
    exact (hd.clm_apply contDiffOn_const).congr fun z hz ↦
      congrArg (fun L : ST →L[ℝ] ℝ ↦ L (spacetimeBasisDirection i))
        (fderivWithin_of_mem_nhds (hΩ.mem_nhds hz)).symm

private theorem carrierBridgeWord_perm {Ω : Set ST} (hΩ : IsOpen Ω) {w v : List (Fin 4)}
    (hp : w.Perm v) {f : ST → ℝ} (hf : ContDiffOn ℝ (w.length : ℕ∞ω) f Ω) :
    EqOn (carrierBridgeWord w f) (carrierBridgeWord v f) Ω := by
  induction hp with
  | nil => exact fun _ _ ↦ rfl
  | cons i hp ih =>
    intro z hz
    have he := ih (hf.of_le (Nat.cast_le.mpr (by simp)))
    exact congrArg (fun L : ST →L[ℝ] ℝ ↦ L (spacetimeBasisDirection i))
      (show _ =ᶠ[𝓝 z] _ from Filter.mem_of_superset (hΩ.mem_nhds hz) he).fderiv_eq
  | swap i j w =>
    intro z hz
    let g := carrierBridgeWord w f
    have hg := (carrierBridgeWord_reg hΩ w (k := 2) (by
      simpa only [List.length_cons, Nat.add_comm 2, Nat.add_assoc] using hf)).contDiffAt (hΩ.mem_nhds hz)
    have hD (a b : Fin 4) : spacetimeBasisPartial a (spacetimeBasisPartial b g) z =
        fderiv ℝ (fderiv ℝ g) z (spacetimeBasisDirection a) (spacetimeBasisDirection b) := by
      have hd := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
      exact congrArg (fun L : ST →L[ℝ] ℝ ↦ L (spacetimeBasisDirection a))
        (((ContinuousLinearMap.apply ℝ ℝ (spacetimeBasisDirection b)).hasFDerivAt).comp z hd).fderiv
    change spacetimeBasisPartial j (spacetimeBasisPartial i g) z =
      spacetimeBasisPartial i (spacetimeBasisPartial j g) z
    rw [hD, hD]
    exact (hg.isSymmSndFDerivAt (by norm_num)).eq _ _
  | trans h₁ _ ih₁ ih₂ =>
    exact (ih₁ hf).trans (ih₂ (by rwa [← h₁.length_eq]))

private theorem carrierBridgeWord_length {k : ℕ} (a : AcousticMultiIndex k) :
    (acousticMultiIndexWord a).length = a.order := by
  unfold acousticMultiIndexWord AcousticMultiIndex.order
  simp only [List.length_append, List.length_replicate, Fin.sum_univ_four]

private theorem carrierBridgeWord_successor {k : ℕ} {Ω : Set ST} (hΩ : IsOpen Ω)
    {f : ST → ℝ} (hf : ContDiffOn ℝ (k : ℕ∞ω) f Ω)
    {a b : AcousticMultiIndex k} {i : Fin 4} (h : a.IsSuccessor b i) :
    EqOn (spacetimeBasisPartial i (carrierBridgeWord (acousticMultiIndexWord a) f))
      (carrierBridgeWord (acousticMultiIndexWord b) f) Ω := by
  have hp : (i :: acousticMultiIndexWord a).Perm (acousticMultiIndexWord b) := by
    apply List.perm_iff_count.mpr
    intro j
    rw [List.count_cons, count_acousticMultiIndexWord, count_acousticMultiIndexWord, h j]
    by_cases he : j = i
    · subst j; simp [Nat.add_comm]
    · simp [he, Ne.symm he]
  exact carrierBridgeWord_perm hΩ hp (hf.of_le (Nat.cast_le.mpr
    (hp.length_eq.trans_le ((carrierBridgeWord_length b).trans_le b.property))))

private theorem carrierBridge_classical_parts {I : Set ℝ} {B : Set Space}
    (hΩ : IsOpen (I ×ˢ B)) {u v : ST → ℝ} (i : Fin 4)
    (hu : DifferentiableOn ℝ u (I ×ˢ B)) (hv : EqOn (spacetimeBasisPartial i u) v (I ×ˢ B))
    (huL : MemLp u 2 (volume.restrict (I ×ˢ B))) (hvL : MemLp v 2 (volume.restrict (I ×ˢ B))) :
    AcousticSegmentIBP (I ×ˢ B) i (huL.toLp u) (hvL.toLp v) := by
  intro φ hφ hc hsub
  let Ω := I ×ˢ B
  let D := spacetimeBasisPartial i
  have hφL : MemLp φ 2 (volume.restrict Ω) := hφ.continuous.memLp_of_hasCompactSupport hc
  have hcD : HasCompactSupport (D φ) := hc.fderiv_apply ℝ _
  have hφD : MemLp (D φ) 2 (volume.restrict Ω) :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport hcD
  have hφsupp : support φ ⊆ Ω := (subset_tsupport _).trans hsub
  have hDsupp : support (D φ) ⊆ Ω :=
    (subset_tsupport _).trans ((tsupport_fderiv_apply_subset ℝ (f := φ) (spacetimeBasisDirection i)).trans hsub)
  have hL : (fun z ↦ D u z * φ z) =ᵐ[volume.restrict Ω] (fun z ↦ v z * φ z) :=
    (ae_restrict_mem hΩ.measurableSet).mono fun z hz ↦ congrArg (· * φ z) (hv hz)
  have hI₁ : Integrable (fun z ↦ D u z * φ z) volume := by
    apply (integrableOn_iff_integrable_of_support_subset (fun z hz ↦ ?_)).mp
      ((hvL.integrable_mul hφL).congr hL.symm)
    exact hφsupp (fun he ↦ hz (by simp [he]))
  have hI₂ : Integrable (fun z ↦ u z * D φ z) volume := by
    apply (integrableOn_iff_integrable_of_support_subset (fun z hz ↦ ?_)).mp
      (huL.integrable_mul hφD)
    exact hDsupp (fun he ↦ hz (by simp [he]))
  have hI₃ : Integrable (fun z ↦ u z * φ z) volume := by
    apply (integrableOn_iff_integrable_of_support_subset (fun z hz ↦ ?_)).mp
      (huL.integrable_mul hφL)
    exact hφsupp (fun he ↦ hz (by simp [he]))
  letI graphCarrierInverseBridge_volumeHaar : Measure.IsAddHaarMeasure (volume : Measure ST) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure Space)
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure ST))
    (f := u) (g := φ) (v := spacetimeBasisDirection i) hI₁ hI₂ hI₃
    (fun z hz ↦ (hu z (hsub hz)).differentiableAt (hΩ.mem_nhds (hsub hz)))
    (fun z _ ↦ hφ.differentiable (by simp) z)
  change (∫ z, (huL.toLp u) z * D φ z ∂volume.restrict Ω) =
    -∫ z, (hvL.toLp v) z * φ z ∂volume.restrict Ω
  calc
    _ = ∫ z, u z * D φ z ∂volume.restrict Ω :=
      integral_congr_ae ((MemLp.coeFn_toLp huL).mono fun z hz ↦ congrArg (· * D φ z) hz)
    _ = ∫ z, u z * D φ z ∂(volume : Measure ST) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦
        mul_eq_zero_of_right _ (notMem_support.mp (fun h ↦ hz (hDsupp h)))
    _ = -∫ z, D u z * φ z ∂(volume : Measure ST) := hibp
    _ = -∫ z, D u z * φ z ∂volume.restrict Ω := congrArg Neg.neg
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz ↦
        mul_eq_zero_of_right _ (notMem_support.mp (fun h ↦ hz (hφsupp h))))).symm
    _ = _ := by
      congr 1
      refine integral_congr_ae (hL.trans ?_)
      exact (MemLp.coeFn_toLp hvL).mono fun z hz ↦ congrArg (· * φ z) hz.symm

/-- Classical `C^k` functions with square-integrable Fréchet jets on an open
cylinder supply the weak multiindex jet used by the time-line inverse. -/
theorem exists_acousticSegmentJet_of_frechet {I : Set ℝ} {B : Set Space} (hΩ : IsOpen (I ×ˢ B))
    (k : ℕ) : ∃ C ≥ (0 : ℝ), ∀ {f : ST → ℝ}, ContDiffOn ℝ (k : ℕ∞ω) f (I ×ˢ B) →
      ∀ {M : ℝ}, 0 ≤ M →
      (∀ j ≤ k, MemLp (iteratedFDerivWithin ℝ j f (I ×ˢ B)) 2 (volume.restrict (I ×ˢ B)) ∧
        lpNorm (iteratedFDerivWithin ℝ j f (I ×ˢ B)) 2 (volume.restrict (I ×ˢ B)) ≤ M) →
      ∃ F : AcousticSegmentJet k I B,
        (∀ a b i, AcousticMultiIndex.IsSuccessor a b i → AcousticSegmentIBP (I ×ˢ B) i (F a) (F b)) ∧
        (F (AcousticMultiIndex.zero k) : ST → ℝ) =ᵐ[volume.restrict (I ×ˢ B)] f ∧
        ‖F‖ ≤ C * M := by
  classical
  let Ω := I ×ˢ B
  let μ : Measure ST := volume.restrict Ω
  let w (a : AcousticMultiIndex k) := acousticMultiIndexWord a
  let C (a : AcousticMultiIndex k) := ∏ i : Fin (w a).length, ‖spacetimeBasisDirection ((w a).get i)‖
  have hC (a : AcousticMultiIndex k) : 0 ≤ C a := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨Real.sqrt (∑ a, C a ^ 2), Real.sqrt_nonneg _, fun {f} hf {M} hM hb ↦ ?_⟩
  let u (a : AcousticMultiIndex k) := carrierBridgeWord (w a) f
  have hw (a : AcousticMultiIndex k) : (w a).length ≤ k :=
    (carrierBridgeWord_length a).trans_le a.property
  have hreg (a : AcousticMultiIndex k) : ContinuousOn (u a) Ω :=
    (carrierBridgeWord_reg hΩ (w a) (k := 0)
      (by simpa only [Nat.zero_add] using hf.of_le (Nat.cast_le.mpr (hw a)))).continuousOn
  let g (a : AcousticMultiIndex k) := iteratedFDerivWithin ℝ (w a).length f Ω
  have hdom (a : AcousticMultiIndex k) : ∀ᵐ z ∂μ, ‖u a z‖ ≤
      (C a • fun z ↦ ‖g a z‖) z := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    have hfa := hf.of_le (Nat.cast_le.mpr (hw a))
    change ‖carrierBridgeWord (w a) f z‖ ≤ _
    rw [carrierBridgeWord_eval hΩ (w a) hfa hz]
    change ‖iteratedFDeriv ℝ (w a).length f z _‖ ≤ C a * ‖g a z‖
    dsimp only [g]
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hΩ.uniqueDiffOn (hfa.contDiffAt (hΩ.mem_nhds hz)) hz,
      mul_comm]
    exact ContinuousMultilinearMap.le_opNorm _ _
  have hu (a : AcousticMultiIndex k) : MemLp (u a) 2 μ :=
    (((hb _ (hw a)).1.norm).const_smul _).mono' ((hreg a).aestronglyMeasurable hΩ.measurableSet) (hdom a)
  let F : AcousticSegmentJet k I B := WithLp.toLp 2 fun a ↦ (hu a).toLp _
  refine ⟨F, ?_, ?_, ?_⟩
  · intro a b i hab
    have ha : 1 + (w a).length ≤ k := by
      have hperm : (i :: w a).Perm (w b) := by
        apply List.perm_iff_count.mpr
        intro j
        rw [List.count_cons, count_acousticMultiIndexWord, count_acousticMultiIndexWord, hab j]
        by_cases hj : j = i
        · subst j; simp [Nat.add_comm]
        · simp [hj, Ne.symm hj]
      have hh := hperm.length_eq.trans_le (hw b)
      simpa [Nat.add_comm] using hh
    exact carrierBridge_classical_parts hΩ i
      ((carrierBridgeWord_reg hΩ (w a) (k := 1) (hf.of_le (Nat.cast_le.mpr ha))).differentiableOn
        (by norm_num)) (carrierBridgeWord_successor hΩ hf hab) (hu a) (hu b)
  · have hz : w (AcousticMultiIndex.zero k) = [] := by
      unfold w acousticMultiIndexWord AcousticMultiIndex.zero
      simp
    exact (MemLp.coeFn_toLp (hu (AcousticMultiIndex.zero k))).trans (by
      simp only [u, hz, carrierBridgeWord, List.foldr_nil]; rfl)
  · have hbound (a : AcousticMultiIndex k) : ‖F a‖ ≤ C a * M := by
      have hm := ((hb _ (hw a)).1.norm).const_smul (C a)
      change ‖(hu a).toLp _‖ ≤ _
      rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (hu a))]
      refine (ENNReal.toReal_mono hm.eLpNorm_ne_top
        (eLpNorm_mono_ae_real (hu a).aestronglyMeasurable (hdom a))).trans ?_
      rw [toReal_eLpNorm, lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (hC a),
        lpNorm_norm (hb _ (hw a)).1.aestronglyMeasurable]
      exact mul_le_mul_of_nonneg_left (hb _ (hw a)).2 (hC a)
    rw [PiLp.norm_eq_of_L2]
    calc
      _ ≤ Real.sqrt (∑ a, (C a * M) ^ 2) := Real.sqrt_le_sqrt
        (Finset.sum_le_sum fun a _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hbound a) _)
      _ = _ := by
        simp_rw [mul_pow]
        rw [← Finset.sum_mul, Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.sqrt_sq hM]

/-- Section 8.2, step 2 of the proof of Lemma 8.3: the real-component density-normalized Schwartz
source is a valid order-40 input to the time-line inverse, with a uniform jet norm bound in terms of
the original source's Fourier norm. -/
theorem exists_graph_carrier_normalized_source_jet (p : ℕ) (R M : ℝ) {e d : ℝ}
    (he : 0 < e) (hd : 0 < d) (P : ℂ →L[ℝ] ℝ) :
    let B := Metric.ball (0 : Space) R
    let Ω := (univ : Set ℝ) ×ˢ B
    ∃ C ≥ (0 : ℝ), ∀ {ψ : ST → ℝ}, ContDiffOn ℝ (41 : ℕ) ψ Ω →
      (∀ j ≤ 41, ∀ z ∈ Ω, ‖iteratedFDerivWithin ℝ j ψ Ω z‖ ≤ M) →
      (∀ z ∈ Ω, e ≤ phaseGraphSlope 1 ψ z ∧ d ≤ physicalGraphRadicand ψ z) →
      ∀ (F : SchwartzMap E₀ ℂ), ∃ U : AcousticSegmentJet 40 univ B,
        (∀ a b i, AcousticMultiIndex.IsSuccessor a b i → AcousticSegmentIBP Ω i (U a) (U b)) ∧
        (U (AcousticMultiIndex.zero 40) : ST → ℝ) =ᵐ[volume.restrict Ω]
          (fun z ↦ (Real.sqrt (physicalGraphSigma p ψ z))⁻¹ * P (F (liftST z))) ∧
        ‖U‖ ≤ C * ‖carrierSchwartzWeightedFourier F‖ := by
  intro B Ω
  have hΩ : IsOpen Ω := isOpen_univ.prod Metric.isOpen_ball
  obtain ⟨b, hb, hσ⟩ := exists_graph_carrier_inverse_density_jet_bound (R := R) (M := M) p he hd
  obtain ⟨A, hA, hjet⟩ := exists_acousticSegmentJet_of_frechet hΩ 40
  obtain ⟨C, hC, hsrc⟩ := graph_carrier_normalized_source_frechet_bound hΩ hb P
  refine ⟨A * C, mul_nonneg hA hC, fun {ψ} hs hB hm F ↦ ?_⟩
  obtain ⟨hsigma, hsigmab⟩ := hσ hΩ hs hB fun z hz ↦
    ⟨le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using
      (show z.2 ∈ Metric.ball (0 : Space) R from hz.2)), hm z hz⟩
  let s (z : ST) := (Real.sqrt (physicalGraphSigma p ψ z))⁻¹
  let f (z : ST) := s z * P (F (liftST z))
  have hf : ContDiffOn ℝ (40 : ℕ) f Ω := hsigma.mul
    (((P.contDiff.comp ((F.smooth ⊤).comp (ContinuousLinearEquiv.contDiff liftST))).of_le
      (show (40 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).contDiffOn)
  obtain ⟨U, hIBP, hU, hn⟩ := hjet hf (mul_nonneg hC (norm_nonneg _)) (hsrc hsigma hsigmab F)
  exact ⟨U, hIBP, hU, hn.trans_eq (by rw [mul_assoc])⟩

end Source

section Reflection

open scoped ENNReal RealInnerProductSpace
open private tendsto_acoustic_test from NLW.Acoustic.AcousticLineExhaustion

/-- Lemma B.3: a bounded smooth approximation on the closed ball can be reflected and passed to a
weak limit on all of spacetime. Only convergence of the zeroth entry against interior tests is
needed to identify the restriction; the higher entries satisfy the ambient weak derivative rows.
This is the limit step, not the construction of the smooth approximations. -/
theorem exists_ambient_acousticJet_of_ball_approximation (k : ℕ) {R : ℝ} (hR : 0 < R) :
    let B := Metric.ball (0 : Space) R
    let Ω := (univ : Set ℝ) ×ˢ B
    let S := trialBallDomain ℝ (Y := Space) R
    ∃ C ≥ (0 : ℝ), ∀ {M : ℝ}, 0 ≤ M → ∀ (f : ℕ → ST → ℝ),
      (∀ n, ContDiffOn ℝ (k : ℕ∞ω) (f n) S) →
      (∀ n j, j ≤ k → eLpNorm (iteratedFDerivWithin ℝ j (f n) S) 2
        (volume.restrict S) ≤ ENNReal.ofReal M) →
      ∀ u : Lp ℝ 2 (volume.restrict Ω),
        (∀ φ : ST → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
          Tendsto (fun n ↦ ∫ z, f n z * φ z ∂volume.restrict Ω) atTop
            (𝓝 (∫ z, u z * φ z ∂volume.restrict Ω))) →
        ∃ U : AcousticSegmentJet k univ (univ : Set Space),
          (∀ a b i, AcousticMultiIndex.IsSuccessor a b i →
            AcousticSegmentIBP (univ : Set ST) i (U a) (U b)) ∧
          (U (AcousticMultiIndex.zero k) : ST → ℝ) =ᵐ[volume.restrict Ω] u ∧
          ‖U‖ ≤ C * M := by
  classical
  intro B Ω S
  let T := (univ : Set ℝ) ×ˢ (univ : Set Space)
  have hT : T = (univ : Set ST) := univ_prod_univ
  obtain ⟨A, hA, hcl⟩ := exists_acousticSegmentJet_of_frechet (I := (univ : Set ℝ))
    (B := (univ : Set Space)) (isOpen_univ.prod isOpen_univ) k
  obtain ⟨D, hD⟩ := trialBallReflection_l2 k hR
  let E : ℝ := (D : ℝ) * (k + 1 : ℕ)
  have hE : 0 ≤ E := by positivity
  refine ⟨A * E, mul_nonneg hA hE, fun {M} hM f hf hfb u hu ↦ ?_⟩
  let F n := trialBallReflection k R (reflectionCollarWidth k R) (f n)
  have hF (n : ℕ) : ContDiff ℝ (k : ℕ∞ω) (F n) := (hD _ (hf n)).1
  have heq (n : ℕ) : EqOn (F n) (f n) S := (hD _ (hf n)).2.1
  have hL (n j : ℕ) (hj : j ≤ k) :
      eLpNorm (iteratedFDerivWithin ℝ j (F n) T) 2 (volume.restrict T) ≤ ENNReal.ofReal (E * M) := by
    rw [hT, Measure.restrict_univ, iteratedFDerivWithin_univ]
    refine ((hD _ (hf n)).2.2.2 j hj).trans ?_
    calc
      _ ≤ (D : ℝ≥0∞) * ∑ _l : Fin (k + 1), ENNReal.ofReal M :=
        mul_le_mul_right (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (k+1))))
          fun l _ ↦ hfb n l (Nat.le_of_lt_succ l.isLt)) (D : ℝ≥0∞)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [E]
        rw [ENNReal.ofReal_mul (mul_nonneg D.coe_nonneg (Nat.cast_nonneg _)),
          ENNReal.ofReal_mul D.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast, mul_assoc]
  have hLm (n j : ℕ) (hj : j ≤ k) :
      MemLp (iteratedFDerivWithin ℝ j (F n) T) 2 (volume.restrict T) ∧
      lpNorm (iteratedFDerivWithin ℝ j (F n) T) 2 (volume.restrict T) ≤ E * M := by
    have hsm : AEStronglyMeasurable (iteratedFDerivWithin ℝ j (F n) T) (volume.restrict T) :=
      ((hF n).contDiffOn.continuousOn_iteratedFDerivWithin (Nat.cast_le.mpr hj)
      (by rw [hT]; exact uniqueDiffOn_univ : UniqueDiffOn ℝ T)).aestronglyMeasurable
      (by rw [hT]; exact MeasurableSet.univ)
    refine ⟨(memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mpr
      ((hL n j hj).trans_lt ENNReal.ofReal_lt_top), ?_⟩
    rw [← toReal_eLpNorm, ← ENNReal.toReal_ofReal (mul_nonneg hE hM)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hL n j hj)
  choose U hIBP hzero hnorm using fun n ↦ hcl (hF n).contDiffOn (mul_nonneg hE hM) (hLm n)
  obtain ⟨g, V, hg, hga, hV, hweak⟩ := exists_weak_limit_of_eventually_norm_le
    (Eventually.of_forall hnorm : ∀ᶠ n in atTop, ‖U n‖ ≤ A * (E * M))
  haveI graphCarrierInverseBridge_limitNeBot : g.NeBot := hg
  refine ⟨V, ?_, ?_, hV.trans_eq (mul_assoc A E M).symm⟩
  · intro a b i hi
    exact acousticSegmentIBP_of_tendsto_weak hweak
      (Eventually.of_forall fun n ↦ by simpa only [← hT] using hIBP n a b i hi)
  · let a := AcousticMultiIndex.zero k
    have hΩ : IsOpen Ω := isOpen_univ.prod Metric.isOpen_ball
    have hμ : volume.restrict Ω ≤ volume.restrict T :=
      Measure.restrict_mono_set _ (by rw [hT]; exact subset_univ _)
    have hloc : LocallyIntegrable (V a : ST → ℝ) (volume.restrict Ω) :=
      ((Lp.memLp (V a)).mono_measure hμ).locallyIntegrable one_le_two
    have hlu := (Lp.memLp u).locallyIntegrable one_le_two
    have hl : LocallyIntegrableOn (fun z ↦ V a z - u z) Ω volume :=
      locallyIntegrableOn_of_locallyIntegrable_restrict (hloc.sub hlu)
    have he : ∀ᵐ z ∂volume, z ∈ Ω → V a z - u z = 0 := by
      apply hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl
      intro φ hφ hc hsub
      have hφS : support φ ⊆ Ω := (subset_tsupport _).trans hsub
      have hφ₂ : MemLp φ 2 (volume.restrict T) := hφ.continuous.memLp_of_hasCompactSupport hc
      have ht := tendsto_acoustic_test
        (tendsto_weakSpace_apply (PiLp.proj (𝕜 := ℝ) 2 _ a) hweak) hφ₂
      have hrestrict (v : ST → ℝ) :
          (∫ z, v z * φ z ∂volume.restrict Ω) = ∫ z, v z * φ z ∂volume.restrict T := by
        rw [hT, Measure.restrict_univ]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦
          mul_eq_zero_of_right _ (notMem_support.mp fun h ↦ hz (hφS h))
      have hmatch (n : ℕ) :
          (∫ z, U n a z * φ z ∂volume.restrict T) = ∫ z, f n z * φ z ∂volume.restrict Ω := by
        rw [← hrestrict]
        apply integral_congr_ae
        filter_upwards [(hzero n).filter_mono (ae_mono hμ), ae_restrict_mem hΩ.measurableSet] with z hz hzΩ
        exact congrArg (· * φ z) (hz.trans (heq n ⟨hzΩ.1, Metric.ball_subset_closedBall hzΩ.2⟩))
      have hval : (∫ z, V a z * φ z ∂volume.restrict Ω) = ∫ z, u z * φ z ∂volume.restrict Ω := by
        rw [hrestrict (V a)]
        exact tendsto_nhds_unique (ht.congr hmatch) ((hu φ hφ hc hsub).mono_left hga)
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)
        (fun z hz ↦ smul_eq_zero_of_left (notMem_support.mp (fun h ↦ hz (hφS h))) _)]
      simp only [smul_eq_mul, mul_comm (φ _), sub_mul]
      have h₁ : Integrable (fun z ↦ V a z * φ z) (volume.restrict Ω) :=
        ((Lp.memLp (V a)).mono_measure hμ).integrable_mul (hφ₂.mono_measure hμ)
      have h₂ : Integrable (fun z ↦ u z * φ z) (volume.restrict Ω) :=
        (Lp.memLp u).integrable_mul (hφ₂.mono_measure hμ)
      rw [integral_sub h₁ h₂, hval, sub_self]
    exact ((ae_restrict_iff' hΩ.measurableSet).mpr he).mono fun z hz ↦ sub_eq_zero.mp hz

end Reflection
end NLW
