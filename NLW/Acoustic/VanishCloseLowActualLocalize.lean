module

public import NLW.Acoustic.VanishCloseLowActualSequence
public import NLW.Acoustic.VanishCloseLowPreRadian

import all NLW.Acoustic.VanishCloseLowActualBandJet
import NLW.Acoustic.VanishCloseLowActualBasic
import NLW.Acoustic.VanishCloseLowActualCoordinate
import NLW.Acoustic.VanishCloseLowActualTransform
import NLW.Acoustic.VanishCloseLowPreCommutator
import NLW.Acoustic.VanishCloseLowPreLocal
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Localization of the signed fields by a Schwartz cutoff

Lemma 8.7. If the displacements are supported in the closed ball of radius `outer`, every Schwartz
function which is one on the ball fixes the signed fields up to an error which tends to zero. On the
Fourier side the cutoff is a convolution, in the form required by
`exists_nonempty_vanishCloseLowFast_of_actual_rows`.

* `exists_lowActual_cut_commutator_le`: the commutator of the convolution with an operator.
* `exists_lowActual_cut_le`: the estimate for one member.
* `tendsto_lowActual_cut`: the statement for the sequence.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap Topology

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "ν₀" => highSignedShiftMeasure
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Op" => vanishCloseLowActualSymbolOp
local notation "Le" => VanishCloseLowActualLe
local notation "𝓟" => physicalCarrierAngularProfile
local notation "Cut" => lowPreCut

private theorem weight_zero (u : FT → ℂ) : spatialFourierWeight 0 u = u := by
  funext x
  simp only [spatialFourierWeight, Real.rpow_zero, one_smul]

section Cutoff

variable (κ : 𝓢(Space, ℂ))

private theorem integrable_cut : Integrable fun s ↦ ‖lowPreRadianCut κ s‖ := by
  refine (integrable_lowPreRadianCut κ).mono' (measurable_lowPreRadianCut κ).norm.aestronglyMeasurable
    (.of_forall fun s ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (one_le_japaneseBracket s))

private theorem integrable_cut_mul {u : FT → ℂ} (hu : VanishCloseLowActualBounded u) (x : FT) :
    Integrable fun z ↦ lowPreRadianCut κ z * u (x.1, x.2 - z) := by
  obtain ⟨B, hB⟩ := hu.bound x.1
  have hm : Measurable fun z : Space ↦ u (x.1, x.2 - z) :=
    hu.measurable.comp (measurable_const.prodMk (measurable_const.sub measurable_id))
  refine ((integrable_cut κ).mul_const B).mono'
    ((measurable_lowPreRadianCut κ).mul hm).aestronglyMeasurable (.of_forall fun z ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)

private theorem cut_bounded {u : FT → ℂ} (hu : VanishCloseLowActualBounded u) :
    VanishCloseLowActualBounded (Cut (lowPreRadianCut κ) u) := by
  refine ⟨measurable_timeWeylShiftIntegral ((measurable_lowPreRadianCut κ).comp measurable_snd.fst)
    hu.measurable, fun t ↦ ?_⟩
  obtain ⟨B, hB⟩ := hu.bound t
  refine ⟨∫ z, ‖lowPreRadianCut κ z‖ * B, fun ξ ↦ ?_⟩
  refine norm_integral_le_of_norm_le ((integrable_cut κ).mul_const B) (.of_forall fun z ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)

private theorem cut_add {u v : FT → ℂ} (hu : VanishCloseLowActualBounded u)
    (hv : VanishCloseLowActualBounded v) (x : FT) : Cut (lowPreRadianCut κ) (fun x ↦ u x + v x) x =
      Cut (lowPreRadianCut κ) u x + Cut (lowPreRadianCut κ) v x := by
  refine Eq.trans ?_ (integral_add (integrable_cut_mul κ hu x) (integrable_cut_mul κ hv x))
  exact integral_congr_ae (.of_forall fun z ↦ mul_add _ _ _)

variable {K : Set Space} {y₀ : Space}

/-- The convolution with the transform of a Schwartz function commutes with the operator of a symbol of
order zero or one, up to an operator of one order less. -/
theorem exists_lowActual_cut_commutator_le (hK : IsCompact K) (hy₀ : y₀ ∉ K) {j M : ℝ} (hM : 0 ≤ M)
    (hj : j ∈ Icc (0 : ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : Sym} {u : FT → ℂ} {N e : ℝ}, VanishCloseLowActualSymbol K y₀ j M s →
      Le j u N → Le (j - 1) u e →
      Le 0 (fun x ↦ Cut (lowPreRadianCut κ) (Op y₀ s u) x - Op y₀ s (Cut (lowPreRadianCut κ) u) x)
        (C * e) := by
  obtain ⟨D, hD, hfam⟩ := exists_lowActual_family hK hy₀ (j := j) hM
  have hν : Integrable (fun z : Space ↦ J z ^ 2) ν₀ := by
    refine integrable_lowActual_bracket_pow_eight.mono'
      (contDiff_japaneseBracket.continuous.pow 2).measurable.aestronglyMeasurable (.of_forall fun z ↦ ?_)
    have h₁ : 1 ≤ 2 * J z := by linarith only [one_le_japaneseBracket z]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc J z ^ 2 ≤ (2 * J z) ^ 2 :=
        pow_le_pow_left₀ (japaneseBracket_pos z).le (by linarith only [japaneseBracket_pos z]) 2
      _ ≤ (2 * J z) ^ 8 := pow_le_pow_right₀ h₁ (by norm_num)
  let C := 2 * (2 * D) * (∫ z, J z ^ 2 ∂ν₀) * ∫ s, ‖lowPreRadianCut κ s‖ * J s ^ 2
  refine ⟨C, ?_, fun {s u N e} hs hu hue ↦ ?_⟩
  · have h₁ : 0 ≤ ∫ z, J z ^ 2 ∂ν₀ := integral_nonneg fun z ↦ sq_nonneg _
    have h₂ : 0 ≤ ∫ s, ‖lowPreRadianCut κ s‖ * J s ^ 2 :=
      integral_nonneg fun z ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)
    positivity
  have hq := hfam s hs
  let a : ℝ × Space × Space → ℂ := fun p ↦ vanishCloseLowActualAmp y₀ (s p.1) p.2.1 p.2.2
  have hp (r : ℝ) (y : Space) : 0 ≤ J y ^ r := Real.rpow_nonneg (japaneseBracket_pos y).le _
  have hj₁ : |j - 1| ≤ 1 := abs_le.2 ⟨by linarith only [hj.1], by linarith only [hj.2]⟩
  have h := memLp_lowPre_time_cutoff_commutator (ν := ν₀) (a := a) (b := lowPreRadianCut κ) (v := u)
    (A := D) (D := 2 * D) (j := j) (r := j - 1) hq.measurable (measurable_lowPreRadianCut κ) hu.measurable
    hD (by positivity) (abs_le.2 ⟨by linarith only [hj.1], hj.2⟩) hj₁ (fun t z x ↦ ?_) (fun t z x s' ↦ ?_)
    hν (integrable_lowPreRadianCut κ) hu.memLp hue.memLp
  · obtain ⟨h₁, h₂⟩ := h
    have hC₀ : 0 ≤ C := by
      have h₁ : 0 ≤ ∫ z, J z ^ 2 ∂ν₀ := integral_nonneg fun z ↦ sq_nonneg _
      have h₂ : 0 ≤ ∫ s, ‖lowPreRadianCut κ s‖ * J s ^ 2 :=
        integral_nonneg fun z ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)
      positivity
    have hbm : Measurable fun w : ℝ × Space × Space ↦ lowPreRadianCut κ w.2.1 :=
      (measurable_lowPreRadianCut κ).comp measurable_snd.fst
    refine ⟨(measurable_timeWeylShiftIntegral hbm (measurable_vanishCloseLowActualOp hq.measurable
      hu.measurable)).sub (measurable_vanishCloseLowActualOp hq.measurable
        (measurable_timeWeylShiftIntegral hbm hu.measurable)), ?_, ?_⟩
    · rw [weight_zero]
      exact h₁
    · rw [weight_zero]
      exact h₂.trans (mul_le_mul_of_nonneg_left hue.le hC₀)
  · refine (hq.norm_le t z x).trans (mul_le_mul_of_nonneg_right ?_ (hp _ _))
    exact le_mul_of_one_le_right hD (one_le_japaneseBracket z)
  · obtain ⟨W, -, hW, -⟩ := hq.bound t
    refine (norm_lowPre_sub_le_of_fderiv (e := j - 1) ((W.contDiff z).differentiable (by norm_num)) hD
      hj₁ (fun y ↦ (W.norm_fderiv_le z y).trans (mul_le_mul_of_nonneg_right hW (hp _ _))) x s').trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (hp _ _)
    exact le_mul_of_one_le_right (by positivity) (one_le_japaneseBracket z)

end Cutoff

/-- The bracket is a symbol of order one. -/
private theorem exists_bracket_symbol (K : Set Space) (y₀ : Space) :
    ∃ C : ℝ, 0 ≤ C ∧ VanishCloseLowActualSymbol K y₀ 1 C fun _ _ ξ ↦ (J ξ : ℂ) := by
  obtain ⟨C, hC, h⟩ := exists_lowActual_root_symbol K y₀ 1 one_pos
  refine ⟨C, hC, (congrArg (VanishCloseLowActualSymbol K y₀ 1 C) (funext fun t ↦ funext fun y ↦
    funext fun ξ ↦ ?_)).mp (h (fieldJet_id K y₀).field fun _ _ v ↦ ?_)⟩
  · change ((√(1 + ⟪ξ, ξ⟫_ℝ) : ℝ) : ℂ) = _
    rw [real_inner_self_eq_norm_sq]
    rfl
  · change 1 * ‖v‖ ^ 2 ≤ ⟪v, v⟫_ℝ
    rw [real_inner_self_eq_norm_sq, one_mul]

variable {K : Set Space} {y₀ : Space} {κ D δ c C₀ Λ Λ₀ Λ₁ : ℝ} {p : ℕ} {P g χ χ₀ ζ : ℝ → ℝ}

/-- Lemma 8.7. If the displacement is supported in the closed ball of radius `r` and the Schwartz
function `k` is one on that ball, the signed fields are fixed by the multiplication by `k` up to an
error of the size of the parameter `ε` of the displacement. -/
theorem exists_lowActual_cut_le (D δ c : ℝ) (hK : IsCompact K) (hy₀ : y₀ ∉ K) (hκ : 0 < κ)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a)
    (hχ : VanishCloseLowActualCutoffProfile Λ₁ Λ₀ χ₀) {hPc : Continuous P} {hgc : Continuous g}
    (hC : VanishCloseLowActualCutoff p hPc hgc χ ζ Λ) {k : 𝓢(Space, ℂ)} {r : ℝ}
    (hk : ∀ y ∈ closedBall (0 : Space) r, k y = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A A' : ℝ → Space → Mat} {b : ℝ → Space → Space} {H θ : ℝ → ℝ}
      {B : Fin 3 → CT → ℝ} {G : Fin 3 → Fin 3 → CT → ℝ} {W : CT → ℝ} {w : CT → ℂ} {ε : ℝ},
      VanishCloseLowActualData K y₀ κ D δ c C₀ p P g χ₀ A A' b H θ B G W w ε →
      (∀ x ∈ tsupport w, WithLp.toLp 2 x.2 ∈ closedBall (0 : Space) r) → ∀ i : Bool,
      let Y := vanishCloseLowActualSigned y₀ (vanishCloseLowActualFrame p hPc hgc χ i) A H θ
        (vanishCloseLowActualCarrier χ₀ H (vanishCloseLowActualFirst p P g H θ B c δ w))
        (vanishCloseLowActualCarrier χ₀ H (vanishCloseLowActualSecond p P g H θ B c δ w))
      Le 0 (fun x ↦ Cut (lowPreRadianCut k) Y x - Y x) (C * ε) := by
  have hent (i : Bool) (j : Fin 2) := exists_lowActual_symbols K y₀ D δ hκ (hC.periodic_frame i j)
  choose N hN hs using hent
  obtain ⟨M₅, hM₅, hband⟩ := exists_lowActual_cutoff_symbol K y₀ hχ
  obtain ⟨M₆, hM₆, hbd⟩ := exists_lowActual_cutoff_le 0 hχ
  obtain ⟨M₇, hM₇, hbr⟩ := exists_bracket_symbol K y₀
  let M := ∑ i, ∑ j, N i j + M₅ + M₇ + 2 ^ 14 * (M₇ * M₅)
  have hNs (i : Bool) (j : Fin 2) : N i j ≤ ∑ i, ∑ j, N i j :=
    (Finset.single_le_sum (f := N i) (fun j _ ↦ hN i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ j, N i j)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hN i j) (Finset.mem_univ i))
  have hNs₀ : 0 ≤ ∑ i, ∑ j, N i j := (hN true 0).trans (hNs true 0)
  have hM₈ : 0 ≤ 2 ^ 14 * (M₇ * M₅) := by positivity
  have hM : 0 ≤ M := by positivity
  obtain ⟨C₁, hC₁, h₁⟩ := exists_lowActual_cut_commutator_le k hK hy₀ (j := 1) hM (by norm_num)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_lowActual_cut_commutator_le k hK hy₀ (j := 0) hM (by norm_num)
  obtain ⟨C₃, hC₃, h₃⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 1) (r := 0) (r' := 1) hM
    (by norm_num) (by norm_num)
  obtain ⟨C₄, hC₄, h₄⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 0) (r := 0) (r' := 0) hM
    (by norm_num) (by norm_num)
  refine ⟨C₁ * M₆ + C₃ * (C₁ + C₁ * M₆) + (C₂ * M₆ + C₄ * C₂), by positivity,
    fun {A A' b H θ B G W w ε} h hw i ↦ ?_⟩
  have hA := h.geometry
  have hHm : Measurable H :=
    (continuous_iff_continuousAt.2 fun t ↦ (hA.hasDerivAt_scale t).continuousAt).measurable
  let m : FT → ℂ := fun x ↦ vanishCloseLowActualBand χ₀ H x.1 x.2
  have hm := hband hA.scale_pos hHm
  have hmJ : VanishCloseLowActualSymbol K y₀ 1 (2 ^ 14 * (M₇ * M₅))
      fun t _ ξ ↦ (J ξ : ℂ) * vanishCloseLowActualBand χ₀ H t ξ := by
    have h₅ := hbr.mul hm
    rw [add_zero] at h₅
    exact h₅
  obtain ⟨⟨hmm, -⟩, hmb⟩ := hbd H hHm hA.scale_pos
  obtain ⟨⟨hu, hus⟩, hv, hvs⟩ := h.amplitudes hP hg
  let u₁ := vanishCloseLowActualFirst p P g H θ B c δ w
  let u₂ := vanishCloseLowActualSecond p P g H θ B c δ w
  let U := vanishCloseLowActualCarrier χ₀ H u₁
  let V := vanishCloseLowActualCarrier χ₀ H u₂
  have key {u : CT → ℂ} (hu : ContDiff ℝ ∞ u) (hus : tsupport u ⊆ tsupport w) :
      VanishCloseLowActualDecay (𝓟 u) ∧ VanishCloseLowActualDecay (vanishCloseLowActualCarrier χ₀ H u) ∧
        Cut (lowPreRadianCut k) (𝓟 u) = 𝓟 u ∧ Le 1 (𝓟 u) (adjointBracketNorm u) ∧
          Le 0 (𝓟 u) (scalarL2Norm u) := by
    have hc : HasCompactSupport u := h.compact.of_isClosed_subset (isClosed_tsupport _) hus
    have hd := physicalCarrierAngularProfile_decay hu hc
    refine ⟨hd, hd.of_norm_le (hmm.mul hd.measurable) fun t ↦ ⟨M₆, fun ξ ↦ (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hmb t ξ).1 (norm_nonneg _))⟩,
      lowPreCut_physicalCarrierAngularProfile hu hc fun y hy ↦ hk _ (hw y (hus (subset_tsupport _ hy))),
      vanishCloseLowActualLe_bracket hu hc, physicalCarrierAngularProfile_le hu.continuous hc⟩
  have hcar {r e : ℝ} {u : CT → ℂ} (hu : Le r (𝓟 u) e) :
      Le r (vanishCloseLowActualCarrier χ₀ H u) (M₆ * e) :=
    hu.mul hmm hM₆ fun x _ ↦ (hmb x.1 x.2).1
  obtain ⟨d₁, D₁, f₁, a₁, a₁'⟩ := key hu hus
  obtain ⟨d₂, D₂, f₂, a₂, a₂'⟩ := key hv hvs
  have l₁ : Le (1 - 1) (𝓟 u₁) ε := by
    rw [sub_self]
    exact h.first_small
  have l₂ : Le (0 - 1) (𝓟 u₂) ε := by
    rw [zero_sub]
    exact h.second_small
  -- the convolution and the cutoff of the frequency, with the weight of order one
  have hopm (s : ℝ → Space → ℂ) (u : FT → ℂ) :
      Op y₀ (fun t _ ξ ↦ s t ξ) u = fun x ↦ s x.1 x.2 * u x :=
    funext fun x ↦ vanishCloseLowActualSymbolOp_multiplier y₀ s u x
  have hM₅' : M₅ ≤ M := by
    dsimp only [M]
    linarith only [hNs₀, hM₇, hM₈]
  have hM₇' : M₇ ≤ M := by
    dsimp only [M]
    linarith only [hNs₀, hM₅, hM₈]
  have hM₈' : 2 ^ 14 * (M₇ * M₅) ≤ M := by
    dsimp only [M]
    linarith only [hNs₀, hM₅, hM₇]
  have g₁ : Le 1 (fun x ↦ Cut (lowPreRadianCut k) U x - U x) ((C₁ + C₁ * M₆) * ε) := by
    have e₁ := h₁ (hmJ.mono hM₈') a₁ l₁
    have l₃ : Le (1 - 1) U (M₆ * ε) := hcar l₁
    have e₂ := h₁ (hbr.mono hM₇') (hcar a₁) l₃
    rw [hopm, hopm, f₁] at e₁
    rw [hopm, hopm] at e₂
    have e₃ := e₁.sub e₂
    have hUm : Measurable U := D₁.measurable
    refine (VanishCloseLowActualLe.of_norm_le e₃ (r' := 1) (D := 1)
      ((cut_bounded k D₁.bounded).measurable.sub hUm) zero_le_one fun x ↦ ?_).mono (by
        rw [one_mul]
        exact (by ring : C₁ * ε + C₁ * (M₆ * ε) = (C₁ + C₁ * M₆) * ε).le)
    have h₆ : (Cut (lowPreRadianCut k) (fun x ↦ (J x.2 : ℂ) * vanishCloseLowActualBand χ₀ H x.1 x.2 *
        𝓟 u₁ x) x - (J x.2 : ℂ) * vanishCloseLowActualBand χ₀ H x.1 x.2 * 𝓟 u₁ x) -
        (Cut (lowPreRadianCut k) (fun x ↦ (J x.2 : ℂ) * U x) x -
          (J x.2 : ℂ) * Cut (lowPreRadianCut k) U x) =
          (J x.2 : ℂ) * (Cut (lowPreRadianCut k) U x - U x) := by
      have h₇ : (fun x : FT ↦ (J x.2 : ℂ) * vanishCloseLowActualBand χ₀ H x.1 x.2 * 𝓟 u₁ x) =
          fun x ↦ (J x.2 : ℂ) * U x := funext fun x ↦ mul_assoc _ _ _
      have h₈ : (J x.2 : ℂ) * vanishCloseLowActualBand χ₀ H x.1 x.2 * 𝓟 u₁ x = (J x.2 : ℂ) * U x :=
        mul_assoc _ _ _
      rw [h₇, h₈]
      ring
    beta_reduce
    rw [h₆, norm_mul, Complex.norm_real, Real.norm_of_nonneg (japaneseBracket_pos _).le, Real.rpow_one,
      Real.rpow_zero, one_mul, one_mul]
    exact le_rfl
  have g₂ : Le 0 (fun x ↦ Cut (lowPreRadianCut k) V x - V x) (C₂ * ε) := by
    have e₁ := h₂ (hm.mono hM₅') a₂' l₂
    rw [hopm, hopm, f₂] at e₁
    exact e₁
  -- the operators of the frame
  have hent₁ : VanishCloseLowActualSymbol K y₀ 1 M
      (vanishCloseLowActualEntry₁ (vanishCloseLowActualFrame p hPc hgc χ i 0) A H θ) :=
    (hs i 0 hA).2.2.1.mono ((hNs i 0).trans (by dsimp only [M]; linarith only [hM₅, hM₇, hM₈]))
  have hent₂ : VanishCloseLowActualSymbol K y₀ 0 M
      (vanishCloseLowActualEntry₂ (vanishCloseLowActualFrame p hPc hgc χ i 1) A H θ) :=
    (hs i 1 hA).2.2.2.1.mono ((hNs i 1).trans (by dsimp only [M]; linarith only [hM₅, hM₇, hM₈]))
  obtain ⟨D₀, -, hD₀⟩ := exists_lowActual_family hK hy₀ (j := 0) hM
  obtain ⟨D₅, -, hD₅⟩ := exists_lowActual_family hK hy₀ (j := 1) hM
  have b₁ := D₁.op (hD₅ _ hent₁) (by norm_num)
  have b₂ := D₂.op (hD₀ _ hent₂) (by norm_num)
  have hdiff {u : FT → ℂ} (hu : VanishCloseLowActualBounded u) :
      VanishCloseLowActualBounded fun x ↦ Cut (lowPreRadianCut k) u x - u x := by
    refine (congrArg VanishCloseLowActualBounded (funext fun x ↦ ?_)).mp
      ((cut_bounded k hu).add (hu.smul (c := fun _ ↦ -1) measurable_const))
    ring
  have hsplit {s : Sym} {j : ℝ} (hsf : VanishCloseLowActualFamily (fun t ↦ vanishCloseLowActualAmp y₀
      (s t)) j D₀ ∨ VanishCloseLowActualFamily (fun t ↦ vanishCloseLowActualAmp y₀ (s t)) j D₅)
      (hj : |j| ≤ 8) {u : FT → ℂ} (hu : VanishCloseLowActualBounded u) (x : FT) :
      Op y₀ s (Cut (lowPreRadianCut k) u) x =
        Op y₀ s u x + Op y₀ s (fun x ↦ Cut (lowPreRadianCut k) u x - u x) x := by
    have he : Cut (lowPreRadianCut k) u = fun x ↦ u x + (Cut (lowPreRadianCut k) u x - u x) :=
      funext fun x ↦ by ring
    refine (congrArg (fun v ↦ Op y₀ s v x) he).trans ?_
    rcases hsf with hsf | hsf
    · exact vanishCloseLowActualOp_add hsf hj hu (hdiff hu) x
    · exact vanishCloseLowActualOp_add hsf hj hu (hdiff hu) x
  have t₁ := h₁ hent₁ (hcar a₁) (hcar l₁ : Le (1 - 1) U (M₆ * ε))
  have t₂ := h₂ hent₂ (hcar a₂') (hcar l₂ : Le (0 - 1) V (M₆ * ε))
  have t₃ := h₃ hent₁ g₁
  have t₄ := h₄ hent₂ g₂
  refine (congrArg₂ (Le 0) (funext fun x ↦ ?_) (by ring)).mp ((t₁.add t₃).add (t₂.add t₄))
  have hadd : Cut (lowPreRadianCut k) (fun x ↦
      Op y₀ (vanishCloseLowActualEntry₁ (vanishCloseLowActualFrame p hPc hgc χ i 0) A H θ) U x +
        Op y₀ (vanishCloseLowActualEntry₂ (vanishCloseLowActualFrame p hPc hgc χ i 1) A H θ) V x) x =
      Cut (lowPreRadianCut k)
        (Op y₀ (vanishCloseLowActualEntry₁ (vanishCloseLowActualFrame p hPc hgc χ i 0) A H θ) U) x +
      Cut (lowPreRadianCut k)
        (Op y₀ (vanishCloseLowActualEntry₂ (vanishCloseLowActualFrame p hPc hgc χ i 1) A H θ) V) x :=
    cut_add k b₁ b₂ x
  have e₁ := hsplit (Or.inr (hD₅ _ hent₁)) (by norm_num) D₁.bounded x
  have e₂ := hsplit (Or.inl (hD₀ _ hent₂)) (by norm_num) D₂.bounded x
  change _ = Cut (lowPreRadianCut k) (fun x ↦
    Op y₀ (vanishCloseLowActualEntry₁ (vanishCloseLowActualFrame p hPc hgc χ i 0) A H θ) U x +
      Op y₀ (vanishCloseLowActualEntry₂ (vanishCloseLowActualFrame p hPc hgc χ i 1) A H θ) V x) x -
    (Op y₀ (vanishCloseLowActualEntry₁ (vanishCloseLowActualFrame p hPc hgc χ i 0) A H θ) U x +
      Op y₀ (vanishCloseLowActualEntry₂ (vanishCloseLowActualFrame p hPc hgc χ i 1) A H θ) V x)
  rw [hadd]
  linear_combination -e₁ - e₂

/-- Lemma 8.7, for the sequence: the hypothesis on the localization in
`exists_nonempty_vanishCloseLowFast_of_actual_rows`, for displacements with support in the closed
ball of radius `outer`. -/
theorem tendsto_lowActual_cut {outer : ℝ} (hO : 0 < outer) (hK : IsCompact K) (hy₀ : y₀ ∉ K)
    (hκ : 0 < κ) (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a)
    (hχ : VanishCloseLowActualCutoffProfile Λ₁ Λ₀ χ₀) {hPc : Continuous P} {hgc : Continuous g}
    (hC : VanishCloseLowActualCutoff p hPc hgc χ ζ Λ) {A A' : ℕ → ℝ → Space → Mat}
    {b : ℕ → ℝ → Space → Space} {H Θ : ℕ → ℝ → ℝ} {B : ℕ → Fin 3 → CT → ℝ}
    {G : ℕ → Fin 3 → Fin 3 → CT → ℝ} {W : ℕ → CT → ℝ} {w : ℕ → CT → ℂ} {ε : ℕ → ℝ}
    (h : ∀ k, VanishCloseLowActualData K y₀ κ D δ c C₀ p P g χ₀ (A k) (A' k) (b k) (H k) (Θ k) (B k)
      (G k) (W k) (w k) (ε k)) (hε : Tendsto ε atTop (𝓝 0))
    (hsupp : ∀ k, ∀ x ∈ tsupport (w k), WithLp.toLp 2 x.2 ∈ closedBall (0 : Space) outer) (i : Bool)
    (k : 𝓢(Space, ℂ)) (hk : ∀ x ∈ ball (0 : Space) outer, k x = 1) :
    let Y := fun n ↦ vanishCloseLowTwoPi (vanishCloseLowActualSigned y₀
      (vanishCloseLowActualFrame p hPc hgc χ i) (A n) (H n) (Θ n)
      (vanishCloseLowActualU p P g χ₀ H Θ B c δ w n) (vanishCloseLowActualV p P g χ₀ H Θ B c δ w n))
    Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral volume
      (fun w : ℝ × Space × Space ↦ 𝓕 (k : Space → ℂ) w.2.1) (Y n) - Y n) 2 MFT) atTop (𝓝 0) := by
  intro Y
  have hk' (y : Space) (hy : y ∈ closedBall (0 : Space) outer) : k y = 1 := by
    rw [← closure_ball (0 : Space) hO.ne'] at hy
    exact closure_minimal (t := {y | k y = 1}) (fun x hx ↦ hk x hx)
      (isClosed_eq k.continuous continuous_const) hy
  obtain ⟨C, hC₁, h₁⟩ := exists_lowActual_cut_le D δ c hK hy₀ hκ hP hg hχ hC hk' (C₀ := C₀)
  refine squeeze_zero (fun n ↦ lpNorm_nonneg) (fun n ↦ ?_)
    (by simpa only [mul_zero] using hε.const_mul C)
  let y := vanishCloseLowActualSigned y₀ (vanishCloseLowActualFrame p hPc hgc χ i) (A n) (H n) (Θ n)
    (vanishCloseLowActualU p P g χ₀ H Θ B c δ w n) (vanishCloseLowActualV p P g χ₀ H Θ B c δ w n)
  have h₂ : Le 0 (fun x ↦ Cut (lowPreRadianCut k) y x - y x) (C * ε n) := h₁ (h n) (hsupp n) i
  have h₃ := h₂.memLp
  have h₄ := h₂.le
  rw [weight_zero] at h₃ h₄
  have h₅ : timeWeylShiftIntegral volume (fun w : ℝ × Space × Space ↦ 𝓕 (k : Space → ℂ) w.2.1)
      (vanishCloseLowTwoPi y) - vanishCloseLowTwoPi y =
        vanishCloseLowTwoPi fun x ↦ Cut (lowPreRadianCut k) y x - y x := by
    have h₆ : timeWeylShiftIntegral volume (fun w : ℝ × Space × Space ↦ 𝓕 (k : Space → ℂ) w.2.1)
      (vanishCloseLowTwoPi y) = _ := lowPreCut_vanishCloseLowTwoPi k y
    rw [h₆]
    funext x
    simp only [Pi.sub_apply, vanishCloseLowTwoPi, smul_sub]
  change lpNorm (timeWeylShiftIntegral volume (fun w : ℝ × Space × Space ↦ 𝓕 (k : Space → ℂ) w.2.1)
    (vanishCloseLowTwoPi y) - vanishCloseLowTwoPi y) 2 MFT ≤ C * ε n
  rw [h₅, (memLp_vanishCloseLowTwoPi h₃).2]
  exact h₄

end NLW
