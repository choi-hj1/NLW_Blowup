module

public import NLW.Scalar.AbsoluteConvolution
public import NLW.Scalar.JoinError
public import NLW.Scalar.JoinedSchedule
public import NLW.Scalar.JoinedError
public import Mathlib.Analysis.Distribution.FourierMultiplier

import all NLW.Scalar.JoinTruncationBracket
import all NLW.Scalar.JoinTruncationTerms
import all NLW.Scalar.JoinTimeBound
import NLW.Scalar.BackwardSmoothWeight
import NLW.Scalar.JoinCycleBracket
import NLW.Scalar.JoinErrorDelay
import NLW.Scalar.JoinOrderGain
import NLW.Scalar.JoinFar
import NLW.Scalar.SliceMeasurable
import NLW.Scalar.TerminalPotential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transport of the time derivative of the joining truncation error

The first-order spatial operator acts on the differentiated cutoff multiplier.
The comparison estimate uses only the baseline weighted spatial order zero.
-/

public section

open Filter MeasureTheory FourierTransform
open scoped BigOperators ContDiff SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "lam" => japaneseBracket

/-- One Fourier term of the spatial operator, with its constant part and
its density part, applied after the error multiplier. -/
@[expose] noncomputable def joinTruncationTransport (e : ST → ℂ) (b : ℝ → ℝ)
    (c : ST → ℂ) (r : Space → ℂ) (w : ST → ℂ) (x : ST) : ℂ :=
  let v := fun ξ ↦ e (x.1, ξ) * (r ξ * w (x.1, ξ))
  (b x.1 : ℂ) * v x.2 + complexConvolution (fun z ↦ c (x.1, z)) v x.2

private theorem measurable_truncationTransport {e : ST → ℂ} {b : ℝ → ℝ}
    {c : ST → ℂ} {r : Space → ℂ} {w : ST → ℂ}
    (he : Measurable e) (hb : Measurable b) (hc : Measurable c)
    (hr : Measurable r) (hw : Measurable w) :
    Measurable (joinTruncationTransport e b c r w) :=
  let hv := he.mul ((hr.comp measurable_snd).mul hw)
  ((Complex.continuous_ofReal.measurable.comp (hb.comp measurable_fst)).mul hv).add
    (measurable_complexConvolution (f := fun a z ↦ c (a, z))
      (g := fun a ξ ↦ e (a, ξ) * (r ξ * w (a, ξ))) hc hv)

private theorem transport_slice {a H D E B M : ℝ} (hH : 0 ≤ H) (h₁ : H ≤ 1)
    {e : ST → ℂ} {b : ℝ → ℝ} {c : ST → ℂ} {r : Space → ℂ} {w : ST → ℂ}
    (he : Measurable e) (hc : Measurable c) (hr : Measurable r) (hw : Measurable w)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hB : 0 ≤ B) (hb : ‖b a‖ ≤ B)
    (horder : ∀ ξ, ‖r ξ‖ ≤ D * lam ξ ^ (1 : ℕ))
    (hdec : ∀ ξ, ‖e (a, ξ)‖ ≤ E * (lam ξ ^ (4 : ℕ))⁻¹)
    (hm : Integrable (fun z ↦ lam z ^ (4 : ℕ) * ‖c (a, z)‖))
    (hm' : (∫ z, lam z ^ (4 : ℕ) * ‖c (a, z)‖) ≤ M)
    (hin : MemLp (fun ξ ↦ w (a, ξ)) 2 volume) :
    let F := fun ξ ↦ ((lam ξ)⁻¹ * d4 H (lam ξ)) •
      joinTruncationTransport e b c r w (a, ξ)
    MemLp F 2 volume ∧ lpNorm F 2 volume ≤
      (2 * D * E * (B + 16 * M)) * lpNorm (fun ξ ↦ w (a, ξ)) 2 volume := by
  intro F
  let Q (ξ : Space) := (lam ξ)⁻¹ * d4 H (lam ξ)
  let G (ξ : Space) := Q ξ • ((b a : ℂ) * (e (a, ξ) * (r ξ * w (a, ξ))))
  let J (ξ : Space) := Q ξ • complexConvolution (fun z ↦ c (a, z))
    (fun ξ ↦ e (a, ξ) * (r ξ * w (a, ξ))) ξ
  have hF : F = G + J := by
    funext ξ
    exact smul_add _ _ _
  have hbr := truncation_piece_slice hH h₁ he hc (hr.comp measurable_snd) hw
    1 0 hD hE horder hdec hm (by simpa using hin) false
  have hJ : MemLp J 2 volume ∧ lpNorm J 2 volume ≤
      (2 * D * E * 16 * ∫ z, lam z ^ (4 : ℕ) * ‖c (a, z)‖) *
        lpNorm (fun ξ ↦ w (a, ξ)) 2 volume := by
    norm_num [J, Q, complexConvolution, Function.comp_apply, mul_left_comm] at hbr ⊢
    exact hbr.2
  have hl : Measurable (lam : Space → ℝ) := lipschitzWith_japaneseBracket.continuous.measurable
  have hQ : Measurable Q :=
    hl.inv.mul (measurable_const.add ((hl.const_mul (H ^ 5)).pow_const (4 : ℕ)))
  have hG : Measurable G :=
    hQ.smul (measurable_const.mul
      ((he.comp measurable_prodMk_left).mul (hr.mul (hw.comp measurable_prodMk_left))))
  let K := 2 * D * E * B
  have hK : 0 ≤ K := by positivity
  have hdom : ∀ ξ, ‖G ξ‖ ≤ K * ‖w (a, ξ)‖ := by
    intro ξ
    have hx := japaneseBracket_pos ξ
    have hQξ := fourth_profile_le_cubic hH h₁ ξ
    simp only [G, norm_smul, Real.norm_of_nonneg (show 0 ≤ Q ξ from hQξ.1),
      norm_mul, Complex.norm_real]
    calc
      _ ≤ (2 * lam ξ ^ (3 : ℕ)) * (B * ((E * (lam ξ ^ (4 : ℕ))⁻¹) *
          ((D * lam ξ ^ (1 : ℕ)) * ‖w (a, ξ)‖))) := by
        exact mul_le_mul hQξ.2
          (mul_le_mul hb (mul_le_mul (hdec ξ)
            (mul_le_mul_of_nonneg_right (horder ξ) (norm_nonneg _)) (by positivity)
            (by positivity)) (by positivity) hB) (by positivity) (by positivity)
      _ = _ := by unfold K; field_simp [hx.ne']
  have hmajor := hin.const_smul K
  have hcmp : ∀ᵐ ξ ∂(volume : Measure Space),
      ‖G ξ‖ ≤ ‖(K • (fun ξ ↦ w (a, ξ))) ξ‖ := by
    simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hK] using ae_of_all _ hdom
  have hGL := hmajor.of_le hG.aestronglyMeasurable hcmp
  have hGn : lpNorm G 2 volume ≤ K * lpNorm (fun ξ ↦ w (a, ξ)) 2 volume := calc
    _ ≤ lpNorm (K • (fun ξ ↦ w (a, ξ))) 2 volume := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono hmajor.eLpNorm_ne_top (eLpNorm_mono_ae hG.aestronglyMeasurable hcmp)
    _ = _ := by rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hK]
  rw [hF]
  refine ⟨hGL.add hJ.1, (lpNorm_add_le hGL (by norm_num)).trans ?_⟩
  calc
    _ ≤ K * lpNorm (fun ξ ↦ w (a, ξ)) 2 volume +
        (2 * D * E * 16 * M) * lpNorm (fun ξ ↦ w (a, ξ)) 2 volume :=
      add_le_add hGn (hJ.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hm' (by positivity)) lpNorm_nonneg))
    _ = _ := by unfold K; ring

private noncomputable def truncationJet (χ : 𝓢(Space, ℂ)) (h δ : ℝ) (x : ST) : ℂ :=
  complexConvolution (↑(𝓕 χ : 𝓢(Space, ℂ)))
    (fun y ↦ (extendedJoinSymbolDt h δ (x.1, y) : ℂ)) x.2 -
    (extendedJoinSymbolDt h δ x : ℂ)

private theorem measurable_truncationJet (χ : 𝓢(Space, ℂ)) {h δ : ℝ} (hh : 0 < h) :
    Measurable (truncationJet χ h δ) := by
  have hs := Complex.continuous_ofReal.measurable.comp
    (continuous_extendedJoinSymbolDt (δ := δ) hh).measurable
  have hk := (𝓕 χ : 𝓢(Space, ℂ)).continuous.measurable.comp
    (measurable_snd : Measurable (Prod.snd : ST → Space))
  exact (measurable_complexConvolution (f := fun _ : ℝ ↦ (𝓕 χ : 𝓢(Space, ℂ)))
    (g := fun a y ↦ (extendedJoinSymbolDt h δ (a, y) : ℂ)) hk hs).sub hs

private theorem truncationJet_eq (χ : 𝓢(Space, ℂ)) {h δ a : ℝ} (hh : 0 < h)
    (ha : 2 < Real.log (sourceScheduleScale h δ a)⁻¹) (ξ : Space) :
    truncationJet χ h δ (a, ξ) = deriv (fun t ↦ joinError χ h δ t ξ) a := by
  rw [← iteratedDeriv_one, iteratedDeriv_joinError_eq χ hh 1 (one_lt_two.trans ha) ξ]
  unfold truncationJet
  simp only [extendedJoinSymbolDt_eq hh (_, _) ha, iteratedDeriv_one, joinSymbolDt]

/-- For one first-order coefficient term, the full pre-cutoff comparison norm
of the differentiated truncation error gains any prescribed scale power.
The coefficient may have a spatial constant and a Fourier density whose
fourth moment grows at a fixed polynomial rate in reciprocal scale. -/
theorem exists_join_truncation_transport_bounds (χ : 𝓢(Space, ℂ))
    (hχ : (χ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    (a₀ : ℝ) (b₀ : ℕ → ℝ) {h δ : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) :
    ∃ (aₛ : ℝ) (b : ℕ → ℝ), a₀ ≤ aₛ ∧ (∀ j, b₀ j ≤ b j) ∧
      ∀ q R : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ {A t : ℕ → ℝ} {γ : ℝ}, (∀ j, 0 < t j) → (∀ j, 0 ≤ A j) →
          let B := fun j ↦ A j - Real.sqrt (A j)
          Tendsto B atTop atTop → Monotone B → (∀ j, b j ≤ B j) →
          ∀ {aStar : ℝ} {μ : Measure ℝ} [SFinite μ], aₛ ≤ aStar → (∀ᵐ a ∂μ, aStar ≤ a) →
          ∀ {bconst : ℝ → ℝ} {c : ST → ℂ} {r : Space → ℂ} {w : ST → ℂ},
            Measurable bconst → Measurable c → Measurable r → Measurable w →
            ∀ {D M₀ M₁ : ℝ}, 0 ≤ D → 0 ≤ M₀ → 0 ≤ M₁ →
              let H := sourceScheduleScale h δ
              let f := smoothLevelLimit γ (δ / 32) A t
              let V := fun x : ST ↦ Real.exp (γ * x.1) • w x
              let J := joinTruncationTransport
                (fun x ↦ deriv (fun a ↦ joinError χ h δ a x.2) x.1) bconst c r w
              (∀ ξ, ‖r ξ‖ ≤ D * lam ξ) →
              (∀ᵐ a ∂μ, ‖bconst a‖ ≤ M₀ * (H a ^ q)⁻¹ ∧
                Integrable (fun z ↦ lam z ^ (4 : ℕ) * ‖c (a, z)‖) ∧
                (∫ z, lam z ^ (4 : ℕ) * ‖c (a, z)‖) ≤ M₁ * (H a ^ q)⁻¹) →
              MemLp V 2 (μ.prod volume) →
              MemLp (joinedErrorProfile H f J) 2 (μ.prod volume) ∧
                lpNorm (joinedErrorProfile H f J) 2 (μ.prod volume) ≤
                  (C * D * (M₀ + 16 * M₁) * H aStar ^ R) * lpNorm V 2 (μ.prod volume) := by
  obtain ⟨a₁, ha₁⟩ := eventually_atTop.1
    (eventually_join_order_gain_tail hh hδ (Real.exp_pos (3 : ℝ)))
  obtain ⟨aₛ, b, hstart, hb₀, herror⟩ :=
    exists_join_error_delay_bounds χ hχ (max a₀ a₁) b₀ hh hδ
  refine ⟨aₛ, b, (le_max_left _ _).trans hstart, hb₀, ?_⟩
  intro q R
  obtain ⟨C, hC, hdec⟩ := herror 1 4 (R + q + 1)
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  refine ⟨2 * C, by positivity, ?_⟩
  intro A t γ ht hA B hB hmono hb aStar μ _ haStar ha bconst c r w hbc hc hr hw
    D M₀ M₁ hD hM₀ hM₁ H f V J horder hm hin
  let e := truncationJet χ h δ
  let J' := joinTruncationTransport e bconst c r w
  let Q (x : ST) := (lam x.2)⁻¹ * d4 (H x.1) (lam x.2)
  let U (a : ℝ) := Real.exp (γ * a)
  let W (a : ℝ) := H a ^ (-(((sourceActiveLevels B hB a).card : ℝ) / 32))
  let E (a : ℝ) := C * H a ^ (R + q + 1) * (W a)⁻¹
  let V₀ (a : ℝ) := sourceTimeWeight H a * Real.exp (f a)
  let K := 2 * C * D * (M₀ + 16 * M₁) * H aStar ^ R
  let cost (a : ℝ) := 2 * D * E a * (M₀ * (H a ^ q)⁻¹ + 16 * (M₁ * (H a ^ q)⁻¹))
  have hH (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hW (a : ℝ) : 0 < W a := Real.rpow_pos_of_pos (hH a) _
  have hE (a : ℝ) : 0 ≤ E a :=
    mul_nonneg (mul_nonneg hC₀ (pow_nonneg (hH a).le _)) (inv_nonneg.mpr (hW a).le)
  have hK : 0 ≤ K := by have := (hH aStar).le; unfold K; positivity
  have hlate {a : ℝ} (haz : aStar ≤ a) : 0 ≤ a ∧ 2 < Real.log (H a)⁻¹ := by
    obtain ⟨hzero, _, hlog⟩ := ha₁ a (((le_max_right a₀ a₁).trans hstart).trans (haStar.trans haz))
    refine ⟨hzero, (by norm_num : (2 : ℝ) < 3).trans_le ?_⟩
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (3 : ℝ)) hlog
  have hsmall {a : ℝ} (ha : 0 ≤ a) : H a ≤ 1 := by
    unfold H sourceScheduleScale
    exact (mul_le_of_le_one_right hh.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) ha))).trans hh₁
  have hHmeas : Measurable H := measurable_truncation_scale
  have hlim : Tendsto A atTop atTop :=
    tendsto_atTop_mono (fun j ↦ sub_le_self (A j) (Real.sqrt_nonneg (A j))) hB
  have hf : Measurable f :=
    (contDiff_smoothLevelLimit γ (δ / 32) ht hlim).continuous.measurable
  have hU : Measurable U := Real.measurable_exp.comp (measurable_const.mul measurable_id)
  have hV₀ : Measurable V₀ := (hHmeas.inv.log.pow_const (1 / 4 : ℝ)).mul
    (Real.measurable_exp.comp hf)
  have hcost : ∀ᵐ a ∂μ, V₀ a * cost a ≤ K * U a := by
    filter_upwards [ha] with a haz
    have hL : sourceTimeWeight H a ≤ (H a)⁻¹ :=
      (Real.rpow_le_self_of_one_le (one_lt_two.trans (hlate haz).2).le (by norm_num)).trans
        ((Real.log_le_sub_one_of_pos (inv_pos.mpr (hH a))).trans (sub_le_self _ zero_le_one))
    have hexp : Real.exp (f a) ≤ U a * W a := by
      dsimp only [f, U, W, B]
      rw [← sourceFullExponent_eq_smoothLevelLimit ht hB]
      simpa only [neg_div] using
        exp_sourceFullExponent_le_join_active_count (F₀ := fun a ↦ γ * a)
          (levels := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB) (hH a)
          (fun i _ ↦ (smoothStageIncrement_bounds (ht i) (hA i) hh hh₁ hδ.le (hlate haz).1).2.2)
    have hpow : H a ^ R ≤ H aStar ^ R :=
      pow_le_pow_left₀ (hH _).le
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left haz (neg_nonpos.mpr hδ.le))) hh.le) R
    have hcost₀ : 0 ≤ cost a := by
      have := (hH a).le
      have := hE a
      unfold cost
      positivity
    calc
      _ ≤ ((H a)⁻¹ * (U a * W a)) * cost a :=
        mul_le_mul_of_nonneg_right (mul_le_mul hL hexp (Real.exp_pos _).le
          (inv_nonneg.mpr (hH a).le)) hcost₀
      _ = (2 * C * D * (M₀ + 16 * M₁) * H a ^ R) * U a := by
        dsimp only [cost, E]
        rw [pow_succ, pow_add]
        field_simp [(hH a).ne', (hW a).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (by positivity)) (Real.exp_pos _).le
  have hl : Measurable (fun x : ST ↦ lam x.2) := measurable_truncation_frequency
  have hQ : Measurable Q :=
    hl.inv.mul (measurable_const.add (((hHmeas.comp measurable_fst).pow_const (5 : ℕ)).mul hl |>.pow_const (4 : ℕ)))
  have he := measurable_truncationJet χ (δ := δ) hh
  have hslice : ∀ᵐ a ∂μ, MemLp (fun ξ ↦ w (a, ξ)) 2 volume →
      MemLp (fun ξ ↦ Q (a, ξ) • J' (a, ξ)) 2 volume ∧
        lpNorm (fun ξ ↦ Q (a, ξ) • J' (a, ξ)) 2 volume ≤
          cost a * lpNorm (fun ξ ↦ w (a, ξ)) 2 volume := by
    filter_upwards [ha, hm] with a haz hma huv
    have hex (ξ : Space) : ‖e (a, ξ)‖ ≤ E a * (lam ξ ^ (4 : ℕ))⁻¹ := by
      have hhdec := hdec B hB hmono hb a (haStar.trans haz) ξ
      rw [iteratedDeriv_one] at hhdec
      rw [show e (a, ξ) = _ from truncationJet_eq χ hh (hlate haz).2 ξ]
      calc
        _ ≤ (C * H a ^ (R + q + 1) * (lam ξ ^ (4 : ℕ))⁻¹) * (W a)⁻¹ :=
          (le_mul_inv_iff₀ (hW a)).2 (by
            rw [mul_comm]
            simpa only [W, neg_div] using hhdec)
        _ = _ := by dsimp only [E]; rw [mul_right_comm]
    have hpow := inv_nonneg.mpr (pow_nonneg (hH a).le q)
    exact transport_slice (hH a).le (hsmall (hlate haz).1)
      he hc hr hw hD (hE a) (mul_nonneg hM₀ hpow)
      hma.1 (by simpa only [pow_one] using horder) hex hma.2.1 hma.2.2 huv
  have hnorm := (memLp_two_prod_smul_and_lpNorm_le_of_slice hw
    (hQ.smul (measurable_truncationTransport he hbc hc hr hw)) hU hV₀
    (.of_forall fun a ↦ Real.exp_pos (γ * a))
    (ha.mono fun a haz ↦ mul_pos (Real.rpow_pos_of_pos
      (zero_lt_two.trans (hlate haz).2) _) (Real.exp_pos _))
    hK hcost hin hslice).2
  have hprofile : (fun x : ST ↦ V₀ x.1 • (Q x • J' x)) = joinedErrorProfile H f J' := by
    funext x
    simp only [V₀, Q, joinedErrorProfile, smul_smul, mul_assoc]
  change MemLp (fun x : ST ↦ V₀ x.1 • (Q x • J' x)) 2 (μ.prod volume) ∧
    lpNorm (fun x : ST ↦ V₀ x.1 • (Q x • J' x)) 2 (μ.prod volume) ≤
      K * lpNorm V 2 (μ.prod volume) at hnorm
  rw [hprofile] at hnorm
  have hfst := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := (volume : Measure Space))
  have heq : joinedErrorProfile H f J' =ᵐ[μ.prod volume] joinedErrorProfile H f J := by
    filter_upwards [hfst.ae ha] with x hx
    have hj : ∀ ξ, e (x.1, ξ) = deriv (fun a ↦ joinError χ h δ a ξ) x.1 :=
      truncationJet_eq χ hh (hlate hx).2
    simp only [J', J, joinedErrorProfile, joinTruncationTransport, hj]
  have hmem : MemLp (joinedErrorProfile H f J') 2 (μ.prod volume) := hnorm.1
  refine ⟨MemLp.ae_eq heq hmem, ?_⟩
  rw [← toReal_eLpNorm, ← eLpNorm_congr_ae heq, toReal_eLpNorm]
  exact hnorm.2

/-- The unscaled cycles symbol. A missing coordinate denotes multiplication,
and a specified coordinate denotes its first derivative. -/
@[expose] noncomputable def joinTransportSymbol (i : Option (Fin 3)) (ξ : Space) : ℂ :=
  i.elim 1 (fun j ↦ Complex.I * (ξ j : ℂ))

/-- In cycles, the factor (2π) from a coordinate derivative belongs to
the coefficient. Multiplication leaves the coefficient unchanged. -/
@[expose] noncomputable def joinTransportCoefficientScale (i : Option (Fin 3)) : ℝ :=
  i.elim 1 (fun _ ↦ 2 * Real.pi)

/-- Both cycles symbols are measurable. -/
theorem measurable_joinTransportSymbol (i : Option (Fin 3)) :
    Measurable (joinTransportSymbol i) := by
  cases i with
  | none => exact measurable_const
  | some j =>
    exact measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 ↦ ℝ) j).measurable)

/-- The unscaled cycles symbols cost at most one Japanese bracket. -/
theorem norm_joinTransportSymbol_le (i : Option (Fin 3)) (ξ : Space) :
    ‖joinTransportSymbol i ξ‖ ≤ lam ξ := by
  cases i with
  | none => simpa only [joinTransportSymbol, Option.elim, norm_one] using one_le_japaneseBracket ξ
  | some j =>
    simp only [joinTransportSymbol, Option.elim, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    exact (PiLp.norm_apply_le ξ j).trans (norm_le_japaneseBracket ξ)

open scoped LineDeriv in
/-- The ordinary Fourier transform of a real coefficient term on a Schwartz
slice. The spatial constant and the Fourier density carry the same derivative
normalization, while the coordinate symbol itself is unscaled. -/
theorem fourier_joinTransport_real_coefficient (i : Option (Fin 3)) (b : ℝ)
    {c : Space → ℝ} (hc : ContDiff ℝ ∞ c) (hcc : HasCompactSupport c)
    (v : 𝓢(Space, ℂ)) (a : ℝ) (ξ : Space) :
    𝓕 (fun x ↦ ((b + c x : ℝ) : ℂ) *
      ((i.elim v (fun j ↦ ∂_{EuclideanSpace.single j (1 : ℝ)} v)) : 𝓢(Space, ℂ)) x) ξ =
      joinTruncationTransport (fun _ ↦ 1) (fun _ ↦ joinTransportCoefficientScale i * b)
        (fun z ↦ joinTransportCoefficientScale i • 𝓕 (fun x ↦ (c x : ℂ)) z.2)
        (joinTransportSymbol i) (fun z ↦ 𝓕 (v : Space → ℂ) z.2) (a, ξ) := by
  let u : 𝓢(Space, ℂ) := i.elim v (fun j ↦ ∂_{EuclideanSpace.single j (1 : ℝ)} v)
  let cs := joinRealCoefficient hc hcc
  have hcs (x : Space) : cs x = (c x : ℂ) := joinRealCoefficient_apply hc hcc x
  let prod := SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) cs u
  have huu : (fun x ↦ ((b + c x : ℝ) : ℂ) * u x) =
      (↑((b : ℂ) • u + prod) : Space → ℂ) := by
    funext x
    simp only [add_apply, smul_apply, prod,
      SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply', hcs,
      smul_eq_mul, Complex.ofReal_add, add_mul]
  have hu (η : Space) :
      𝓕 u η = joinTransportCoefficientScale i • (joinTransportSymbol i η * 𝓕 v η) := by
    cases i with
    | none => simp [u, joinTransportCoefficientScale, joinTransportSymbol]
    | some j => exact fourier_schwartz_coord_deriv_apply v j η
  change 𝓕 (fun x ↦ ((b + c x : ℝ) : ℂ) * u x) ξ = _
  rw [huu, ← SchwartzMap.fourier_coe, FourierTransform.fourier_add, FourierTransform.fourier_smul, add_apply,
    smul_apply, hu, SchwartzMap.fourier_coe]
  have hprod : (prod : Space → ℂ) = fun x ↦ cs x * u x := by
    funext x
    simp only [prod, SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply']
  have hcs' : (cs : Space → ℂ) = fun x ↦ (c x : ℂ) := funext hcs
  rw [SchwartzMap.fourier_coe prod, hprod, fourier_schwartz_mul_eq_complexConvolution]
  simp only [joinTruncationTransport, one_mul, Complex.ofReal_mul, smul_eq_mul, Complex.real_smul]
  congr 1
  · ring
  · unfold complexConvolution
    apply integral_congr_ae
    exact .of_forall fun z ↦ by
      dsimp only
      rw [← SchwartzMap.fourier_coe u, hu, SchwartzMap.fourier_coe v,
        hcs', Complex.real_smul]
      ring

/-- The differentiated error has a Schwartz symbol at each time in the
open logarithmic tail. In particular it acts on Schwartz fields by the
ordinary Fourier multiplier. -/
theorem hasTemperateGrowth_deriv_joinError (χ : 𝓢(Space, ℂ)) {h δ a : ℝ}
    (hh : 0 < h) (ha : 1 < Real.log (sourceScheduleScale h δ a)⁻¹) :
    (fun ξ ↦ deriv (fun t ↦ joinError χ h δ t ξ) a).HasTemperateGrowth := by
  let L := Real.log (sourceScheduleScale h δ a)⁻¹
  let g := fun ξ : Space ↦ joinSymbolDt h δ (a, ξ)
  have hgc : HasCompactSupport g := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : Space) (sourceScheduleScale h δ a ^ 5)⁻¹)
    intro ξ hξ
    have hn : (sourceScheduleScale h δ a ^ 5)⁻¹ < ‖ξ‖ := by
      by_contra! hle
      exact hξ (Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hle))
    exact (joinSymbol_time_derivatives_eq_zero hh (x := (a, ξ)) (zero_lt_one.trans ha)
      (Or.inr (hn.trans_le (norm_le_japaneseBracket ξ)))).1
  have hgs : ContDiff ℝ ∞ g := by
    have hlog : ContDiff ℝ ∞ (fun ξ : Space ↦ Real.log (lam ξ)) :=
      contDiff_japaneseBracket.log (fun ξ ↦ (japaneseBracket_pos ξ).ne')
    have hg : g = fun ξ ↦ (δ / L) ^ (1 : ℕ) * joinTimeProfile 1 (Real.log (lam ξ) / L - 4) := by
      funext ξ
      simpa only [g, joinSymbolDt, iteratedDeriv_one] using
        iteratedDeriv_joinSymbol_eq (h := h) (δ := δ) 1 ξ (zero_lt_one.trans ha).ne'
    rw [hg]
    exact contDiff_const.mul ((contDiff_joinTimeProfile 1).comp ((hlog.div_const L).sub contDiff_const))
  let p := joinRealCoefficient hgs hgc
  let j := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕 χ) p - p
  have hj : (j : Space → ℂ) = fun ξ ↦ deriv (fun t ↦ joinError χ h δ t ξ) a := by
    funext ξ
    rw [← iteratedDeriv_one, iteratedDeriv_joinError_eq χ hh 1 ha ξ]
    have hp : (p : Space → ℂ) = fun y ↦
        ((deriv (fun b ↦ joinSymbol h δ (b, y)) a : ℝ) : ℂ) :=
      funext (joinRealCoefficient_apply hgs hgc)
    simp only [j, sub_apply, SchwartzMap.convolution_apply, ← complexConvolution_eq,
      hp, iteratedDeriv_one]
  rw [← hj]
  exact j.hasTemperateGrowth

open scoped LineDeriv in
/-- On Schwartz slices the transport term for the actual differentiated error
is the Fourier transform of the real coefficient times the corresponding
physical derivative. -/
theorem fourier_joinTruncationTransport_real_coefficient (χ : 𝓢(Space, ℂ)) {h δ a : ℝ}
    (hh : 0 < h) (ha : 1 < Real.log (sourceScheduleScale h δ a)⁻¹)
    (i : Option (Fin 3)) (b : ℝ) {c : Space → ℝ} (hc : ContDiff ℝ ∞ c)
    (hcc : HasCompactSupport c) (w : 𝓢(Space, ℂ)) (ξ : Space) :
    let e := fun η ↦ deriv (fun t ↦ joinError χ h δ t η) a
    let v := SchwartzMap.fourierMultiplierCLM ℂ e w
    𝓕 (fun x ↦ ((b + c x : ℝ) : ℂ) *
      ((i.elim v (fun j ↦ ∂_{EuclideanSpace.single j (1 : ℝ)} v)) : 𝓢(Space, ℂ)) x) ξ =
      joinTruncationTransport (fun x ↦ deriv (fun t ↦ joinError χ h δ t x.2) x.1)
        (fun _ ↦ joinTransportCoefficientScale i * b)
        (fun z ↦ joinTransportCoefficientScale i • 𝓕 (fun x ↦ (c x : ℂ)) z.2)
        (joinTransportSymbol i) (fun z ↦ 𝓕 (w : Space → ℂ) z.2) (a, ξ) := by
  intro e v
  have hv (η : Space) : 𝓕 (v : Space → ℂ) η = e η * 𝓕 (w : Space → ℂ) η := by
    rw [← SchwartzMap.fourier_coe, show v = _ from SchwartzMap.fourierMultiplierCLM_apply e w,
      FourierTransform.fourier_fourierInv_eq, SchwartzMap.smulLeftCLM_apply_apply
        (hasTemperateGrowth_deriv_joinError χ hh ha), smul_eq_mul, SchwartzMap.fourier_coe]
  rw [fourier_joinTransport_real_coefficient i b hc hcc v a ξ]
  simp only [joinTruncationTransport, one_mul, hv, e, mul_left_comm]

/-- A finite sum of multiplication and coordinate derivative terms satisfies
the same arbitrarily high scale gain. The coefficient constants and the
fourth moments of the densities are measured after cycles normalization. -/
theorem exists_join_truncation_transport_sum_bounds (χ : 𝓢(Space, ℂ))
    (hχ : (χ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    (a₀ : ℝ) (b₀ : ℕ → ℝ) {h δ : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) :
    ∃ (aₛ : ℝ) (b : ℕ → ℝ), a₀ ≤ aₛ ∧ (∀ j, b₀ j ≤ b j) ∧
      ∀ q R : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ {A t : ℕ → ℝ} {γ : ℝ}, (∀ j, 0 < t j) → (∀ j, 0 ≤ A j) →
          let B := fun j ↦ A j - Real.sqrt (A j)
          Tendsto B atTop atTop → Monotone B → (∀ j, b j ≤ B j) →
          ∀ {aStar : ℝ} {μ : Measure ℝ} [SFinite μ], aₛ ≤ aStar → (∀ᵐ a ∂μ, aStar ≤ a) →
          ∀ {ι : Type*} (I : Finset ι) (coord : ι → Option (Fin 3))
            {bconst : ι → ℝ → ℝ} {c : ι → ST → ℂ} {w : ST → ℂ}, Measurable w →
            ∀ {M₀ M₁ : ι → ℝ},
              let H := sourceScheduleScale h δ
              let f := smoothLevelLimit γ (δ / 32) A t
              let V := fun x : ST ↦ Real.exp (γ * x.1) • w x
              let J := ∑ i ∈ I, joinTruncationTransport
                (fun x ↦ deriv (fun a ↦ joinError χ h δ a x.2) x.1)
                (bconst i) (c i) (joinTransportSymbol (coord i)) w
              (∀ i ∈ I, Measurable (bconst i) ∧ Measurable (c i) ∧ 0 ≤ M₀ i ∧ 0 ≤ M₁ i ∧
                (∀ᵐ a ∂μ, ‖bconst i a‖ ≤ M₀ i * (H a ^ q)⁻¹ ∧
                  Integrable (fun z ↦ lam z ^ (4 : ℕ) * ‖c i (a, z)‖) ∧
                  (∫ z, lam z ^ (4 : ℕ) * ‖c i (a, z)‖) ≤ M₁ i * (H a ^ q)⁻¹)) →
              MemLp V 2 (μ.prod volume) →
              MemLp (joinedErrorProfile H f J) 2 (μ.prod volume) ∧
                lpNorm (joinedErrorProfile H f J) 2 (μ.prod volume) ≤
                  (∑ i ∈ I, C * (M₀ i + 16 * M₁ i) * H aStar ^ R) * lpNorm V 2 (μ.prod volume) := by
  obtain ⟨aₛ, b, hastart, hbstart, hbound⟩ :=
    exists_join_truncation_transport_bounds χ hχ a₀ b₀ hh hh₁ hδ
  refine ⟨aₛ, b, hastart, hbstart, ?_⟩
  intro q R
  obtain ⟨C, hC, hterm⟩ := hbound q R
  refine ⟨C, hC, ?_⟩
  intro A t γ ht hA B hB hmono hb aStar μ _ has ha ι I coord bconst c w hw M₀ M₁ H f V J hdata hin
  classical
  let P (i : ι) := joinedErrorProfile H f
    (joinTruncationTransport (fun x ↦ deriv (fun a ↦ joinError χ h δ a x.2) x.1)
      (bconst i) (c i) (joinTransportSymbol (coord i)) w)
  let m (i : ι) := C * (M₀ i + 16 * M₁ i) * H aStar ^ R
  let ν := μ.prod (volume : Measure Space)
  have hP (i : ι) (hi : i ∈ I) :
      MemLp (P i) 2 ν ∧ lpNorm (P i) 2 ν ≤ m i * lpNorm V 2 ν := by
    obtain ⟨hbc, hc, hM₀, hM₁, hm⟩ := hdata i hi
    simpa only [P, m, ν, mul_one, one_mul] using
      hterm ht hA hB hmono hb has ha hbc hc (measurable_joinTransportSymbol (coord i)) hw
        zero_le_one hM₀ hM₁ (fun ξ ↦ by simpa only [one_mul] using norm_joinTransportSymbol_le (coord i) ξ)
        hm hin
  let term (i : ι) := joinTruncationTransport
    (fun x ↦ deriv (fun a ↦ joinError χ h δ a x.2) x.1)
    (bconst i) (c i) (joinTransportSymbol (coord i)) w
  have hsum (F : Finset ι) (hF : F ⊆ I) :
      MemLp (joinedErrorProfile H f (∑ i ∈ F, term i)) 2 ν ∧
        lpNorm (joinedErrorProfile H f (∑ i ∈ F, term i)) 2 ν ≤
          (∑ i ∈ F, m i) * lpNorm V 2 ν := by
    induction F using Finset.induction_on with
    | empty =>
      have hzero : joinedErrorProfile H f (0 : ST → ℂ) = 0 := by
        funext x
        simp only [joinedErrorProfile, Pi.zero_apply, smul_zero]
      simp [hzero]
    | @insert i F hi ih =>
      have hpi := hP i (hF (Finset.mem_insert_self i F))
      have hrest := ih (fun j hj ↦ hF (Finset.mem_insert_of_mem hj))
      simp only [Finset.sum_insert hi, joinedErrorProfile_add, add_mul]
      exact ⟨hpi.1.add hrest.1, (lpNorm_add_le hpi.1 (by norm_num)).trans
        (add_le_add hpi.2 hrest.2)⟩
  exact hsum I (fun _ hi ↦ hi)

end NLW
