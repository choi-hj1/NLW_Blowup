module

public import NLW.Scalar.TerminalIteration
public import NLW.Scalar.TerminalForcing

import NLW.Scalar.SliceMeasurable
import NLW.Scalar.TerminalFieldTail
import NLW.Scalar.TerminalPotentialDecay
import NLW.Scalar.WeylBound

/-! # Spatial regularity of the joined terminal fixed point -/

public section

namespace NLW

open Filter Function MeasureTheory Set
open scoped ENNReal FourierTransform

local notation "ST" => ℝ × Space
local notation "μ" => (fun b : ℝ ↦ volume.restrict (Ioi b))
local notation "λ₀" => japaneseBracket
local notation "D" => (fun (H : ℝ → ℝ) n b u ↦ scalarTailDecay H λ₀ n b volume u)

private theorem continuous_joined_scale (h δ : ℝ) : Continuous (sourceScheduleScale h δ) :=
  continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))

/-- Apply a spatial Fourier multiplier and then a fixed physical cutoff. -/
@[expose] noncomputable def scalarLocalizedMultiplier (χ : SchwartzMap Space ℂ)
    (s : ST → ℝ) (u : ST → ℂ) : ℝ → Space → ℂ :=
  scalarSpatialCutoffFourier χ (fun x ↦ s x • u x)

/-- A symbol with polynomial scale loss at each spatial order regularizes
order-minus-one data on every compact time slab, also after a fixed cutoff. -/
theorem memLp_scalarLocalizedMultiplier {H : ℝ → ℝ} (hH : Continuous H)
    (hpos : ∀ a, 0 < H a) (χ : SchwartzMap Space ℂ)
    {s : ST → ℝ} (hs : Measurable s) {u : ST → ℂ} (hu : Measurable u)
    (hbound : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
      ‖s x‖ ≤ C * H x.1 ^ (-(5 * (j : ℝ))) * (λ₀ x.2 ^ j)⁻¹)
    {J : Set ℝ} (hJ : IsCompact J) (n : ℕ)
    (hinput : MemLp (fun x : ST ↦ (λ₀ x.2)⁻¹ • u x) 2 ((volume.restrict J).prod volume)) :
    MemLp (fun x : ST ↦ λ₀ x.2 ^ n • scalarLocalizedMultiplier χ s u x.1 x.2)
      2 ((volume.restrict J).prod volume) := by
  have hj : Measurable (λ₀ : Space → ℝ) := lipschitzWith_japaneseBracket.continuous.measurable
  obtain ⟨C, hC, hbound⟩ := hbound (n + 1)
  have hscale : Continuous (fun a ↦ H a ^ (-(5 * ((n + 1 : ℕ) : ℝ)))) :=
    hH.rpow_const (fun a ↦ Or.inl (hpos a).ne')
  obtain ⟨M, hM⟩ := hJ.bddAbove_image hscale.continuousOn
  apply memLp_scalarSpatialCutoffFourier χ (hs.smul hu) n
  refine hinput.of_le_mul (c := C * M)
    (((hj.comp measurable_snd).pow_const n).smul (hs.smul hu)).aestronglyMeasurable ?_
  have hfst : QuasiMeasurePreserving Prod.fst
      ((volume.restrict J).prod (volume : Measure Space)) (volume.restrict J) :=
    Measure.quasiMeasurePreserving_fst
  filter_upwards [hfst.ae (ae_restrict_mem hJ.isClosed.measurableSet)] with x hx
  have hl : 0 < λ₀ x.2 := japaneseBracket_pos x.2
  change ‖λ₀ x.2 ^ n • (s x • u x)‖ ≤ (C * M) * ‖(λ₀ x.2)⁻¹ • u x‖
  rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hl.le n),
    Real.norm_of_nonneg (inv_nonneg.mpr hl.le)]
  calc
    _ ≤ λ₀ x.2 ^ n * (C * H x.1 ^ (-(5 * ((n + 1 : ℕ) : ℝ))) *
        (λ₀ x.2 ^ (n + 1))⁻¹ * ‖u x‖) := by
      gcongr
      exact hbound x
    _ = (C * H x.1 ^ (-(5 * ((n + 1 : ℕ) : ℝ)))) * ((λ₀ x.2)⁻¹ * ‖u x‖) := by
      rw [pow_succ, mul_inv_rev]
      calc
        _ = (C * H x.1 ^ (-(5 * ((n + 1 : ℕ) : ℝ)))) *
              ((λ₀ x.2 ^ n * (λ₀ x.2 ^ n)⁻¹) * ((λ₀ x.2)⁻¹ * ‖u x‖)) := by ring
        _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ hl.ne'), one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hM (mem_image_of_mem _ hx)) hC)
      (mul_nonneg (inv_nonneg.mpr hl.le) (norm_nonneg _))

private theorem integrable_joined_bracket_moment (K : SchwartzMap Space ℂ) (j : ℕ) :
    Integrable (fun η ↦ λ₀ η ^ j * ‖K η‖) := by
  have hj₀ (η : Space) : 0 ≤ λ₀ η := (japaneseBracket_pos η).le
  have hm := (K.integrable.norm.add (K.integrable_pow_mul volume j)).const_mul ((2 : ℝ) ^ j)
  refine hm.mono' (((lipschitzWith_japaneseBracket.continuous.pow j).mul
    K.continuous.norm).aestronglyMeasurable) (.of_forall fun η ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (hj₀ η) _) (norm_nonneg _))]
  have hbracket : λ₀ η ≤ 2 * max 1 ‖η‖ :=
    (sqrt_one_add_norm_sq_le η).trans (by linarith [le_max_left 1 ‖η‖, le_max_right 1 ‖η‖])
  calc
    _ ≤ (2 * max 1 ‖η‖) ^ j * ‖K η‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hj₀ η) hbracket j) (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_pow, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total ‖η‖ 1 with he | he
      · rw [max_eq_left he, one_pow, one_mul]
        exact le_add_of_nonneg_right (by positivity)
      · rw [max_eq_right he]
        exact le_add_of_nonneg_left (norm_nonneg _)

/-- A fixed spatial cutoff transfers terminal decay from the half-threshold
input tail to the full-threshold output tail. Frequencies below half the
threshold can reach the output only through a large shift of the cutoff kernel. -/
theorem scalar_tail_decay_high_scalarSpatialCutoffFourier
    {H : ℝ → ℝ} (hH : Measurable H) (hpos : ∀ a, 0 < H a) {b : ℝ}
    (hH₁ : ∀ᵐ a ∂μ b, H a ≤ 1) (χ : SchwartzMap Space ℂ)
    {u : ST → ℂ} (hu : Measurable u) (hu₂ : MemLp u 2 (sourceTailMeasure b)) (n : ℕ)
    (hhi : D H n b ({x : ST | (H x.1 ^ 2)⁻¹ / 2 ≤ λ₀ x.2}.indicator u)) :
    D H n b (scalarFrequencyTail H λ₀ 2 (uncurry (scalarSpatialCutoffFourier χ u))) := by
  intro m hm
  let K : SchwartzMap Space ℂ := 𝓕 χ
  let k := ⌈m⌉₊
  let A : Set ST := {x | (H x.1 ^ 2)⁻¹ / 2 ≤ λ₀ x.2}
  let S : Set ST := {x | (H x.1 ^ 2)⁻¹ ≤ λ₀ x.2}
  let w : ST → ℝ := fun x ↦ H x.1 ^ (-m) * λ₀ x.2 ^ n
  let g : ST → ℂ := A.indicator (fun x ↦ w x • u x) + Aᶜ.indicator u
  let d : ST → ℝ := S.indicator w
  let out : ST → ℂ := fun x ↦ d x • scalarSpatialCutoffFourier χ u x.1 x.2
  have hj : Measurable (λ₀ : Space → ℝ) := lipschitzWith_japaneseBracket.continuous.measurable
  have hthreshold : Measurable (fun x : ST ↦ (H x.1 ^ 2)⁻¹) :=
    ((hH.comp measurable_fst).pow_const (2 : ℕ)).inv
  have hA : MeasurableSet A := measurableSet_le (hthreshold.div_const 2) (hj.comp measurable_snd)
  have hS : MeasurableSet S := measurableSet_le hthreshold (hj.comp measurable_snd)
  have hw : Measurable w := ((hH.comp measurable_fst).pow_const (-m)).mul
    ((hj.comp measurable_snd).pow_const n)
  have hd : Measurable d := hw.indicator hS
  have hg : Measurable g := ((hw.smul hu).indicator hA).add (hu.indicator hA.compl)
  have hout : Measurable out := hd.smul (measurable_scalarSpatialCutoffFourier χ hu)
  have hAe : (fun x ↦ w x • A.indicator u x) = A.indicator (fun x ↦ w x • u x) := by
    funext x
    by_cases hx : x ∈ A
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, smul_zero]
  have hg₂ : MemLp g 2 (sourceTailMeasure b) :=
    ((hAe ▸ hhi m hm).add (hu₂.indicator hA.compl.nullMeasurableSet))
  let B : Space → ℝ := fun η ↦ (2 * λ₀ η) ^ (n + k) * ‖K η‖
  have hBη (η : Space) : 0 ≤ B η := by
    exact mul_nonneg (pow_nonneg (mul_nonneg zero_le_two (japaneseBracket_pos η).le) _)
      (norm_nonneg _)
  have hB : Integrable B := by
    simpa only [B, mul_pow, mul_assoc] using
      (integrable_joined_bracket_moment K (n + k)).const_mul ((2 : ℝ) ^ (n + k))
  have hsliced := (memLp_two_prod_iff_slice hg).mp hg₂
  have hs : ∀ᵐ a ∂μ b,
      MemLp (fun ξ ↦ out (a, ξ)) 2 volume ∧
      lpNorm (fun ξ ↦ out (a, ξ)) 2 volume ≤ (∫ η, B η) * lpNorm (fun ξ ↦ g (a, ξ)) 2 volume := by
    filter_upwards [hsliced.1, hH₁] with a ha hle
    let L (ξ η : Space) := d (a, ξ) • (K η * u (a, ξ - η))
    have hL : Measurable (uncurry L) :=
      (hd.comp (measurable_const.prodMk measurable_fst)).smul
        ((K.continuous.measurable.comp measurable_snd).mul
          (hu.comp (measurable_const.prodMk (measurable_fst.sub measurable_snd))))
    have hdom (ξ η : Space) : ‖L ξ η‖ ≤ B η * ‖g (a, ξ - η)‖ := by
      have hBnorm := mul_nonneg (hBη η) (norm_nonneg (g (a, ξ - η)))
      by_cases hξ : (a, ξ) ∈ S
      swap
      · simpa only [L, d, indicator_of_notMem hξ, zero_smul, norm_zero] using hBnorm
      have hξ' : (H a ^ 2)⁻¹ ≤ λ₀ ξ := hξ
      have hw₀ : 0 ≤ w (a, ξ) :=
        mul_nonneg (Real.rpow_nonneg (hpos a).le _) (pow_nonneg (japaneseBracket_pos ξ).le _)
      have hshift : λ₀ ξ ≤ λ₀ (ξ - η) + ‖η‖ := by
        simpa only [sub_add_cancel] using japaneseBracket_add_le (ξ - η) η
      have hη : 1 ≤ 2 * λ₀ η := by linarith only [one_le_japaneseBracket η]
      dsimp only [L, d]
      rw [indicator_of_mem hξ, norm_smul, Real.norm_of_nonneg hw₀, norm_mul]
      by_cases hin : (a, ξ - η) ∈ A
      · have hpeetre : λ₀ ξ ≤ (2 * λ₀ η) * λ₀ (ξ - η) := by
          simpa only [sub_add_cancel] using japaneseBracket_add_le_mul (ξ - η) η
        have hpow := pow_le_pow_left₀ (japaneseBracket_pos ξ).le hpeetre n
        have hweights : w (a, ξ) ≤ (2 * λ₀ η) ^ (n + k) * w (a, ξ - η) := by
          dsimp only [w]
          rw [mul_pow] at hpow
          rw [pow_add]
          calc
            _ ≤ H a ^ (-m) * ((2 * λ₀ η) ^ n * λ₀ (ξ - η) ^ n) :=
              mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (hpos a).le _)
            _ ≤ _ := by
              rw [show H a ^ (-m) * ((2 * λ₀ η) ^ n * λ₀ (ξ - η) ^ n) =
                ((2 * λ₀ η) ^ n * 1) * (H a ^ (-m) * λ₀ (ξ - η) ^ n) by ring]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (one_le_pow₀ hη)
                  (pow_nonneg (zero_le_one.trans hη) _))
                (mul_nonneg (Real.rpow_nonneg (hpos a).le _)
                  (pow_nonneg (japaneseBracket_pos (ξ - η)).le _))
        simp only [g, Pi.add_apply, indicator_of_mem hin, indicator_of_notMem
          (show (a, ξ - η) ∉ Aᶜ from fun h ↦ h hin), add_zero, norm_smul, B]
        rw [Real.norm_of_nonneg (show 0 ≤ w (a, ξ - η) from
          mul_nonneg (Real.rpow_nonneg (hpos a).le _) (pow_nonneg (japaneseBracket_pos (ξ - η)).le _))]
        calc
          _ ≤ ((2 * λ₀ η) ^ (n + k) * w (a, ξ - η)) * (‖K η‖ * ‖u (a, ξ - η)‖) :=
            mul_le_mul_of_nonneg_right hweights (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = _ := by ring
      · have hin' : λ₀ (ξ - η) < (H a ^ 2)⁻¹ / 2 := lt_of_not_ge hin
        have hξle : λ₀ ξ ≤ 2 * λ₀ η := by
          linarith only [hshift, hξ', hin', norm_le_japaneseBracket η]
        have ht : H a ^ (-m) ≤ (2 * λ₀ η) ^ k := by
          calc
            _ ≤ H a ^ (-(2 * (k : ℝ))) :=
              Real.rpow_le_rpow_of_exponent_ge (hpos a) hle (by
                have hmk : m ≤ (k : ℝ) := Nat.le_ceil _
                linarith only [hmk, Nat.cast_nonneg (α := ℝ) k])
            _ = ((H a ^ 2)⁻¹) ^ k := by
              rw [Real.rpow_neg (hpos a).le, Real.rpow_mul (hpos a).le,
                Real.rpow_two, Real.rpow_natCast, inv_pow]
            _ ≤ _ := pow_le_pow_left₀ (inv_nonneg.mpr (sq_nonneg _)) (hξ'.trans hξle) k
        have hweights : w (a, ξ) ≤ (2 * λ₀ η) ^ (n + k) := by
          rw [pow_add, mul_comm]
          exact mul_le_mul ht (pow_le_pow_left₀ (japaneseBracket_pos ξ).le hξle n)
            (pow_nonneg (japaneseBracket_pos ξ).le _) (pow_nonneg (zero_le_one.trans hη) _)
        simp only [g, Pi.add_apply, indicator_of_notMem hin,
          indicator_of_mem (show (a, ξ - η) ∈ Aᶜ from hin), zero_add, B]
        exact (mul_le_mul_of_nonneg_right hweights
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (mul_assoc _ _ _).symm
    obtain ⟨_, hmem, hnorm⟩ := memLp_integral_of_norm_le_shift hL.aestronglyMeasurable hB
      (.of_forall hBη) ha (.of_forall fun ξ ↦ .of_forall (hdom ξ))
    have heq : (fun ξ ↦ ∫ η, L ξ η) = fun ξ ↦ out (a, ξ) := by
      funext ξ
      simp only [L, out, scalarSpatialCutoffFourier, complexConvolution, ← integral_smul, K]
    exact ⟨heq ▸ hmem, heq ▸ hnorm⟩
  have h₂ := (memLp_two_prod_iff_slice hout).mpr ⟨hs.mono fun _ ha ↦ ha.1,
    hsliced.2.of_le_mul (c := ∫ η, B η) (measurable_lpNorm_slice hout 2).aestronglyMeasurable
      (hs.mono fun _ ha ↦ by simpa only [Real.norm_of_nonneg lpNorm_nonneg] using ha.2)⟩
  apply h₂.ae_eq
  refine .of_forall fun x ↦ ?_
  change out x = w x • S.indicator (uncurry (scalarSpatialCutoffFourier χ u)) x
  by_cases hx : x ∈ S
  · simp only [out, d, indicator_of_mem hx, uncurry]
  · simp only [out, d, indicator_of_notMem hx, zero_smul, smul_zero]

/-- The smoothed high-frequency tail needs all time weights only at spatial
order zero of the original input. The multiplier supplies the higher orders
and the Schwartz cutoff supplies the decay for shifts from below the threshold. -/
theorem scalar_tail_decay_high_scalarLocalizedMultiplier
    {H : ℝ → ℝ} (hH : Measurable H) (hpos : ∀ a, 0 < H a) {b : ℝ}
    (hH₁ : ∀ᵐ a ∂μ b, H a ≤ 1) (χ : SchwartzMap Space ℂ)
    {u : ST → ℂ} (hu : Measurable u) (hu₂ : MemLp u 2 (sourceTailMeasure b))
    (hhi : D H 0 b ({x : ST | (H x.1 ^ 2)⁻¹ / 2 ≤ λ₀ x.2}.indicator u))
    {s : ST → ℝ} (hs : Measurable s) (n : ℕ)
    (hbound : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
      ‖s x‖ ≤ C * H x.1 ^ (-(5 * (j : ℝ))) * (λ₀ x.2 ^ j)⁻¹) :
    D H n b (scalarFrequencyTail H λ₀ 2 (uncurry (scalarLocalizedMultiplier χ s u))) := by
  let A : Set ST := {x | (H x.1 ^ 2)⁻¹ / 2 ≤ λ₀ x.2}
  obtain ⟨C₀, _, hC₀⟩ := hbound 0
  have h₂ : MemLp (fun x ↦ s x • u x) 2 (sourceTailMeasure b) := by
    apply hu₂.of_le_mul (c := C₀) (hs.smul hu).aestronglyMeasurable
    refine .of_forall fun x ↦ ?_
    change ‖s x • u x‖ ≤ C₀ * ‖u x‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero, pow_zero, inv_one, mul_one]
        using hC₀ x) (norm_nonneg _)
  apply scalar_tail_decay_high_scalarSpatialCutoffFourier hH hpos hH₁ χ (hs.smul hu) h₂ n
  obtain ⟨C, _, hC⟩ := hbound n
  have hs' : Measurable (fun x : ST ↦ λ₀ x.2 ^ n * s x) :=
    ((lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd).pow_const n).mul hs
  have hC' (x : ST) : ‖λ₀ x.2 ^ n * s x‖ ≤ C * H x.1 ^ (-(5 * (n : ℝ))) := by
    have hξ := pow_pos (japaneseBracket_pos x.2) n
    rw [norm_mul, Real.norm_of_nonneg hξ.le]
    calc
      _ ≤ λ₀ x.2 ^ n * (C * H x.1 ^ (-(5 * (n : ℝ))) * (λ₀ x.2 ^ n)⁻¹) :=
        mul_le_mul_of_nonneg_left (hC x) hξ.le
      _ = _ := by rw [mul_left_comm, mul_inv_cancel₀ hξ.ne', mul_one]
  have hsmul := hhi.smul_of_norm_le_inv_rpow hH hpos hs'.aestronglyMeasurable
    (show 0 ≤ 5 * (n : ℝ) by positivity) (.of_forall hC')
  intro m hm
  apply (hsmul m hm).ae_eq
  refine .of_forall fun x ↦ ?_
  change (H x.1 ^ (-m) * λ₀ x.2 ^ 0) • ((λ₀ x.2 ^ n * s x) • A.indicator u x) =
    (H x.1 ^ (-m) * λ₀ x.2 ^ n) • A.indicator (fun y ↦ s y • u y) x
  by_cases hx : x ∈ A
  · simp only [indicator_of_mem hx, pow_zero, mul_one, smul_smul, mul_assoc]
  · simp only [indicator_of_notMem hx, smul_zero]

/-- For the decoded nonproduct fixed point, the joined field and velocity
satisfy the two local spatial Sobolev estimates used by the graph closure.
At each induction step the joined field enters the polynomial through its
second-power high tail. The potential term is estimated by its Fourier
moments at the current order. -/
theorem scalar_terminal_graph_sobolev_of_nonproduct_fixedPoint
    {p : ℕ} {h δ γ b : ℝ} {A t : ℕ → ℝ}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hb₀ : 0 ≤ b)
    (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (hb : 0 < Real.log (sourceScheduleScale h δ b)⁻¹)
    (hsmall : (↑(p + 1) : ℝ) * sourceScheduleScale h δ b ^ 2 ≤ 1)
    {f : ℝ → ℝ} {W : ST → ℝ} {F F' : Lp ℂ 2 (sourceTailMeasure b)}
    {R : ST → ℂ} {c : ℕ → ℝ → Space → ℂ}
    {q : Lp ℂ 2 (sourceTailMeasure b) → ℝ → Space → ℂ}
    (hEq : ∀ᵐ x ∂sourceTailMeasure b, sourceDecode (sourceScheduleScale h δ) f W F x =
      R x - ∑ l ∈ Finset.Icc 2 p, nonproductProfile (sourceScheduleScale h δ) (c l) q
        (fun _ : Fin l ↦ F) x)
    (hf : Measurable f) (hW : Measurable W)
    (hpos : ∀ᵐ x ∂sourceTailMeasure b,
      0 < sourceScheduleScale h δ x.1 ∧ sourceScheduleScale h δ x.1 < 1 ∧ 0 < W x)
    (hweight : ∀ᵐ x ∂sourceTailMeasure b,
      1 ≤ sourceTimeWeight (sourceScheduleScale h δ) x.1 * W x)
    (hR : Measurable R)
    (hc : ∀ l ∈ Finset.Icc 2 p, Measurable (uncurry (c l)))
    {CR : ℕ → ℝ} {Cc : ℕ → ℕ → ℝ}
    (hCR : ∀ j, 0 ≤ CR j) (hCc : ∀ l ∈ Finset.Icc 2 p, ∀ j, 0 ≤ Cc l j)
    (hRderiv : ∀ j : ℕ, ∀ᵐ a ∂μ b,
      MemLp (fun ξ ↦ λ₀ ξ ^ j • R (a, ξ)) 2 volume ∧
      lpNorm (fun ξ ↦ λ₀ ξ ^ j • R (a, ξ)) 2 volume ≤
        CR j * sourceScheduleScale h δ a ^ (-2 - (j : ℝ) / 2))
    (hcderiv : ∀ l ∈ Finset.Icc 2 p, ∀ j : ℕ, ∀ᵐ a ∂μ b,
      MemLp (fun ξ ↦ λ₀ ξ ^ j • c l a ξ) 2 volume ∧
      lpNorm (fun ξ ↦ λ₀ ξ ^ j • c l a ξ) 2 volume ≤
        Cc l j * sourceScheduleScale h δ a ^ (-2 - (j : ℝ) / 2))
    (hci : ∀ l ∈ Finset.Icc 2 p, ∀ᵐ a ∂μ b, Integrable (c l a))
    (hq : Measurable (uncurry (q F))) (hqi : ∀ᵐ a ∂μ b, Integrable (q F a))
    {dc dq : ℝ} (hdc : 0 ≤ dc) (hdq : 0 ≤ dq)
    (hcm : ∀ l ∈ Finset.Icc 2 p,
      MemLp (fun a ↦ sourceScheduleScale h δ a ^ dc * lpNorm (c l a) 1 volume) ∞ (μ b))
    (hqm : MemLp (fun a ↦ sourceScheduleScale h δ a ^ dq * lpNorm (q F a) 1 volume) ∞ (μ b))
    {ps es dps des : ST → ℝ} (hps : Measurable ps) (hes : Measurable es)
    (hdps : Measurable dps) (hdes : Measurable des)
    {B₀ B₁ : ℝ} (hB₀ : ∀ x, ‖1 - ps x‖ ≤ B₀)
    (hB₁ : ∀ᵐ x ∂sourceTailMeasure b, ‖1 - ps x - es x‖ ≤ B₁)
    (hsupp : ∀ x, λ₀ x.2 < (sourceScheduleScale h δ x.1 ^ 4)⁻¹ → 1 - ps x = 0)
    (herror : ∀ N j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂sourceTailMeasure b,
      ‖es x‖ ≤ C * sourceScheduleScale h δ x.1 ^ (N : ℝ) * (λ₀ x.2 ^ j)⁻¹)
    (hP : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
      ‖ps x + es x‖ ≤ C * sourceScheduleScale h δ x.1 ^ (-(5 * (j : ℝ))) * (λ₀ x.2 ^ j)⁻¹)
    (hdP : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
      ‖dps x + des x‖ ≤ C * sourceScheduleScale h δ x.1 ^ (-(5 * (j : ℝ))) *
        (λ₀ x.2 ^ j)⁻¹)
    (χ : SchwartzMap Space ℂ) {w dw z dz comm : ST → ℂ} {v : ℝ → Space → ℂ}
    (hw : Measurable w) (hdw : Measurable dw) (hz : Measurable z) (hdz : Measurable dz)
    (hv : Measurable (uncurry v))
    (hw₂ : MemLp w 2 (sourceTailMeasure b))
    (hwHigh : D (sourceScheduleScale h δ) 0 b
      ({x : ST | (sourceScheduleScale h δ x.1 ^ 2)⁻¹ / 2 ≤ λ₀ x.2}.indicator w))
    (hdwNeg : ∀ J : Set ℝ, J ⊆ Ioi b → IsCompact J →
      MemLp (fun x : ST ↦ (λ₀ x.2)⁻¹ • dw x) 2 ((volume.restrict J).prod volume))
    (hz₄ : MemLp (fun x ↦ (backwardWaveWeight h δ γ A t 0 x.1 *
      d4 (sourceScheduleScale h δ x.1) (λ₀ x.2)) • z x) 2 (sourceTailMeasure b))
    (hdz₃ : MemLp (fun x ↦ (backwardWaveWeight h δ γ A t 0 x.1 *
      (d4 (sourceScheduleScale h δ x.1) (λ₀ x.2) * (λ₀ x.2)⁻¹)) • dz x)
      2 (sourceTailMeasure b))
    (hvMoment : ∀ n : ℕ, ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ᵐ a ∂μ b,
      Integrable (fun η ↦ λ₀ η ^ n * ‖v a η‖) ∧
      (∫ η, λ₀ η ^ n * ‖v a η‖) ≤ C * sourceScheduleScale h δ a ^ (-L))
    (hcomm : ∀ n : ℕ, 4 ≤ n → D (sourceScheduleScale h δ) n b comm)
    (hcorrected : ∀ᵐ x ∂sourceTailMeasure b,
      sourceDecode (sourceScheduleScale h δ) f W F' x =
        sourceDecode (sourceScheduleScale h δ) f W F x - comm x -
          complexConvolution (v x.1) (fun ξ ↦ z (x.1, ξ)) x.2)
    (hgain : ∀ n : ℕ, 4 ≤ n →
      D (sourceScheduleScale h δ) n b
        (fun x ↦ (1 - ps x - es x) • sourceDecode (sourceScheduleScale h δ) f W F' x) →
      D (sourceScheduleScale h δ) (n + 1) b z ∧ D (sourceScheduleScale h δ) n b dz)
    {q' : ℝ → Space → ℂ}
    (hqrep : ∀ᵐ x ∂sourceTailMeasure b, q F x.1 x.2 =
      scalarLocalizedMultiplier χ (fun y ↦ ps y + es y) w x.1 x.2 +
        scalarSpatialCutoffFourier χ z x.1 x.2)
    (hq'rep : ∀ᵐ x ∂sourceTailMeasure b, q' x.1 x.2 =
      (scalarLocalizedMultiplier χ (fun y ↦ ps y + es y) dw x.1 x.2 +
        scalarLocalizedMultiplier χ (fun y ↦ dps y + des y) w x.1 x.2) +
        scalarSpatialCutoffFourier χ dz x.1 x.2) :
    (∀ (n : ℕ) (J : Set ℝ), J ⊆ Ioi b → IsCompact J →
      MemLp (fun x : ST ↦ λ₀ x.2 ^ n • q F x.1 x.2) 2 ((volume.restrict J).prod volume)) ∧
    (∀ (n : ℕ) (J : Set ℝ), J ⊆ Ioi b → IsCompact J →
      MemLp (fun x : ST ↦ λ₀ x.2 ^ n • q' x.1 x.2) 2 ((volume.restrict J).prod volume)) := by
  let H := sourceScheduleScale h δ
  have hH : Continuous H := continuous_joined_scale h δ
  have hH₀ (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hj : Measurable (λ₀ : Space → ℝ) := lipschitzWith_japaneseBracket.continuous.measurable
  have hj₀ (ξ : Space) : 0 ≤ λ₀ ξ := (japaneseBracket_pos ξ).le
  have hH₁ : ∀ᵐ a ∂μ b, H a ≤ 1 := by
    have htime : ∀ᵐ a ∂μ b, a ∈ Ioi b := ae_restrict_mem measurableSet_Ioi
    filter_upwards [htime] with a ha
    have he : Real.exp (-δ * a) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le)
        (hb₀.trans ha.le))
    exact (mul_le_of_le_one_right hh.le he).trans hh₁
  have hregular (n : ℕ) := scalar_tail_decay_high_scalarLocalizedMultiplier hH.measurable
    hH₀ hH₁ χ hw hw₂ hwHigh (hps.add hes) n hP
  have hwNeg (J : Set ℝ) (hJb : J ⊆ Ioi b) (_ : IsCompact J) :
      MemLp (fun x : ST ↦ (λ₀ x.2)⁻¹ • w x) 2 ((volume.restrict J).prod volume) := by
    have hle : (volume.restrict J).prod (volume : Measure Space) ≤ sourceTailMeasure b :=
      Measure.prod_mono (Measure.restrict_mono hJb le_rfl) le_rfl
    refine (hw₂.mono_measure hle).of_le
      (((hj.comp measurable_snd).inv).smul hw).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    change ‖(λ₀ x.2)⁻¹ • w x‖ ≤ ‖w x‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hj₀ x.2))]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((inv_le_one₀ (japaneseBracket_pos _)).2 (one_le_japaneseBracket _))
  have hFNeg := memLp_inv_bracket_smul_sourceDecode hH.measurable hf hW hpos hweight F
  have hRt (n : ℕ) : D H n b (scalarFrequencyTail H λ₀ 4 R) :=
    scalar_frequency_tail_decay hh hh₁ hδ hb₀ hj hj₀ hR CR hCR hRderiv (Or.inr rfl) n
  have hct (l : ℕ) (hl : l ∈ Finset.Icc 2 p) (n : ℕ) :
      D H n b (scalarFrequencyTail H λ₀ 2 (uncurry (c l))) :=
    scalar_frequency_tail_decay hh hh₁ hδ hb₀ hj hj₀ (hc l hl) (Cc l) (hCc l hl)
      (hcderiv l hl) (Or.inl rfl) n
  have hpot (n : ℕ) (hzn : D H n b z) :
      D H n b (fun x ↦ complexConvolution (v x.1) (fun ξ ↦ z (x.1, ξ)) x.2) := by
    obtain ⟨L, C, hL, hC, hm⟩ := hvMoment n
    exact (hzn.complexConvolution (z := fun a ξ ↦ z (a, ξ)) hH.measurable hH₀ hL hC hv hz hm).2
  have hstep (n : ℕ) (hn : 4 ≤ n) (hzn : D H n b z) :
      D H (n + 1) b z ∧ D H n b dz := by
    let K : SchwartzMap Space ℂ := 𝓕 χ
    have hjoin := scalar_tail_decay_joined_field hH.measurable hH₀ hz
      K.continuous.measurable (integrable_joined_bracket_moment K n) hzn (hregular n)
    have hcut : ∀ᵐ x ∂sourceTailMeasure b,
        scalarFrequencyTail H λ₀ 2
          (fun x ↦ scalarLocalizedMultiplier χ (fun y ↦ ps y + es y) w x.1 x.2 +
            complexConvolution K (fun ξ ↦ z (x.1, ξ)) x.2) x =
        scalarFrequencyTail H λ₀ 2 (uncurry (q F)) x := by
      filter_upwards [hqrep] with x hx
      by_cases hx' : x ∈ {y : ST | (H y.1 ^ 2)⁻¹ ≤ λ₀ y.2}
      · simpa only [scalarFrequencyTail, indicator_of_mem hx', K, scalarSpatialCutoffFourier, uncurry] using hx.symm
      · simp only [scalarFrequencyTail, indicator_of_notMem hx']
    have hqt := hjoin.congr hcut
    have hforcing := scalar_tail_decay_projected_sourceDecode_of_nonproduct_fixedPoint
      hh hδ.le hsmall hEq hR hRt hc hq hci hqi hdc hdq hcm hqm
      (fun l hl ↦ hct l hl n) hqt hFNeg hps hes hB₀ hsupp herror
    exact hgain n hn (scalar_tail_decay_projected_corrected_source
      ((measurable_const.sub hps).sub hes) hB₁ hH.measurable hH₀ hcorrected
      hforcing (hcomm n hn) (hpot n hzn))
  have hbase : D H 4 b z ∧ D H 3 b dz :=
    scalar_terminal_tail_decay hh hδ ht hA hb hj japaneseBracket_pos hz hdz hz₄ hdz₃
  have hall (k : ℕ) : D H (k + 4) b z ∧ D H (k + 3) b dz := by
    induction k with
    | zero => exact hbase
    | succ k ih =>
      simpa only [Nat.succ_add, Nat.add_succ] using hstep (k + 4) (Nat.le_add_left 4 k) ih.1
  have htail (n : ℕ) : D H n b z ∧ D H (n - 1) b dz :=
    ⟨(hall n).1.mono_order hj one_le_japaneseBracket (Nat.le_add_right n 4),
      (hall n).2.mono_order hj one_le_japaneseBracket
        ((Nat.sub_le n 1).trans (Nat.le_add_right n 3))⟩
  have hregularLocal (n : ℕ) (J : Set ℝ) (hJb : J ⊆ Ioi b) (hJ : IsCompact J) :=
    memLp_scalarLocalizedMultiplier hH hH₀ χ (hps.add hes) hw hP hJ n (hwNeg J hJb hJ)
  have hregularVelocity (n : ℕ) (J : Set ℝ) (hJb : J ⊆ Ioi b) (hJ : IsCompact J) :
      MemLp (fun x : ST ↦ λ₀ x.2 ^ n •
        (scalarLocalizedMultiplier χ (fun y ↦ ps y + es y) dw x.1 x.2 +
          scalarLocalizedMultiplier χ (fun y ↦ dps y + des y) w x.1 x.2))
        2 ((volume.restrict J).prod volume) := by
    rw [show (fun x : ST ↦ λ₀ x.2 ^ n •
        (scalarLocalizedMultiplier χ (fun y ↦ ps y + es y) dw x.1 x.2 +
          scalarLocalizedMultiplier χ (fun y ↦ dps y + des y) w x.1 x.2)) =
        (fun x : ST ↦ λ₀ x.2 ^ n • scalarLocalizedMultiplier χ (fun y ↦ ps y + es y) dw x.1 x.2) +
        (fun x : ST ↦ λ₀ x.2 ^ n • scalarLocalizedMultiplier χ (fun y ↦ dps y + des y) w x.1 x.2) by
      funext x
      exact smul_add _ _ _]
    exact (memLp_scalarLocalizedMultiplier hH hH₀ χ (hps.add hes) hdw hP hJ n
      (hdwNeg J hJb hJ)).add (memLp_scalarLocalizedMultiplier hH hH₀ χ
        (hdps.add hdes) hw hdP hJ n (hwNeg J hJb hJ))
  obtain ⟨hqLocal, hq'Local⟩ :=
    scalar_terminal_graph_sobolev hz hdz hH hH₀ htail χ
      (dw := fun a ξ ↦ scalarLocalizedMultiplier χ (fun y ↦ ps y + es y) dw a ξ +
        scalarLocalizedMultiplier χ (fun y ↦ dps y + des y) w a ξ) hregularLocal hregularVelocity
  constructor
  · intro n J hJb hJ
    have hle : (volume.restrict J).prod (volume : Measure Space) ≤ sourceTailMeasure b :=
      Measure.prod_mono (Measure.restrict_mono hJb le_rfl) le_rfl
    apply (hqLocal n J hJb hJ).ae_eq
    filter_upwards [ae_mono hle hqrep] with x hx
    exact congrArg (λ₀ x.2 ^ n • ·) hx.symm
  · intro n J hJb hJ
    have hle : (volume.restrict J).prod (volume : Measure Space) ≤ sourceTailMeasure b :=
      Measure.prod_mono (Measure.restrict_mono hJb le_rfl) le_rfl
    apply (hq'Local n J hJb hJ).ae_eq
    filter_upwards [ae_mono hle hq'rep] with x hx
    exact congrArg (λ₀ x.2 ^ n • ·) hx.symm

end NLW
