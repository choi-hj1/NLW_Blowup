module

public import NLW.Acoustic.OutwardFoliationSource
public import NLW.Acoustic.OutwardFoliationLimit
import all NLW.Acoustic.AcousticTubeLimit
import all NLW.Acoustic.GraphCarrierDilationApproximation
import all NLW.Acoustic.OutwardFoliationSource
import all NLW.Acoustic.TimeLineOutwardContJetMul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Strong approximation of weak jets on the time line

The continuation in the proof of Theorem 3(ii). A weak jet of order `k` on the cylinder over a ball,
vanishing inside a smaller sphere, is the strong limit, with all its derivatives through order `k`,
of smooth functions vanishing inside that sphere. The construction is the spatial dilation followed
by mollification used for the outward source; the point here is the convergence of every derivative,
which is needed to change variables in a weak solution of a second order equation.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Convolution Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "D" => timeLineOutwardContWordDeriv
local notation "Ω[" R "]" => SProd.sprod (Set.univ : Set ℝ) (Metric.ball (0 : Space) R)
local notation "mulL" => ContinuousLinearMap.mul ℝ ℝ

local instance tiltedLineSource_isAddHaar : (volume : Measure ST).IsAddHaarMeasure :=
  inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure Space)).IsAddHaarMeasure)

private theorem tiltedLine_sum_count (w : List (Fin 4)) : ∑ j, w.count j = w.length := by
  induction w with
  | nil => simp
  | cons i w ih => simp [List.count_cons, Finset.sum_add_distrib, ih]

/-- A word whose letters are counted by a multiindex computes the entry of the
multiindex, for a family of smooth functions satisfying the derivative rows on
an open set. -/
private theorem tiltedLine_word_eq_entry {k : ℕ} {O : Set ST} (hO : IsOpen O)
    {f : AcousticMultiIndex k → ST → ℝ}
    (hrow : ∀ (a b : AcousticMultiIndex k) (i : Fin 4), a.IsSuccessor b i →
      EqOn (spacetimeBasisPartial i (f a)) (f b) O) (w : List (Fin 4)) :
    ∀ a : AcousticMultiIndex k, (∀ j, w.count j = (a.val j : ℕ)) →
      EqOn (D w (f (AcousticMultiIndex.zero k))) (f a) O := by
  induction w with
  | nil =>
    intro a ha z _
    have : a = AcousticMultiIndex.zero k := by
      refine Subtype.ext (funext fun j ↦ Fin.ext ?_)
      have h := ha j
      rw [List.count_nil] at h
      exact h.symm
    rw [this]
    rfl
  | cons i w ih =>
    intro b hb z hz
    have hsum (c : AcousticMultiIndex k) (v : List (Fin 4))
        (h : ∀ j, v.count j = (c.val j : ℕ)) : c.order = v.length := by
      rw [← tiltedLine_sum_count v]
      exact Finset.sum_congr rfl fun j _ ↦ (h j).symm
    have hle : w.length < k := by
      have h₁ := hsum b _ hb
      have h₂ : b.order ≤ k := b.property
      rw [h₁, List.length_cons] at h₂
      omega
    have hcount (j : Fin 4) : w.count j < k + 1 :=
      Nat.lt_succ_of_le (List.count_le_length.trans hle.le)
    let a : AcousticMultiIndex k := ⟨fun j ↦ ⟨w.count j, hcount j⟩, by
      change ∑ j, w.count j ≤ k
      rw [tiltedLine_sum_count w]
      exact hle.le⟩
    have hab : a.IsSuccessor b i := fun j ↦ by
      change (b.val j : ℕ) = w.count j + if j = i then 1 else 0
      rw [← hb j, List.count_cons]
      simp only [beq_iff_eq, eq_comm (a := i)]
    have he : D w (f (AcousticMultiIndex.zero k)) =ᶠ[𝓝 z] f a :=
      eventually_of_mem (hO.mem_nhds hz) (ih a fun _ ↦ rfl)
    rw [outwardFoliation_word_cons, spacetimeBasisPartial, he.fderiv_eq]
    exact hrow a b i hab hz

/-- One step of the approximation: the dilation by `1 + s` followed by a
mollification at a smaller scale, with the formula for every derivative. -/
private theorem exists_tiltedLine_source_single {k : ℕ} {R t₀ s : ℝ} (ht₀ : 0 < t₀)
    (htR : t₀ < R) (hs : 0 < s) (hs₁ : s ≤ 1)
    (G : AcousticSegmentJet k univ (Metric.ball (0 : Space) R))
    (hG : ∀ (a b : AcousticMultiIndex k) (i : Fin 4), a.IsSuccessor b i →
      AcousticSegmentIBP (Ω[R]) i (G a) (G b))
    (h0 : ∀ᵐ z ∂volume.restrict (Ω[R]), ‖z.2‖ < t₀ → G (AcousticMultiIndex.zero k) z = 0) :
    ∃ ρ f : ST → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ (∀ z, 0 ≤ ρ z) ∧ ∫ z, ρ z = 1 ∧
      tsupport ρ ⊆ Metric.closedBall 0 (s * min t₀ 1 / 8) ∧ ContDiff ℝ ∞ f ∧
      (∀ z : ST, ‖z.2‖ ≤ t₀ → f z = 0) ∧
      ∀ a : AcousticMultiIndex k, MemLp (D (outwardFoliationIndexWord a) f) 2
          (volume.restrict (Ω[R])) ∧
        eLpNorm (D (outwardFoliationIndexWord a) f) 2 (volume.restrict (Ω[R])) ≤
          ENNReal.ofReal (8 * ‖G‖) ∧
        EqOn (D (outwardFoliationIndexWord a) f) ((1 + s)⁻¹ ^ a.spatialOrder •
          ((fun z : ST ↦ (Ω[R]).indicator (G a) (z.1, (1 + s)⁻¹ • z.2)) ⋆[mulL, volume] ρ))
            (Ω[R]) := by
  have hR : 0 < R := ht₀.trans htR
  set η : ℝ := s * min t₀ 1 / 8 with hηdef
  have hmin : 0 < min t₀ 1 := lt_min ht₀ one_pos
  have hη : 0 < η := by positivity
  have hst : 0 < s * t₀ := by positivity
  have hηt : η ≤ s * t₀ / 8 := by
    rw [hηdef]
    gcongr
    exact min_le_left _ _
  have hηR : η < s * R := by
    have : s * t₀ < s * R := mul_lt_mul_of_pos_left htR hs
    linarith
  set c : ℝ := (1 + s)⁻¹ with hcdef
  have hc0 : 0 < c := by positivity
  have hm (r : ℝ) : MeasurableSet (Ω[r]) := MeasurableSet.univ.prod Metric.isOpen_ball.measurableSet
  obtain ⟨v, ρ, hv, hvn, hρ, hcρ, hn, hm1, hsup, hf, hrow⟩ :=
    exists_smooth_acousticSegmentJet_spatial_dilation hs hη hηR G hG
  let a₀ := AcousticMultiIndex.zero k
  let F (a : AcousticMultiIndex k) : ST → ℝ := (Ω[R / c]).indicator (v a)
  let f (a : AcousticMultiIndex k) : ST → ℝ := F a ⋆[mulL, volume] ρ
  have hF (a : AcousticMultiIndex k) : MemLp (F a) 2 volume :=
    (memLp_indicator_iff_restrict (hm _).nullMeasurableSet).mpr (Lp.memLp (v a))
  have hFe (a : AcousticMultiIndex k) : F a =ᵐ[volume]
      fun z : ST ↦ c ^ a.spatialOrder * (Ω[R]).indicator (G a) (z.1, c • z.2) := by
    have he := (ae_restrict_iff' (hm (R / c))).mp (hv a)
    filter_upwards [he] with z hz
    have hpre : ((z.1, c • z.2) : ST) ∈ Ω[R] ↔ z ∈ Ω[R / c] := by
      simp only [mem_prod, mem_univ, true_and, mem_ball_zero_iff, norm_smul,
        Real.norm_of_nonneg hc0.le, lt_div_iff₀ hc0, mul_comm]
    by_cases hz' : z ∈ Ω[R / c]
    · rw [show F a z = v a z from indicator_of_mem hz' _, indicator_of_mem (hpre.mpr hz')]
      exact hz hz'
    · rw [show F a z = 0 from indicator_of_notMem hz' _, indicator_of_notMem (mt hpre.mp hz'),
        mul_zero]
  have hfeq (a : AcousticMultiIndex k) : f a = c ^ a.spatialOrder •
      ((fun z : ST ↦ (Ω[R]).indicator (G a) (z.1, c • z.2)) ⋆[mulL, volume] ρ) := by
    funext z
    rw [show f a z = ∫ y, F a y * ρ (z - y) from rfl, Pi.smul_apply, convolution_def, smul_eq_mul,
      ← integral_const_mul]
    refine integral_congr_ae ((hFe a).mono fun y hy ↦ ?_)
    change F a y * ρ (z - y) = _
    rw [hy]
    exact mul_assoc _ _ _
  have hbound (a : AcousticMultiIndex k) : eLpNorm (f a) 2 volume ≤ ENNReal.ofReal (8 * ‖G‖) := by
    refine (eLpNorm_two_acoustic_convolution_le hρ hcρ hn hm1 (hF a)).trans ?_
    have h₁ : eLpNorm (F a) 2 volume = _ :=
      (eLpNorm_indicator_eq_eLpNorm_restrict (hm _).nullMeasurableSet).trans (hvn a)
    rw [h₁]
    have hc₁ : c ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hpow : ENNReal.ofReal (c ^ a.spatialOrder) ≤ 1 :=
      ENNReal.ofReal_le_one.mpr (pow_le_one₀ hc0.le hc₁)
    have hJ : ENNReal.ofReal (c ^ 3)⁻¹ ≤ 8 := by
      rw [show (c ^ 3)⁻¹ = (1 + s) ^ 3 by rw [hcdef, inv_pow, inv_inv]]
      have hh := pow_le_pow_left₀ (show 0 ≤ 1 + s by positivity)
        (show 1 + s ≤ 2 by linarith only [hs₁]) 3
      norm_num at hh
      simpa using hh
    have hJ' : ENNReal.ofReal (c ^ 3)⁻¹ ^ (1 / 2 : ℝ) ≤ 8 :=
      (ENNReal.rpow_le_rpow hJ (by norm_num : 0 ≤ (1 / 2 : ℝ))).trans
        (by simpa only [ENNReal.rpow_one] using (ENNReal.rpow_le_rpow_of_exponent_le
          (show (1 : ENNReal) ≤ 8 by norm_num) (show (1 / 2 : ℝ) ≤ 1 by norm_num)))
    have hnorm : eLpNorm (G a : ST → ℝ) 2 (volume.restrict (Ω[R])) ≤ ENNReal.ofReal ‖G‖ := by
      rw [← ENNReal.ofReal_toReal (Lp.memLp (G a)).eLpNorm_ne_top, ← Lp.norm_def]
      exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le G a)
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
      show ENNReal.ofReal (8 : ℝ) = 8 by norm_num]
    exact (mul_le_mul' (mul_le_mul' hpow hJ') hnorm).trans_eq (by rw [one_mul])
  have hO : IsOpen (Ω[R]) := isOpen_univ.prod Metric.isOpen_ball
  have hword (a : AcousticMultiIndex k) :
      EqOn (D (outwardFoliationIndexWord a) (f a₀)) (f a) (Ω[R]) :=
    tiltedLine_word_eq_entry hO (fun a b i hab z hz ↦
      hrow a b i hab ⟨mem_univ _, Metric.ball_subset_closedBall hz.2⟩) _ a
        fun j ↦ count_outwardFoliationIndexWord a j
  have hae (a : AcousticMultiIndex k) :
      D (outwardFoliationIndexWord a) (f a₀) =ᵐ[volume.restrict (Ω[R])] f a := by
    filter_upwards [ae_restrict_mem (hm R)] with z hz using hword a hz
  have hfm (a : AcousticMultiIndex k) : MemLp (f a) 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr ((hbound a).trans_lt ENNReal.ofReal_lt_top)
  refine ⟨ρ, f a₀, hρ, hcρ, hn, hm1, hsup, hf a₀, fun z hz ↦ ?_, fun a ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [show f a₀ z = ∫ y, F a₀ y * ρ (z - y) from rfl]
    have hd := outwardFoliation_dilation_ae hc0 ((ae_restrict_iff' (hm R)).mp h0)
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hd, hFe a₀] with y hy hFy
    rw [hFy, Pi.zero_apply]
    by_cases hyz : z - y ∈ tsupport ρ
    · have h₁ : ‖z - y‖ ≤ η := mem_closedBall_zero_iff.mp (hsup hyz)
      have h₂ : ‖y.2‖ ≤ ‖z.2‖ + ‖(z - y).2‖ := by
        have : y.2 = z.2 - (z - y).2 := by rw [Prod.snd_sub, sub_sub_cancel]
        calc ‖y.2‖ = ‖z.2 - (z - y).2‖ := by rw [← this]
          _ ≤ _ := norm_sub_le _ _
      have h₃ := norm_snd_le (z - y)
      have h₄ : ‖c • y.2‖ < t₀ := by
        rw [norm_smul, Real.norm_of_nonneg hc0.le, hcdef, inv_mul_lt_iff₀ (by positivity)]
        linarith
      by_cases hyR : ((y.1, c • y.2) : ST) ∈ Ω[R]
      · rw [indicator_of_mem hyR, hy hyR h₄, mul_zero, zero_mul]
      · rw [indicator_of_notMem hyR, mul_zero, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hyz, mul_zero]
  · exact ((hfm a).mono_measure Measure.restrict_le_self).ae_eq (hae a).symm
  · rw [eLpNorm_congr_ae (hae a)]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hbound a)
  · rw [← hfeq a]
    exact hword a

private theorem tiltedLine_eLpNorm_error {μ ν : Measure ST} (hμ : μ ≤ ν) {u T g : ST → ℝ} {l : ℝ}
    (hl₀ : 0 ≤ l) (hl₁ : l ≤ 1)
    (hu : u =ᵐ[μ] l • (T - g) + (l - 1) • g) :
    eLpNorm u 2 μ ≤ eLpNorm (T - g) 2 ν + ENNReal.ofReal |l - 1| * eLpNorm g 2 ν := by
  rw [eLpNorm_congr_ae hu]
  refine (eLpNorm_mono_measure _ hμ).trans ((eLpNorm_add_le one_le_two).trans
    (add_le_add ?_ ?_))
  · rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hl₀]
    exact (mul_le_mul_left (ENNReal.ofReal_le_one.mpr hl₁) _).trans_eq (one_mul _)
  · rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]

/-- Theorem 3(ii): a weak jet of order `k` on the cylinder over the ball of radius `R`, whose zeroth
entry vanishes for `‖y‖ < t₀`, is the strong limit through order `k` of smooth functions vanishing
for `‖y‖ ≤ t₀`, with square integrals of the derivatives bounded by `(8 ‖G‖)²`. -/
theorem exists_tiltedLine_strong_approximation {k : ℕ} {R t₀ : ℝ} (ht₀ : 0 < t₀) (htR : t₀ < R)
    (G : AcousticSegmentJet k univ (Metric.ball (0 : Space) R))
    (hG : ∀ (a b : AcousticMultiIndex k) (i : Fin 4), a.IsSuccessor b i →
      AcousticSegmentIBP (Ω[R]) i (G a) (G b))
    (h0 : ∀ᵐ z ∂volume.restrict (Ω[R]), ‖z.2‖ < t₀ → G (AcousticMultiIndex.zero k) z = 0) :
    ∃ g : ℕ → ST → ℝ, (∀ n, ContDiff ℝ ∞ (g n) ∧ (∀ z : ST, ‖z.2‖ ≤ t₀ → g n z = 0) ∧
        ∀ a : AcousticMultiIndex k,
          MemLp (D (outwardFoliationIndexWord a) (g n)) 2 (volume.restrict (Ω[R])) ∧
          eLpNorm (D (outwardFoliationIndexWord a) (g n)) 2 (volume.restrict (Ω[R])) ≤
            ENNReal.ofReal (8 * ‖G‖)) ∧
      ∀ a : AcousticMultiIndex k, Tendsto (fun n ↦ eLpNorm (fun z ↦
        D (outwardFoliationIndexWord a) (g n) z - G a z) 2 (volume.restrict (Ω[R])))
          atTop (𝓝 0) := by
  let s : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hs (n) : 0 < s n := by positivity
  have hs₁ (n) : s n ≤ 1 := (div_le_one (by positivity)).mpr (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith)
  have hs₀ : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose ρ g hρ hc hn hm hsup hf hv hw using fun n ↦
    exists_tiltedLine_source_single ht₀ htR (hs n) (hs₁ n) G hG h0
  refine ⟨g, fun n ↦ ⟨hf n, hv n, fun a ↦ ⟨(hw n a).1, (hw n a).2.1⟩⟩, fun a ↦ ?_⟩
  have hmin : 0 < min t₀ 1 := lt_min ht₀ one_pos
  have hΩ : MeasurableSet (Ω[R]) := MeasurableSet.univ.prod Metric.isOpen_ball.measurableSet
  have hη₁ (n) : s n * min t₀ 1 / 8 ≤ 1 := by
    have : s n * min t₀ 1 ≤ 1 := (mul_le_of_le_one_left hmin.le (hs₁ n)).trans (min_le_right _ _)
    linarith
  have hη₀ : Tendsto (fun n ↦ s n * min t₀ 1 / 8) atTop (𝓝 0) := by
    simpa using (hs₀.mul_const (min t₀ 1)).div_const 8
  let g₀ : ST → ℝ := (Ω[R]).indicator (G a)
  have hg₀ : MemLp g₀ 2 volume := (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr
    (Lp.memLp (G a))
  let T (n : ℕ) : ST → ℝ :=
    (fun z : ST ↦ g₀ (z.1, (1 + s n)⁻¹ • z.2)) ⋆[mulL, volume] ρ n
  have hlim : Tendsto (fun n ↦ eLpNorm (T n - g₀) 2 volume) atTop (𝓝 0) :=
    tendsto_eLpNorm_acoustic_dilation_convolution_sub hs hs₁ hs₀ hη₁ hη₀ hρ hc hn hm hsup hg₀
  let l (n : ℕ) : ℝ := (1 + s n)⁻¹ ^ a.spatialOrder
  have hl₀ (n) : 0 ≤ l n := pow_nonneg (inv_nonneg.mpr (by linarith [hs n])) _
  have hl₁ (n) : l n ≤ 1 := pow_le_one₀ (inv_nonneg.mpr (by linarith [hs n]))
    (inv_le_one_of_one_le₀ (by linarith [hs n]))
  have hl : Tendsto l atTop (𝓝 1) := by
    have h := ((hs₀.const_add 1).inv₀ (by norm_num)).pow a.spatialOrder
    simpa only [add_zero, inv_one, one_pow] using h
  have hbd : Tendsto (fun n ↦ eLpNorm (T n - g₀) 2 volume +
      ENNReal.ofReal |l n - 1| * eLpNorm g₀ 2 volume) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun n ↦ ENNReal.ofReal |l n - 1|) atTop (𝓝 0) := by
      have h := (hl.sub_const 1).abs
      rw [sub_self, abs_zero] at h
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h
    have h₂ := ENNReal.Tendsto.mul_const h₁ (Or.inr hg₀.eLpNorm_ne_top)
    rw [zero_mul] at h₂
    simpa only [add_zero] using hlim.add h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbd (fun _ ↦ zero_le)
    fun n ↦ ?_
  refine tiltedLine_eLpNorm_error Measure.restrict_le_self (hl₀ n) (hl₁ n) ?_
  filter_upwards [ae_restrict_mem hΩ] with z hz
  have h₁ : D (outwardFoliationIndexWord a) (g n) z = l n * T n z := (hw n a).2.2 hz
  have h₂ : g₀ z = G a z := indicator_of_mem hz _
  rw [h₁, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, smul_eq_mul, h₂]
  ring

end NLW
