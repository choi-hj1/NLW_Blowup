module

public import NLW.Acoustic.VanishCloseLowPreOrthogonal

import all NLW.Acoustic.VanishCloseLowPreOrthogonal
import all NLW.Scalar.HighSignedReconstruction
import all NLW.Scalar.WindowFourierDecay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Orthogonality of the low fields with a metric error that is not small

Step 1 of the proof of Lemma 8.11, orthogonality of the low fields. The frozen metric has finite
regularity, so the divided tests are formed with a smooth metric near it. The generators of the
actual rows then differ from the smooth model by a symbol which is small only when the smooth metric
is close to the frozen one, not along the sequence. This version of
`tendsto_lowPre_harmonic_midpoint` keeps the pairing with that symbol in the conclusion.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ContDiff FourierTransform InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "ν₀" => highSignedShiftMeasure

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Step 1 of the proof of Lemma 8.11, orthogonality of the low fields in midpoint form, with the
metric error kept. The fields escape bounded frequencies and satisfy signed rows whose forcing has
vanishing pairings with the divided test; the generators differ by `λ σ` up to a symbol `d` whose
product with the divided test only has a bounded amplitude; the symbols satisfy `n k γ = n g` and `n
γ + σ g = φ`. The conclusion is the decay of the pairing with `φ + λ⁻¹ g d`. The field `u` is in the
conjugated slot. -/
theorem tendsto_vanishCloseLowActual_midpoint {A : Set P} {A' : Set P} {K : Set Space}
    {B : P × Space → Space →L[ℝ] Space} {χ ρ : Space → ℂ} {c ε R₀ δ u₀ : ℝ}
    (hA : IsCompact A) (hA' : IsCompact A') (hK : IsCompact K) (hc : 0 < c)
    (hEll : ∀ p ∈ A, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K) (hρ : ContDiff ℝ ∞ ρ)
    (hε : 0 < ε) (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) (hhi : ∀ ξ, R₀ ≤ ‖ξ‖ → ρ ξ = 1) (hu₀ : u₀ < 1)
    {g γ φ : P × Space × Space × ℝ → ℂ} {σ : ℝ → ℂ} (n : ℤ) (hg : ContDiff ℝ ∞ g)
    (hγ : ContDiff ℝ ∞ γ) (hφ : ContDiff ℝ ∞ φ)
    (hg₀ : ∀ x : P × Space × Space × ℝ, u₀ ≤ x.2.2.2 → g x = 0)
    (hid₁ : ∀ x : P × Space × Space × ℝ, 0 ≤ x.2.2.2 → x.2.2.2 < 1 →
      (n : ℂ) * (((x.2.2.2 / (1 - x.2.2.2) : ℝ) : ℂ) * γ x) = n * g x)
    (hid₂ : ∀ x : P × Space × Space × ℝ, 0 ≤ x.2.2.2 → x.2.2.2 < 1 →
      (n : ℂ) * γ x + σ x.2.2.2 * g x = φ x)
    {p : ℕ → ℝ → P} (hp : ∀ k, ContDiff ℝ ∞ (p k)) (hpA : ∀ k t, p k t ∈ A)
    (hpA' : ∀ k t, deriv (p k) t ∈ A') {H N : ℕ → ℝ → ℝ} (hH : ∀ k, ContDiff ℝ ∞ (H k))
    (hH₀ : ∀ k t, 0 < H k t) (hHt : ∀ k t, HasDerivAt (H k) (-δ * H k t) t)
    {e : ℕ → ℝ → ℂ} (he : ∀ k, ContDiff ℝ ∞ (e k)) (he₁ : ∀ k t, ‖e k t‖ = 1)
    (het : ∀ k t, HasDerivAt (e k) (Complex.I * n * ((H k t)⁻¹ : ℝ) * e k t) t)
    {Gu Gv : ℕ → ℝ → Space → Space → ℂ} {E : ℝ} (hE : 0 ≤ E)
    (hGu : ∀ k t, WeylAmplitudeBounds (Gu k t) 1) (hGv : ∀ k t, WeylAmplitudeBounds (Gv k t) 1)
    (hGub : ∀ k t, (hGu k t).C₀ ≤ E ∧ (hGu k t).C₁ ≤ E ∧ (hGu k t).C₂ ≤ E)
    (hGvb : ∀ k t, (hGv k t).C₀ ≤ E ∧ (hGv k t).C₁ ≤ E ∧ (hGv k t).C₂ ≤ E)
    (hGur : ∀ k t z ξ, conj (Gu k t (-z) ξ) = Gu k t z ξ)
    (hGum : ∀ k, Measurable (fun x : ℝ × Space × Space ↦ Gu k x.1 x.2.1 x.2.2))
    (hGvm : ∀ k, Measurable (fun x : ℝ × Space × Space ↦ Gv k x.1 x.2.1 x.2.2))
    {d : ℕ → ℝ → Space → Space → ℂ} {C₁ : ℝ}
    (hdm : ∀ k, Measurable fun x : ℝ × Space × Space ↦ d k x.1 x.2.1 x.2.2)
    (hds : ∀ k t ξ, ContDiff ℝ ∞ (d k t ξ))
    (hdb : ∀ k t z ξ, ‖highSignedShiftAmplitude 0 (fun y ξ ↦
      vanishCloseLowOrderTest B χ ρ (lowPrePad g) (p k t) (H k t) ξ y * d k t ξ y) z ξ‖ ≤ C₁)
    (hrate : ∀ k t y ξ, χ y ≠ 0 → ρ ξ ≠ 0 →
      let r := vanishCloseLowRoot B (p k t) ξ y
      H k t * r / (1 + H k t * r) < u₀ →
      weylShiftSymbol ν₀ (fun z ξ ↦ Gu k t z ξ - Gv k t z ξ) y ξ =
        r * σ (H k t * r / (1 + H k t * r)) + d k t ξ y)
    {u v Lu Lv : ℕ → FT → ℂ} {R : ℕ → ℝ} (hR : ∀ k, 0 < R k)
    (hzero : ∀ k, ∀ t ∉ Ioo (-R k) (R k), ∀ x, u k (t, x) = 0 ∧ v k (t, x) = 0)
    (hu : free_of_bounded_frequencies MFT u) (hv : free_of_bounded_frequencies MFT v)
    (hum : ∀ k, Measurable (u k)) (hvm : ∀ k, Measurable (v k))
    (hLum : ∀ k, Measurable (Lu k)) (hLvm : ∀ k, Measurable (Lv k))
    (hLu : ∀ k, MemLp (fun x : FT ↦ (J x.2)⁻¹ • Lu k x) 2 MFT)
    (hLv : ∀ k, MemLp (fun x : FT ↦ (J x.2)⁻¹ • Lv k x) 2 MFT)
    (hLu₀ : Tendsto (fun k ↦ ∫ x, highPhysicalMidpointKernel id (fun t ↦ highSignedShiftAmplitude 0
      (fun y ξ ↦ e k t * vanishCloseLowOrderTest B χ ρ (lowPrePad g) (p k t) (H k t) ξ y))
        (v k) (Lu k) x ∂(Measure.prod ν₀ MFT)) atTop (𝓝 0))
    (hLv₀ : Tendsto (fun k ↦ ∫ x, highPhysicalMidpointKernel id (fun t ↦ highSignedShiftAmplitude 0
      (fun y ξ ↦ e k t * vanishCloseLowOrderTest B χ ρ (lowPrePad g) (p k t) (H k t) ξ y))
        (Lv k) (u k) x ∂(Measure.prod ν₀ MFT)) atTop (𝓝 0))
    (hdu : ∀ k x t, DifferentiableAt ℝ (fun s ↦ u k (s, x)) t)
    (hdv : ∀ k x t, DifferentiableAt ℝ (fun s ↦ v k (s, x)) t)
    (heu : ∀ k t, ∀ᵐ x ∂(volume : Measure Space), deriv (fun s ↦ u k (s, x)) t =
      -Complex.I * weylFourierOp ν₀ (Gu k t) (fun y ↦ u k (t, y)) x + Lu k (t, x))
    (hev : ∀ k t, ∀ᵐ x ∂(volume : Measure Space), deriv (fun s ↦ v k (s, x)) t =
      -Complex.I * weylFourierOp ν₀ (Gv k t) (fun y ↦ v k (t, y)) x + Lv k (t, x)) :
    Tendsto (fun k ↦ ∫ x, highPhysicalMidpointKernel id (fun t ↦ highSignedShiftAmplitude 0
      (fun y ξ ↦ e k t * (compactWeylTestWithDirection B χ ρ (lowPrePad φ) (p k t) (H k t) (N k t)
        ξ y + vanishCloseLowOrderTest B χ ρ (lowPrePad g) (p k t) (H k t) ξ y * d k t ξ y)))
          (v k) (u k) x ∂(Measure.prod ν₀ MFT)) atTop (𝓝 0) := by
  have hpad {ψ : P × Space × Space × ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (lowPrePad ψ) :=
    hψ.comp (by fun_prop)
  have hχs : HasCompactSupport χ := hK.of_isClosed_subset (isClosed_tsupport _) hχK
  let B₂ (w : (P × P) × Space) : Space →L[ℝ] Space := B (w.1.1, w.2)
  have hB₂ : ContDiff ℝ ∞ B₂ := hB.comp (contDiff_fst.fst.prodMk contDiff_snd)
  let G₂ := vanishCloseLowRate B c δ g
  have hG₂ : ContDiff ℝ ∞ G₂ := contDiff_vanishCloseLowRate hB hc δ hg
  -- the symbols at each time, with the covector first
  let a (k : ℕ) (t : ℝ) := vanishCloseLowOrderTest B χ ρ (lowPrePad g) (p k t) (H k t)
  let b (k : ℕ) (t : ℝ) := vanishCloseLowOrderTest B₂ χ ρ G₂ (p k t, deriv (p k) t) (H k t)
  let T (ψ : P × Space × Space × ℝ → ℂ) (k : ℕ) (t : ℝ) :=
    compactWeylTestWithDirection B χ ρ (lowPrePad ψ) (p k t) (H k t) 1
  let hs (S : Space → Space → ℂ) := highSignedShiftAmplitude 0 (fun y ξ ↦ S ξ y)
  obtain ⟨Ca, hCa, bda⟩ := exists_vanishCloseLowOrderTest_amplitude_bounds hA hK hc hEll hB hχ hχK
    (hpad hg) hρ hε hlo hhi
  obtain ⟨Cb, hCb, bdb⟩ := exists_vanishCloseLowOrderTest_amplitude_bounds (A := A ×ˢ A')
    (hA.prod hA') hK hc (fun w hw ↦ hEll w.1 hw.1) hB₂ hχ hχK hG₂ hρ hε hlo hhi
  obtain ⟨Cg, hCg, bdg⟩ := exists_lowPre_compact_amplitude_bounds hA hK hc hEll hB hχ hχK
    (hpad hγ) hρ hε hlo hhi
  obtain ⟨Cf, hCf, bdf⟩ := exists_lowPre_compact_amplitude_bounds hA hK hc hEll hB hχ hχK
    (hpad hφ) hρ hε hlo hhi
  obtain ⟨Z, hZ, hcut⟩ := exists_lowPre_time_cutoff
  choose ζ hζ hζs hζb hζ₁ using fun k ↦ hcut (R k) (hR k)
  choose ba hba using fun (k : ℕ) (t : ℝ) ↦ bda (p k t) (hpA k t) (H k t) (hH₀ k t)
  choose bb hbb using fun (k : ℕ) (t : ℝ) ↦
    bdb (p k t, deriv (p k) t) ⟨hpA k t, hpA' k t⟩ (H k t) (hH₀ k t)
  choose bg hbg using fun (k : ℕ) (t : ℝ) ↦ bdg (p k t) (hpA k t) (H k t) (hH₀ k t).le 1 one_pos
  choose bf hbf using fun (k : ℕ) (t : ℝ) ↦ bdf (p k t) (hpA k t) (H k t) (hH₀ k t).le 1 one_pos
  let E₀ (k : ℕ) (t : ℝ) : ℂ := (ζ k t : ℂ) * e k t
  let E₁ (k : ℕ) (t : ℝ) : ℂ := ((deriv (ζ k) t : ℝ) : ℂ) * e k t
  have hE₀ (k : ℕ) (t : ℝ) : ‖E₀ k t‖ ≤ 1 := by
    rw [norm_mul, he₁, mul_one, Complex.norm_real]
    exact (hζb k t).1
  have hE₁ (k : ℕ) (t : ℝ) : ‖E₁ k t‖ ≤ Z := by
    rw [norm_mul, he₁, mul_one, Complex.norm_real]
    exact (hζb k t).2
  have hE₁' (k : ℕ) (t : ℝ) (ht : t ∈ Ioo (-R k) (R k)) : E₀ k t = e k t := by
    dsimp only [E₀]
    rw [hζ₁ k _ ht, Complex.ofReal_one, one_mul]
  have hE₀s (k : ℕ) : ContDiff ℝ ∞ (E₀ k) := (Complex.ofRealCLM.contDiff.comp (hζ k)).mul (he k)
  have hE₀c (k : ℕ) : HasCompactSupport (E₀ k) :=
    ((hζs k).comp_left (g := fun r : ℝ ↦ (r : ℂ)) Complex.ofReal_zero).mul_right
  have hdE (k : ℕ) (t : ℝ) :
      deriv (E₀ k) t = E₁ k t + Complex.I * n * ((H k t)⁻¹ : ℝ) * E₀ k t := by
    have h := (((hζ k).differentiable (by simp)) t).hasDerivAt.ofReal_comp.mul (het k t)
    refine h.deriv.trans ?_
    dsimp only [E₀, E₁]
    ring
  have hE₁m (k : ℕ) : Measurable (E₁ k) :=
    (Complex.measurable_ofReal.comp ((hζ k).continuous_deriv (by simp)).measurable).mul
      (he k).continuous.measurable
  -- spatial regularity of the symbols
  have ha₀ (k : ℕ) (t : ℝ) : ContDiff ℝ ∞ (uncurry (a k t)) :=
    contDiff_uncurry_vanishCloseLowOrderTest hc hB hχ (hpad hg) hρ hε hlo hhi
      (hEll _ (hpA k t)) (hH₀ k t)
  have hb₀ (k : ℕ) (t : ℝ) : ContDiff ℝ ∞ (uncurry (b k t)) :=
    contDiff_uncurry_vanishCloseLowOrderTest (B := B₂) hc hB₂ hχ hG₂ hρ hε hlo hhi
      (hEll _ (hpA k t)) (hH₀ k t)
  have hT₀ {ψ : P × Space × Space × ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (k : ℕ) (t : ℝ) :
      ContDiff ℝ ∞ (uncurry (T ψ k t)) :=
    contDiff_uncurry_slotCov_test hB hχ (hpad hψ) hρ hε hlo hhi (hH₀ k t).le one_pos
      fun y v ↦ (mul_nonneg hc.le (sq_nonneg _)).trans (hEll _ (hpA k t) y v)
  have hslice {S : Space → Space → ℂ} (hS : ContDiff ℝ ∞ (uncurry S)) (ξ : Space) :
      ContDiff ℝ ∞ (S ξ) := hS.comp (contDiff_const.prodMk contDiff_id)
  have hKs {f : Space → ℂ} (hf : tsupport f ⊆ K) : HasCompactSupport f :=
    hK.of_isClosed_subset (isClosed_tsupport _) hf
  have has (k : ℕ) (t : ℝ) (ξ : Space) : HasCompactSupport (a k t ξ) :=
    hKs (tsupport_vanishCloseLowOrderTest_subset hχK _ _ _)
  have hbs (k : ℕ) (t : ℝ) (ξ : Space) : HasCompactSupport (b k t ξ) :=
    hKs (tsupport_vanishCloseLowOrderTest_subset hχK _ _ _)
  have hTs (ψ : P × Space × Space × ℝ → ℂ) (k : ℕ) (t : ℝ) (ξ : Space) :
      HasCompactSupport (T ψ k t ξ) :=
    hKs (tsupport_mul_subset_right.trans (tsupport_mul_subset_left.trans hχK))
  have hint {S : Space → Space → ℂ} (hS : ContDiff ℝ ∞ (uncurry S)) {ξ : Space}
      (h : HasCompactSupport (S ξ)) : Integrable (S ξ) :=
    (hslice hS ξ).continuous.integrable_of_hasCompactSupport h
  -- joint measurability
  have hEllk (k : ℕ) (t : ℝ) := hEll (p k t) (hpA k t)
  have ham (k : ℕ) : Measurable fun x : ℝ × Space × Space ↦ a k x.1 x.2.1 x.2.2 :=
    (contDiff_lowPre_orderTest_time hc hB hχ (hpad hg) hρ hε hlo (hp k) (hH k) (hH₀ k)
      (hEllk k)).continuous.measurable.comp
        (measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst))
  have hbm (k : ℕ) : Measurable fun x : ℝ × Space × Space ↦ b k x.1 x.2.1 x.2.2 :=
    (contDiff_lowPre_orderTest_time (B := B₂) (p := fun t ↦ (p k t, deriv (p k) t)) hc hB₂ hχ hG₂
      hρ hε hlo ((hp k).prodMk ((contDiff_infty_iff_deriv.mp (hp k)).2)) (hH k) (hH₀ k)
      (hEllk k)).continuous.measurable.comp
        (measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst))
  have hTm {ψ : P × Space × Space × ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (k : ℕ) :
      Measurable fun x : ℝ × Space × Space ↦ T ψ k x.1 x.2.1 x.2.2 := by
    -- the test is `λ` times a divided test
    have h := (contDiff_lowPre_orderTest_time hc hB hχ (hpad hψ) hρ hε hlo (hp k) (hH k) (hH₀ k)
      (hEllk k)).continuous.measurable.comp
        ((measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst)) :
          Measurable fun x : ℝ × Space × Space ↦ (x.1, x.2.2, x.2.1))
    have hr : Continuous fun x : ℝ × Space × Space ↦ vanishCloseLowRoot B (p k x.1) x.2.1 x.2.2 :=
      Real.continuous_sqrt.comp (continuous_const.add (continuous_snd.fst.inner
        ((hB.continuous.comp (((hp k).continuous.comp continuous_fst).prodMk
          continuous_snd.snd)).clm_apply continuous_snd.fst)))
    refine (congrArg Measurable (funext fun x ↦ ?_)).mp
      ((Complex.measurable_ofReal.comp hr.measurable).mul h)
    have hr₀ : vanishCloseLowRoot B (p k x.1) x.2.1 x.2.2 ≠ 0 :=
      (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg one_pos
        ((mul_nonneg hc.le (sq_nonneg _)).trans (hEllk k x.1 x.2.2 x.2.1)))).ne'
    have hr₁ := Complex.ofReal_ne_zero.mpr hr₀
    change (vanishCloseLowRoot B (p k x.1) x.2.1 x.2.2 : ℂ) * (ρ x.2.1 * (χ x.2.2 *
      (((vanishCloseLowRoot B (p k x.1) x.2.1 x.2.2)⁻¹ : ℝ) * ψ _))) = ρ x.2.1 * (χ x.2.2 * ψ _)
    rw [Complex.ofReal_inv]
    field_simp
    rfl
  -- the algebra of the symbols
  have hroot (k : ℕ) (t : ℝ) (ξ y : Space) : 0 < vanishCloseLowRoot B (p k t) ξ y :=
    Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg one_pos
      ((mul_nonneg hc.le (sq_nonneg _)).trans (hEllk k t y ξ)))
  have hunit (k : ℕ) (t : ℝ) (ξ y : Space) :
      let κ := H k t * vanishCloseLowRoot B (p k t) ξ y
      0 ≤ κ / (1 + κ) ∧ κ / (1 + κ) < 1 ∧ κ / (1 + κ) / (1 - κ / (1 + κ)) = κ := by
    intro κ
    have hκ : 0 < κ := mul_pos (hH₀ k t) (hroot k t ξ y)
    have h1 : 0 < 1 + κ := by linarith
    refine ⟨by positivity, (div_lt_one h1).mpr (by linarith), ?_⟩
    field_simp
    ring
  have hfast (k : ℕ) (t : ℝ) (ξ y : Space) :
      (n : ℂ) * ((H k t)⁻¹ : ℝ) * a k t ξ y = n * T γ k t ξ y := by
    let r := vanishCloseLowRoot B (p k t) ξ y
    obtain ⟨h₀, h₁, h₂⟩ := hunit k t ξ y
    have h := hid₁ (p k t, y, ‖ξ‖⁻¹ • ξ, H k t * r / (1 + H k t * r)) h₀ h₁
    have h₂' : H k t * r / (1 + H k t * r) / (1 - H k t * r / (1 + H k t * r)) = H k t * r := h₂
    dsimp only at h
    rw [h₂'] at h
    change (n : ℂ) * ((H k t)⁻¹ : ℝ) * (ρ ξ * (χ y * (((r⁻¹ : ℝ) : ℂ) * g _))) =
      n * (ρ ξ * (χ y * γ _))
    have hH' : (H k t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hH₀ k t).ne'
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hroot k t ξ y).ne'
    calc
      _ = ((H k t)⁻¹ : ℝ) * ((r⁻¹ : ℝ) : ℂ) * (ρ ξ * χ y) * (n * g (p k t, y, ‖ξ‖⁻¹ • ξ,
          H k t * r / (1 + H k t * r))) := by ring
      _ = _ := by
        rw [← h]
        push_cast
        field_simp
        rfl
  let D := max (max Ca (Z * Ca + Cb)) (max (‖(n : ℂ)‖ * Cg) (Cf + C₁))
  have hD₁ : Ca ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have hD₂ : Z * Ca + Cb ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  have hD₃ : ‖(n : ℂ)‖ * Cg ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hD₄ : Cf + C₁ ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hD : 0 ≤ D := hCa.le.trans hD₁
  let q (k : ℕ) (t : ℝ) (z ξ : Space) : ℂ := E₀ k t * hs (a k t) z ξ
  let qs (k : ℕ) (t : ℝ) (z ξ : Space) : ℂ := E₁ k t * hs (a k t) z ξ + E₀ k t * hs (b k t) z ξ
  let cc (k : ℕ) (t : ℝ) (z ξ : Space) : ℂ := (n * E₀ k t) * hs (T γ k t) z ξ
  let W (k : ℕ) (t : ℝ) (ξ y : Space) : ℂ := a k t ξ y * d k t ξ y
  let Q (k : ℕ) (t : ℝ) (z ξ : Space) : ℂ :=
    E₀ k t * hs (T φ k t) z ξ + E₀ k t * hs (W k t) z ξ
  have hWs (k : ℕ) (t : ℝ) (ξ : Space) : HasCompactSupport (W k t ξ) := (has k t ξ).mul_right
  have hWc (k : ℕ) (t : ℝ) (ξ : Space) : ContDiff ℝ ∞ (W k t ξ) :=
    (hslice (ha₀ k t) ξ).mul (hds k t ξ)
  have hmul {S : ℕ → ℝ → Space → Space → ℂ} {w : ℕ → ℝ → ℂ} (k : ℕ) (hw : Measurable (w k))
      (hS : Measurable fun x : ℝ × Space × Space ↦ S k x.1 x.2.1 x.2.2) :
      Measurable fun x : ℝ × Space × Space ↦ w k x.1 * hs (S k x.1) x.2.1 x.2.2 :=
    (hw.comp measurable_fst).mul (measurable_lowPre_amplitude hS)
  have hE₀m (k : ℕ) := (hE₀s k).continuous.measurable
  have hca (k : ℕ) (t : ℝ) (z ξ : Space) : ‖hs (a k t) z ξ‖ ≤ Ca * J ξ ^ (-1 : ℝ) :=
    ((ba k t).norm_le z ξ).trans_eq (by rw [(hba k t).1])
  have hcb' (k : ℕ) (t : ℝ) (z ξ : Space) : ‖hs (b k t) z ξ‖ ≤ Cb * J ξ ^ (-1 : ℝ) :=
    ((bb k t).norm_le z ξ).trans_eq (by rw [(hbb k t).1])
  have hcg (k : ℕ) (t : ℝ) (z ξ : Space) : ‖hs (T γ k t) z ξ‖ ≤ Cg :=
    ((bg k t).norm_le z ξ).trans_eq (by rw [(hbg k t).1, Real.rpow_zero, mul_one])
  have hcf (k : ℕ) (t : ℝ) (z ξ : Space) : ‖hs (T φ k t) z ξ‖ ≤ Cf :=
    ((bf k t).norm_le z ξ).trans_eq (by rw [(hbf k t).1, Real.rpow_zero, mul_one])
  choose Op hOp hOpq hOpt using fun k ↦ exists_vanishCloseLowOrderTest_family hc hu₀ hB hχ hχs hg
    hg₀ hρ hε hlo (hp k) (hH k) (hH₀ k) (hHt k) (hEllk k) (hE₀s k) (hE₀c k)
  have hlim := tendsto_lowPre_pairing_of_rows (q := q)
    (qt := fun k t z ξ ↦ qs k t z ξ + Complex.I * cc k t z ξ) (qs := qs) (c := cc) (Q := Q)
    (Gu := Gu) (Gv := Gv) hD hE (fun k t ↦ lowPreScaleBounds (ba k t) (hE₀ k t))
    (fun k t ↦ ⟨(hba k t).1.trans_le hD₁, (hba k t).2.1.trans_le hD₁, (hba k t).2.2.trans_le hD₁⟩)
    hGu hGv hGub hGvb hGur (fun k ↦ hmul k (hE₀m k) (ham k))
    (fun k ↦ (hmul k (hE₁m k) (ham k)).add (hmul k (hE₀m k) (hbm k)))
    (fun k ↦ hmul (w := fun k t ↦ n * E₀ k t) k ((hE₀m k).const_mul _) (hTm hγ k))
    (fun k ↦ (hmul k (hE₀m k) (hTm hφ k)).add (hmul k (hE₀m k) ((ham k).mul (hdm k)))) hGum hGvm
    (fun _ _ _ _ ↦ rfl)
    (fun k t z ξ ↦ by
      have hJ : 0 ≤ J ξ ^ (-1 : ℝ) := Real.rpow_nonneg (japaneseBracket_pos ξ).le _
      have h₁ : ‖E₁ k t * hs (a k t) z ξ‖ ≤ Z * (Ca * J ξ ^ (-1 : ℝ)) :=
        (norm_mul_le _ _).trans (mul_le_mul (hE₁ k t) (hca k t z ξ) (norm_nonneg _) hZ)
      have h₂ : ‖E₀ k t * hs (b k t) z ξ‖ ≤ Cb * J ξ ^ (-1 : ℝ) :=
        (norm_mul_le _ _).trans
          ((mul_le_of_le_one_left (norm_nonneg _) (hE₀ k t)).trans (hcb' k t z ξ))
      refine (norm_add_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hD₂ hJ))
      exact (add_le_add h₁ h₂).trans_eq (by ring))
    (fun k t z ξ ↦ by
      refine le_trans ?_ hD₃
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (hE₀ k t)) (hcg k t z ξ)
        (norm_nonneg _) (norm_nonneg _))
    (fun k t z ξ ↦ by
      refine (norm_add_le _ _).trans ((add_le_add ?_ ?_).trans hD₄)
      · exact (norm_mul_le _ _).trans
          ((mul_le_of_le_one_left (norm_nonneg _) (hE₀ k t)).trans (hcf k t z ξ))
      · exact (norm_mul_le _ _).trans
          ((mul_le_of_le_one_left (norm_nonneg _) (hE₀ k t)).trans (hdb k t z ξ)))
    (er := fun _ _ _ _ ↦ 0) (η := fun _ ↦ 0) tendsto_const_nhds (fun _ ↦ measurable_const)
    (fun _ _ _ _ ↦ norm_zero.le)
    (fun k t y ξ ↦ by
      have hSa : weylShiftSymbol ν₀ (q k t) y ξ = E₀ k t * a k t ξ y := by
        have h := (weylShiftSymbol_highSignedShiftAmplitude (a := fun y ξ ↦ E₀ k t * a k t ξ y) 0
          y ξ ((contDiff_const.mul (hslice (ha₀ k t) ξ)).of_le (by simp)) ((has k t ξ).mul_left)).2
        rw [Pi.zero_apply, zero_add] at h
        rw [← h]
        congr 1
        funext z ξ
        exact (lowPre_amplitude_mul _ _ z ξ).symm
      have hSQ : weylShiftSymbol ν₀ (fun z x ↦ Q k t z x - cc k t z x + 0) y ξ =
          E₀ k t * T φ k t ξ y + (-(n * E₀ k t)) * T γ k t ξ y + E₀ k t * W k t ξ y := by
        have h := (weylShiftSymbol_highSignedShiftAmplitude
          (a := fun y ξ ↦ E₀ k t * T φ k t ξ y + (-(n * E₀ k t)) * T γ k t ξ y +
            E₀ k t * W k t ξ y) 0 y ξ
          ((((contDiff_const.mul (hslice (hT₀ hφ k t) ξ)).add
            (contDiff_const.mul (hslice (hT₀ hγ k t) ξ))).add
              (contDiff_const.mul (hWc k t ξ))).of_le (by simp))
          (((hTs φ k t ξ).mul_left.add (hTs γ k t ξ).mul_left).add (hWs k t ξ).mul_left)).2
        rw [Pi.zero_apply, zero_add] at h
        rw [← h]
        congr 1
        funext z ξ
        have hiφ := (hint (hT₀ hφ k t) (hTs φ k t ξ)).const_mul (E₀ k t)
        have hiγ := hint (hT₀ hγ k t) (hTs γ k t ξ)
        rw [lowPre_amplitude_add_mul
          (a := fun y ξ ↦ E₀ k t * T φ k t ξ y + (-(n * E₀ k t)) * T γ k t ξ y)
          (b := fun y ξ ↦ W k t ξ y) _ z ξ (hiφ.add (hiγ.const_mul _))
          ((hWc k t ξ).continuous.integrable_of_hasCompactSupport (hWs k t ξ)),
          lowPre_amplitude_add_mul (a := fun y ξ ↦ E₀ k t * T φ k t ξ y)
          (b := fun y ξ ↦ T γ k t ξ y) _ z ξ hiφ hiγ, lowPre_amplitude_mul]
        dsimp only [Q, cc, hs]
        ring
      rw [lowPre_pairSymbol_mul (q k t) (fun z ξ ↦ Gu k t z ξ - Gv k t z ξ), hSa, hSQ]
      let r := vanishCloseLowRoot B (p k t) ξ y
      obtain ⟨h₀, h₁, _⟩ := hunit k t ξ y
      let X : P × Space × Space × ℝ := (p k t, y, ‖ξ‖⁻¹ • ξ, H k t * r / (1 + H k t * r))
      have hX : (n : ℂ) * γ X + σ (H k t * r / (1 + H k t * r)) * g X = φ X := hid₂ X h₀ h₁
      have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hroot k t ξ y).ne'
      change E₀ k t * (ρ ξ * (χ y * (((r⁻¹ : ℝ) : ℂ) * g X))) * _ =
        E₀ k t * (ρ ξ * (χ y * φ X)) + (-(n * E₀ k t)) * (ρ ξ * (χ y * γ X)) +
          E₀ k t * (ρ ξ * (χ y * (((r⁻¹ : ℝ) : ℂ) * g X)) * d k t ξ y)
      have hR' : E₀ k t * (ρ ξ * (χ y * φ X)) + (-(n * E₀ k t)) * (ρ ξ * (χ y * γ X)) =
          E₀ k t * (ρ ξ * (χ y * (σ (H k t * r / (1 + H k t * r)) * g X))) := by
        rw [← hX]
        ring
      rw [hR']
      by_cases hy : χ y = 0
      · simp only [hy, zero_mul, mul_zero, add_zero]
      by_cases hx : ρ ξ = 0
      · simp only [hx, zero_mul, mul_zero, add_zero]
      rcases lt_or_ge (H k t * r / (1 + H k t * r)) u₀ with hlt | hge
      · rw [hrate k t y ξ hy hx hlt, Complex.ofReal_inv]
        change _ * ((r : ℂ) * σ (H k t * r / (1 + H k t * r)) + _) = _
        have hinv : (r : ℂ)⁻¹ * r = 1 := inv_mul_cancel₀ hr'
        linear_combination (E₀ k t * ρ ξ * χ y * g X * σ (H k t * r / (1 + H k t * r))) * hinv
      · have hgX : g X = 0 := hg₀ X hge
        simp only [hgX, zero_mul, mul_zero, add_zero])
    hOp
    (fun k t w ↦ by
      refine (hOpq k t w).trans (.of_eq ?_)
      congr 1
      funext z ξ
      exact lowPre_amplitude_mul _ _ z ξ)
    (fun k t w ↦ by
      refine (hOpt k t w).trans (.of_eq ?_)
      congr 1
      funext z ξ
      have hsym : (fun y ξ ↦ deriv (E₀ k) t * a k t ξ y + E₀ k t * b k t ξ y) =
          fun y ξ ↦ (E₁ k t * a k t ξ y + E₀ k t * b k t ξ y) +
            Complex.I * ((n * E₀ k t) * T γ k t ξ y) := by
        funext y ξ
        rw [hdE]
        linear_combination (Complex.I * E₀ k t) * hfast k t ξ y
      change highSignedShiftAmplitude 0
        (fun y ξ ↦ deriv (E₀ k) t * a k t ξ y + E₀ k t * b k t ξ y) z ξ = _
      have hia := hint (ha₀ k t) (has k t ξ)
      have hib := hint (hb₀ k t) (hbs k t ξ)
      rw [hsym, lowPre_amplitude_add_mul (a := fun y ξ ↦ E₁ k t * a k t ξ y + E₀ k t * b k t ξ y)
        (b := fun y ξ ↦ (n * E₀ k t) * T γ k t ξ y) _ z ξ
        ((hia.const_mul _).add (hib.const_mul _))
        ((hint (hT₀ hγ k t) (hTs γ k t ξ)).const_mul _),
        lowPre_amplitude_add_mul (a := fun y ξ ↦ E₁ k t * a k t ξ y) (b := fun y ξ ↦ b k t ξ y) _
          z ξ (hia.const_mul _) hib, lowPre_amplitude_mul, lowPre_amplitude_mul])
    hR hzero hu hv hum hvm hLum hLvm hLu hLv
    (hLu₀.congr fun k ↦ integral_congr_ae (.of_forall fun x ↦ by
      by_cases ht : x.2.1 ∈ Ioo (-R k) (R k)
      · simp only [highPhysicalMidpointKernel, q, hE₁' k _ ht]
        congr 2
        exact lowPre_amplitude_mul (fun y ξ ↦ a k x.2.1 ξ y) _ _ _
      · simp only [highPhysicalMidpointKernel, (hzero k _ ht _).2, zero_mul, mul_zero]))
    (hLv₀.congr fun k ↦ integral_congr_ae (.of_forall fun x ↦ by
      by_cases ht : x.2.1 ∈ Ioo (-R k) (R k)
      · simp only [highPhysicalMidpointKernel, q, hE₁' k _ ht]
        congr 2
        exact lowPre_amplitude_mul (fun y ξ ↦ a k x.2.1 ξ y) _ _ _
      · simp only [highPhysicalMidpointKernel, (hzero k _ ht _).1, map_zero, mul_zero]))
    hdu hdv heu hev
  refine hlim.congr fun k ↦ integral_congr_ae (.of_forall fun x ↦ ?_)
  -- on the support of the fields the time cutoff is one
  by_cases ht : x.2.1 ∈ Ioo (-R k) (R k)
  · simp only [highPhysicalMidpointKernel, Q, hE₁' k _ ht]
    congr 2
    have hadd := lowPre_amplitude_add_mul (a := fun y ξ ↦ e k x.2.1 * T φ k x.2.1 ξ y)
      (b := fun y ξ ↦ W k x.2.1 ξ y) (e k x.2.1) x.1 (x.2.2 - (1 / 2 : ℝ) • id x.1)
      ((hint (hT₀ hφ k x.2.1) (hTs φ k x.2.1 _)).const_mul _)
      ((hWc k x.2.1 _).continuous.integrable_of_hasCompactSupport (hWs k x.2.1 _))
    rw [lowPre_amplitude_mul] at hadd
    refine hadd.symm.trans ?_
    congr 1
    funext y ξ
    exact (mul_add _ _ _).symm
  · simp only [highPhysicalMidpointKernel, (hzero k _ ht _).1, map_zero, mul_zero]

end NLW
