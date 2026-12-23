module

public import NLW.Radial.WavePacketActualGain
public import NLW.Radial.WavePacketActualShellLip

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The commutator of the test of the sphere with a coefficient

Lemma 5.5, the bound of `[S₀, e] ∂ₓ` (`S₀` is `𝒬` in the lemma). Let `E` be a bounded function on
the sphere times the line which in each chart has an extension with derivatives of order one to ten
bounded by `δ`. For a translate `M u` of a real field `u` along the line by `t`, the commutator of
the test of the sphere with `E`, applied to `M u - u`, is at most a constant times `δ |t|` times the
norm of `u`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace SchwartzMap Topology

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "μ[" J "]" => Measure.prod (physicalSphereArea J) (volume : Measure ℝ)
local notation "Shell[" J "]" => Lp ℂ 2 μ[J]
local notation "complexify" => wavePacketComplexify

variable {ι : Type*} [Fintype ι] {N : ℕ} {Λ σ D cW G η d R CA κ δ B₀ : ℝ} {O : Set ℝ}
  {A D' : ι → C(OuterTorus, Op)} {E : UnitSphere × ℝ → ℝ}

/-- The translation of the line on real shell fields. -/
private noncomputable def lineAct (R t : ℝ) : Lp ℝ 2 μ[R] →ₗᵢ[ℝ] Lp ℝ 2 μ[R] :=
  (wavePacketShellFlow R 1 0).lpFlow.act t

/-- The form of the commutator of the test with the multiplication by `E`. -/
private noncomputable def gainForm (hR : 0 < R) (d : ℝ) (y : ι → UnitSphere)
    (A : ι → C(OuterTorus, Op)) (hE : SmallBounded E B₀) (θ : OuterTorus) (w u : Lp ℝ 2 μ[R]) : ℂ :=
  ⟪complexify R w, wavePacketShellTest hR d y A θ (complexify R (smallMul μ[R] hE u))⟫_ℂ -
    ⟪complexify R (smallMul μ[R] hE w), wavePacketShellTest hR d y A θ (complexify R u)⟫_ℂ

private theorem continuous_gainForm (hR : 0 < R) (y : ι → UnitSphere) (hE : SmallBounded E B₀)
    (θ : OuterTorus) : Continuous fun q : Lp ℝ 2 μ[R] × Lp ℝ 2 μ[R] =>
      gainForm hR d y A hE θ q.1 q.2 := by
  have hC := (complexify R).continuous
  have hm := (smallMul μ[R] hE).continuous
  have hT := (wavePacketShellTest hR d y A θ).continuous
  exact ((hC.comp continuous_fst).inner (hT.comp (hC.comp (hm.comp continuous_snd)))).sub
    ((hC.comp (hm.comp continuous_fst)).inner (hT.comp (hC.comp continuous_snd)))

private theorem gainForm_sub (hR : 0 < R) (y : ι → UnitSphere) (hE : SmallBounded E B₀)
    (θ : OuterTorus) (w u u' : Lp ℝ 2 μ[R]) : gainForm hR d y A hE θ w (u - u') =
      gainForm hR d y A hE θ w u - gainForm hR d y A hE θ w u' := by
  simp only [gainForm, map_sub, inner_sub_right]
  ring

private theorem complexify_rep {u : Lp ℝ 2 μ[R]} {Φ : ℝ × Space → ℝ}
    (hu : u =ᵐ[μ[R]] fun z => Φ (z.2, z.1)) :
    complexify R u =ᵐ[μ[R]] fun z => (Φ (z.2, z.1) : ℂ) := by
  filter_upwards [wavePacketComplexify_ae u, hu] with z h₁ h₂
  rw [h₁, h₂]

private theorem complexify_mul_rep (hE : SmallBounded E B₀) {u : Lp ℝ 2 μ[R]} {Φ : ℝ × Space → ℝ}
    (hu : u =ᵐ[μ[R]] fun z => Φ (z.2, z.1)) :
    complexify R (smallMul μ[R] hE u) =ᵐ[μ[R]] fun z => ((E z * Φ (z.2, z.1) : ℝ) : ℂ) := by
  filter_upwards [wavePacketComplexify_ae (smallMul μ[R] hE u), smallMul_ae hE u, hu]
    with z h₁ h₂ h₃
  rw [h₁, h₂, h₃]

namespace WavePacketAtlas

variable (X : WavePacketAtlas ι N Λ D cW G η d R O)

/-- The form of the commutator has a bounded derivative along the translations. -/
private theorem exists_hasDerivAt_gain
    (hA : ∀ i, IsWavePacketTest N Λ σ (X.amplitude i) R d (X.cutoff i) CA κ (A i) (D' i))
    (hr : ∀ i, IsWavePacketRegular CA (A i)) (hCA : 0 ≤ CA) (hd : 1 ≤ d) (hdR : 12 * d ≤ R)
    (hR : 0 < R) (hδ : 0 ≤ δ) (hE : SmallBounded E B₀)
    (hg : ∀ i, ∃ g, IsWavePacketExtension (X.center i) R δ (tsupport (X.cutoff i)) E g)
    (θ : OuterTorus) {Φ Ψ : ℝ × Space → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)
    {w u : Lp ℝ 2 μ[R]} (hu : u =ᵐ[μ[R]] fun z => Φ (z.2, z.1))
    (hw : w =ᵐ[μ[R]] fun z => Ψ (z.2, z.1)) (t : ℝ) :
    ∃ L : ℂ, HasDerivAt (fun s => gainForm hR d X.center A hE θ w (lineAct R s u)) L t ∧
      ‖L‖ ≤ CA * δ * (‖w‖ * ‖u‖) := by
  let Φ' : ℝ × Space → ℝ := fun z => Φ (wavePacketMove R 1 0 t z)
  have hact (s : ℝ) : lineAct R (t + s) u =ᵐ[μ[R]] fun z =>
      (fun z => Φ' (wavePacketMove R 1 0 s z)) (z.2, z.1) := by
    filter_upwards [(wavePacketShellFlow R 1 0).lpFlow_ae (t + s) u,
      ((wavePacketShellFlow R 1 0).measurePreserving (t + s)).quasiMeasurePreserving.ae_eq_comp hu]
      with z h₁ h₂
    refine h₁.trans (h₂.trans ?_)
    change Φ (wavePacketMove R 1 0 (t + s) (z.2, z.1)) = _
    rw [add_comm, wavePacketMove_add]
  have hrep (s : ℝ) : complexify R (lineAct R (t + s) u) =ᵐ[μ[R]] fun z =>
      (Φ' (wavePacketMove R 1 0 s (z.2, z.1)) : ℂ) :=
    complexify_rep (Φ := fun z => Φ' (wavePacketMove R 1 0 s z)) (hact s)
  have hrepE (s : ℝ) : complexify R (smallMul μ[R] hE (lineAct R (t + s) u)) =ᵐ[μ[R]] fun z =>
      ((E z * Φ' (wavePacketMove R 1 0 s (z.2, z.1)) : ℝ) : ℂ) :=
    complexify_mul_rep (Φ := fun z => Φ' (wavePacketMove R 1 0 s z)) hE (hact s)
  have hΦ' : ContDiff ℝ ∞ Φ' := hΦ.comp (contDiff_wavePacketMove R 1 0 t)
  choose g hg using hg
  choose L hL hLb using fun i => (hA i).exists_gain (hr i) (X.isCutoff i) hd hdR hR hδ (hg i) θ
    hΦ' hΨ hrep hrepE (complexify_rep hw) (complexify_mul_rep hE hw)
  refine ⟨∑ i, L i, ?_, ?_⟩
  · have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hL i
    have h₁ := HasDerivAt.comp_sub_const (f := fun s => ∑ i,
      (⟪wavePacketChart hR (X.center i) (6 * d) (complexify R w), A i θ
          (wavePacketChart hR (X.center i) (6 * d)
            (complexify R (smallMul μ[R] hE (lineAct R (t + s) u))))⟫_ℂ -
        ⟪wavePacketChart hR (X.center i) (6 * d) (complexify R (smallMul μ[R] hE w)), A i θ
          (wavePacketChart hR (X.center i) (6 * d) (complexify R (lineAct R (t + s) u)))⟫_ℂ))
      t t (by rwa [sub_self])
    refine h₁.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    dsimp only
    rw [gainForm, X.inner_shellTest hR, X.inner_shellTest hR, ← Finset.sum_sub_distrib,
      add_sub_cancel]
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hLb i).trans ?_)
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (X.sum_norm_mul_le hR _ _) (by positivity)).trans_eq ?_
    rw [norm_wavePacketComplexify, norm_wavePacketComplexify, LinearIsometry.norm_map]

private theorem lineAct_zero (u : Lp ℝ 2 μ[R]) : lineAct R 0 u = u :=
  (wavePacketShellFlow R 1 0).lpFlow.act_zero u

private theorem continuous_gain_sub (hR : 0 < R) (y : ι → UnitSphere) (hE : SmallBounded E B₀)
    (θ : OuterTorus) (t : ℝ) : Continuous fun q : Lp ℝ 2 μ[R] × Lp ℝ 2 μ[R] =>
      gainForm hR d y A hE θ q.1 (lineAct R t q.2 - q.2) := by
  have h : Continuous fun q : Lp ℝ 2 μ[R] × Lp ℝ 2 μ[R] => (q.1, lineAct R t q.2 - q.2) :=
    continuous_fst.prodMk (((lineAct R t).continuous.comp continuous_snd).sub continuous_snd)
  have h' := (continuous_gainForm (d := d) (A := A) hR y hE θ).comp h
  simpa only [Function.comp_def] using h'

/-- The bound of the commutator on real fields. -/
private theorem norm_gainForm_le
    (hA : ∀ i, IsWavePacketTest N Λ σ (X.amplitude i) R d (X.cutoff i) CA κ (A i) (D' i))
    (hr : ∀ i, IsWavePacketRegular CA (A i)) (hCA : 0 ≤ CA) (hd : 1 ≤ d) (hdR : 12 * d ≤ R)
    (hR : 0 < R) (hδ : 0 ≤ δ) (hE : SmallBounded E B₀)
    (hg : ∀ i, ∃ g, IsWavePacketExtension (X.center i) R δ (tsupport (X.cutoff i)) E g)
    (θ : OuterTorus) (t : ℝ) (q : Lp ℝ 2 μ[R] × Lp ℝ 2 μ[R]) :
    ‖gainForm hR d X.center A hE θ q.1 (lineAct R t q.2 - q.2)‖ ≤
      CA * δ * |t| * (‖q.1‖ * ‖q.2‖) := by
  have hn : Continuous fun q : Lp ℝ 2 μ[R] × Lp ℝ 2 μ[R] => CA * δ * |t| * (‖q.1‖ * ‖q.2‖) :=
    continuous_const.mul (continuous_fst.norm.mul continuous_snd.norm)
  have hclosed := isClosed_le (continuous_gain_sub (d := d) (A := A) hR X.center hE θ t).norm hn
  refine hclosed.closure_subset_iff.2 ?_
    ((dense_wavePacket_smooth R).prod (dense_wavePacket_smooth R) q)
  rintro ⟨w, u⟩ ⟨⟨Ψ, hΨ, _, hΨs⟩, ⟨Φ, hΦ, _, hΦs⟩⟩
  choose L hL hLb using X.exists_hasDerivAt_gain hA hr hCA hd hdR hR hδ hE hg θ hΦs hΨs hΦ hΨ
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun s => gainForm hR d X.center A hE θ w (lineAct R s u)) (f' := L)
    (C := CA * δ * (‖w‖ * ‖u‖)) (fun s _ => (hL s).hasDerivWithinAt) (fun s _ => hLb s)
    (mem_univ 0) (mem_univ t)
  rw [sub_zero, Real.norm_eq_abs, lineAct_zero, ← gainForm_sub] at h
  exact h.trans_eq (by ring)

private theorem shellMove_complexify (t : ℝ) (u : Lp ℝ 2 μ[R]) :
    wavePacketShellMove R 1 0 t (complexify R u) - complexify R u =
      complexify R (lineAct R t u - u) := by
  rw [map_sub]
  refine congrArg (· - _) (Lp.ext ?_)
  filter_upwards [wavePacketShellMove_ae (a := 1) (v := 0) t (complexify R u),
    ((wavePacketShellFlow R 1 0).measurePreserving t).quasiMeasurePreserving.ae_eq_comp
      (wavePacketComplexify_ae u), wavePacketComplexify_ae (lineAct R t u),
    (wavePacketShellFlow R 1 0).lpFlow_ae t u] with z h₁ h₂ h₃ h₄
  rw [h₁, h₃, show lineAct R t u z = _ from h₄]
  exact h₂

private theorem complexify_smallMul (hE : SmallBounded E B₀) {x : Lp ℝ 2 μ[R]} {xE : Shell[R]}
    (hx : xE =ᵐ[μ[R]] fun z => E z * complexify R x z) :
    xE = complexify R (smallMul μ[R] hE x) := by
  refine Lp.ext ?_
  filter_upwards [hx, wavePacketComplexify_ae x, wavePacketComplexify_ae (smallMul μ[R] hE x),
    smallMul_ae hE x] with z h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, Complex.ofReal_mul]

/-- Lemma 5.5, the bound of `[S₀, e] ∂ₓ`: the commutator of the test of the sphere with the
multiplication by `E` on the difference of a field and its translate along the line. -/
theorem norm_inner_shellGain_le
    (hA : ∀ i, IsWavePacketTest N Λ σ (X.amplitude i) R d (X.cutoff i) CA κ (A i) (D' i))
    (hr : ∀ i, IsWavePacketRegular CA (A i)) (hCA : 0 ≤ CA) (hd : 1 ≤ d) (hdR : 12 * d ≤ R)
    (hR : 0 < R) (hδ : 0 ≤ δ) (hE : SmallBounded E B₀)
    (hg : ∀ i, ∃ g, IsWavePacketExtension (X.center i) R δ (tsupport (X.cutoff i)) E g)
    (θ : OuterTorus) (t : ℝ) {w u wE yE : Shell[R]} (hw : ∀ᵐ z ∂μ[R], w z = ((w z).re : ℂ))
    (hu : ∀ᵐ z ∂μ[R], u z = ((u z).re : ℂ)) (hwE : wE =ᵐ[μ[R]] fun z => E z * w z)
    (hyE : yE =ᵐ[μ[R]] fun z => E z * (wavePacketShellMove R 1 0 t u - u) z) :
    ‖⟪w, wavePacketShellTest hR d X.center A θ yE⟫_ℂ -
        ⟪wE, wavePacketShellTest hR d X.center A θ (wavePacketShellMove R 1 0 t u - u)⟫_ℂ‖ ≤
      CA * δ * |t| * (‖w‖ * ‖u‖) := by
  obtain ⟨w₀, rfl⟩ := exists_wavePacketComplexify hw
  obtain ⟨u₀, rfl⟩ := exists_wavePacketComplexify hu
  rw [shellMove_complexify] at hyE ⊢
  rw [complexify_smallMul hE hwE, complexify_smallMul hE hyE, norm_wavePacketComplexify,
    norm_wavePacketComplexify]
  exact X.norm_gainForm_le hA hr hCA hd hdR hR hδ hE hg θ t (w₀, u₀)

end WavePacketAtlas

end NLW
