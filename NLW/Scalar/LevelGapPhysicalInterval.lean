module

public import NLW.Scalar.LevelGapPhysicalEnergyAssembly
public import NLW.Scalar.LevelGapStrongDerivative

import all NLW.Scalar.LevelGapPhysicalEvolution
import all NLW.Scalar.LevelPhysicalTests
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! # The physical Hill evolution on a compact test interval -/

public section

noncomputable section

open Filter LineDeriv MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "S" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "GapL²" => WithLp 2 (L² × L²)
local notation "Blocks" => Fin 2 → Fin 2 → L² →L[ℂ] L²

private theorem compact_physical_slice {f : ST → ℂ} (hf : HasCompactSupport f) (t : ℝ) :
    HasCompactSupport (fun y ↦ f (t, y)) :=
  HasCompactSupport.of_support_subset_isCompact (hf.image continuous_snd) fun y hy ↦
    ⟨(t, y), subset_tsupport f hy, rfl⟩

private theorem smooth_physical_drift {B : Fin 3 → CT → ℝ} {v : CT → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (annularPhysicalDrift B v) := by
  have hd {f : CT → ℝ} (hf : ContDiff ℝ ∞ f) (d : CT) :
      ContDiff ℝ ∞ (fun x ↦ fderiv ℝ f x d) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  unfold annularPhysicalDrift
  exact (ContDiff.sum fun i _ ↦ (hB i).mul (hd hv _)).add
    (((ContDiff.sum fun i _ ↦ hd (hB i) _).div_const 2).mul hv)

private theorem tsupport_physical_drift_subset (B : Fin 3 → CT → ℝ) (v : CT → ℝ) :
    tsupport (annularPhysicalDrift B v) ⊆ tsupport v := by
  apply closure_minimal _ (isClosed_tsupport v)
  intro x hx
  by_contra hn
  have hzero (y : CT) : (0 : CT →L[ℝ] ℝ) y = 0 := rfl
  exact hx (by simp only [annularPhysicalDrift, image_eq_zero_of_notMem_tsupport hn,
    fderiv_of_notMem_tsupport ℝ hn, hzero, mul_zero, Finset.sum_const_zero, add_zero])

/-- A spatial slice of a spacetime Schwartz function, with its pointwise representative. -/
@[expose] def physicalGapSchwartzSlice (p : 𝓢(ST, ℂ)) (t : ℝ) : S :=
  let L := ContinuousLinearMap.inr ℝ ℝ Space
  SchwartzMap.compCLMOfAntilipschitz ℝ L.hasTemperateGrowth
    (show AntilipschitzWith 1 L from (show Isometry L from Isometry.of_dist_eq fun x y ↦ by
      change dist ((0 : ℝ), x) (0, y) = dist x y
      simp only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]).antilipschitzWith)
    (p.compSubConstCLM ℝ (-t, 0))

/-- The slice inherits the value of the spacetime function at its given time. -/
theorem physicalGapSchwartzSlice_apply (p : 𝓢(ST, ℂ)) (t : ℝ) (y : Space) :
    physicalGapSchwartzSlice p t y = p (t, y) := by
  simp only [physicalGapSchwartzSlice, SchwartzMap.compCLMOfAntilipschitz_apply,
    Function.comp_apply, SchwartzMap.compSubConstCLM_apply, ContinuousLinearMap.inr_apply,
    Prod.mk_sub_mk, sub_neg_eq_add, zero_add, sub_zero]

/-- The compact perturbation of each metric entry has a Schwartz representative
at every time, with symmetry preserved in the representatives. -/
theorem exists_physical_gap_metric_schwartz
    {g : Fin 3 → Fin 3 → ST → ℝ} {K : Set Space} (hK : IsCompact K)
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hsym : ∀ i j, g j i = g i j)
    (y₀ : Space) (hext : ∀ t i j y, y ∉ K → g i j (t, y) = g i j (t, y₀)) :
    ∃ g₁ : ℝ → Fin 3 → Fin 3 → S,
      (∀ t i j, g₁ t j i = g₁ t i j) ∧
      ∀ t i j y, (g i j (t, y) : ℂ) = (g i j (t, y₀) : ℂ) + g₁ t i j y := by
  let f (t : ℝ) (i j : Fin 3) (y : Space) := ((g i j (t, y) - g i j (t, y₀) : ℝ) : ℂ)
  have hc (t : ℝ) (i j : Fin 3) : HasCompactSupport (f t i j) :=
    HasCompactSupport.of_support_subset_isCompact hK fun y hy ↦ by
      by_contra hn
      exact hy (by simp only [f, hext t i j y hn, sub_self, Complex.ofReal_zero])
  have hf (t : ℝ) (i j : Fin 3) : ContDiff ℝ ∞ (f t i j) :=
    Complex.ofRealCLM.contDiff.comp (((hg i j).comp
      (contDiff_const.prodMk contDiff_id)).sub contDiff_const)
  refine ⟨fun t i j ↦ (hc t i j).toSchwartzMap (hf t i j), ?_, ?_⟩
  · intro t i j
    ext y
    change f t j i y = f t i j y
    simp only [f, hsym i j]
  · intro t i j y
    change _ = _ + f t i j y
    simp only [f, Complex.ofReal_sub, add_sub_cancel]

private theorem physical_gap_transport_eq_zero
    {B : Fin 3 → ST → ℝ} {w : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hw : ContDiff ℝ ∞ w)
    {x : CT} (hx : levelPhysicalCoordinates x ∉ tsupport w) :
    scalarTransport (fun j ↦ B j ∘ levelPhysicalCoordinates) (w ∘ levelPhysicalCoordinates) x = 0 := by
  let e := levelPhysicalCoordinates
  have hd := (hw.differentiable (by simp) (e x)).hasFDerivAt.comp x e.hasFDerivAt
  rw [fderiv_of_notMem_tsupport ℝ hx, ContinuousLinearMap.zero_comp] at hd
  rw [scalarTransport_apply (fun j ↦ ((hB j).comp e.contDiff).differentiable (by simp) x)
    hd.differentiableAt, hd.fderiv]
  have hz : w (e x) = 0 := image_eq_zero_of_notMem_tsupport hx
  have hzero (y : CT) : (0 : CT →L[ℝ] ℝ) y = 0 := rfl
  simp only [hzero, smul_zero, Finset.sum_const_zero, add_zero, Function.comp_apply, hz]

private theorem exists_physical_gap_drift_row
    {B : Fin 3 → ST → ℝ} {w : ST → ℝ} {v : CT → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hwc : HasCompactSupport w)
    (hv : ContDiff ℝ ∞ v) (hvz : ∀ x, levelPhysicalCoordinates x ∉ tsupport w → v x = 0)
    (t : ℝ) :
    ∃ d : L², (d : Space → ℂ) =ᵐ[volume] fun y ↦
      (annularPhysicalDrift (fun j ↦ B j ∘ levelPhysicalCoordinates) v (scalarSliceMap t y) : ℝ) := by
  let e := levelPhysicalCoordinates
  let d (z : ST) := (annularPhysicalDrift (fun j ↦ B j ∘ e) v (e.symm z) : ℂ)
  have hv' : tsupport v ⊆ e ⁻¹' tsupport w := by
    apply closure_minimal _ ((isClosed_tsupport w).preimage e.continuous)
    intro x hx
    exact by_contra fun h ↦ hx (hvz x h)
  have hc : HasCompactSupport d := by
    apply hwc.of_isClosed_subset (isClosed_tsupport d)
    apply closure_minimal _ (isClosed_tsupport w)
    intro z hz
    by_contra hn
    have hnot : e.symm z ∉ tsupport v := by
      intro hvz
      have hh := hv' hvz
      change e (e.symm z) ∈ tsupport w at hh
      rw [e.apply_symm_apply] at hh
      exact hn hh
    exact hz (by
      change (↑(annularPhysicalDrift _ _ _) : ℂ) = 0
      rw [image_eq_zero_of_notMem_tsupport
        (fun h ↦ hnot (tsupport_physical_drift_subset (fun j ↦ B j ∘ e) v h)),
        Complex.ofReal_zero])
  have hd : Continuous d :=
    Complex.ofRealCLM.continuous.comp ((smooth_physical_drift
      (fun j ↦ (hB j).comp e.contDiff) hv).continuous.comp e.symm.continuous)
  have hm := (hd.comp (continuous_const.prodMk continuous_id)).memLp_of_hasCompactSupport
    (p := 2) (μ := volume) (compact_physical_slice hc t)
  refine ⟨hm.toLp _, hm.coeFn_toLp.trans (.of_forall fun y ↦ ?_)⟩
  have he : e (scalarSliceMap t y) = (t, y) := rfl
  change d (t, y) = _
  rw [← he]
  simp only [d, e.symm_apply_apply, e]

/-- The compact test has physical drift and source representatives in spatial
square-integrable functions. They give the strong derivative of its two Hill rows. -/
theorem exists_physical_gap_interval_row_derivative
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ}
    {h δ b : ℝ} (hh : 0 < h) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (V₀ : ℝ → ℝ) (t : ℝ) (g₀ : Fin 3 → Fin 3 → ℂ) (g₁ : Fin 3 → Fin 3 → S)
    (hsym : ∀ i j, g₁ j i = g₁ i j)
    (hg₁ : ∀ i j y, (g i j (t, y) : ℂ) = g₀ i j + g₁ i j y)
    (p₁ p₂ : 𝓢(ST, ℂ))
    (hp₁ : ∀ a y, p₁ (a, y) = ((sourceScheduleScale h δ a)⁻¹ * w (a, y) : ℝ))
    (hp₂ : ∀ a y, p₂ (a, y) = (scalarTransport (fun j ↦ B j ∘ levelPhysicalCoordinates)
      (w ∘ levelPhysicalCoordinates) (scalarSliceMap a y) : ℝ)) :
    let H := sourceScheduleScale h δ
    let z := fun a ↦ WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ a, spacetimeSchwartzSliceL2 p₂ a)
    let M := annularPhysicalHillAction (H t) (V₀ t) g₀ g₁
      (physicalGapSchwartzSlice p₁ t, physicalGapSchwartzSlice p₂ t)
    let Az : GapL² := WithLp.toLp 2 ((annularRealSchwartzPart M.1).toLp 2,
      (annularRealSchwartzPart M.2).toLp 2)
    let B' := fun j ↦ B j ∘ levelPhysicalCoordinates
    let Z₁ := fun x : CT ↦ (H x.1)⁻¹ * w (levelPhysicalCoordinates x)
    let Z₂ := scalarTransport B' (w ∘ levelPhysicalCoordinates)
    let D (y : Space) : ℝ × ℝ :=
      (annularPhysicalDrift B' Z₁ (scalarSliceMap t y),
        annularPhysicalDrift B' Z₂ (scalarSliceMap t y))
    let R (y : Space) : ℝ × ℝ :=
      let x := scalarSliceMap t y
      annularPhysicalRemainder δ b (H t) (V (t, y) - (H t)⁻¹ ^ 2 * V₀ t)
        (annularPhysicalMetricCorrection g₁ y).re (Z₁ x, Z₂ x) +
        (0, physicalLevelOperator B g V b w (t, y))
    ∃ d u : L² × L²,
      (d.1 : Space → ℂ) =ᵐ[volume] (fun y ↦ ((D y).1 : ℂ)) ∧
      (d.2 : Space → ℂ) =ᵐ[volume] (fun y ↦ ((D y).2 : ℂ)) ∧
      (u.1 : Space → ℂ) =ᵐ[volume] (fun y ↦ ((R y).1 : ℂ)) ∧
      (u.2 : Space → ℂ) =ᵐ[volume] (fun y ↦ ((R y).2 : ℂ)) ∧
      HasDerivAt z ((H t)⁻¹ • Az + WithLp.toLp 2 u - WithLp.toLp 2 d) t := by
  intro H z M Az B' Z₁ Z₂ D R
  let e := levelPhysicalCoordinates
  have hH : H t ≠ 0 := (mul_pos hh (Real.exp_pos _)).ne'
  have he (x : CT) : scalarSliceMap x.1 (e x).2 = x := by
    change e.symm (e x) = x
    exact e.symm_apply_apply x
  have hZ₁ : Z₁ = fun x ↦ (p₁ (e x)).re := by
    funext x
    change _ = (p₁ (x.1, (e x).2)).re
    rw [hp₁, Complex.ofReal_re]
    rfl
  have hZ₂ : Z₂ = fun x ↦ (p₂ (e x)).re := by
    funext x
    change _ = (p₂ (x.1, (e x).2)).re
    rw [hp₂, Complex.ofReal_re, he]
  obtain ⟨d₁, hd₁⟩ := exists_physical_gap_drift_row hB hwc
    (show ContDiff ℝ ∞ Z₁ by
      rw [hZ₁]
      exact Complex.reCLM.contDiff.comp ((p₁.smooth ⊤).comp e.contDiff))
    (fun x hx ↦ by dsimp only [Z₁]; rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]) t
  obtain ⟨d₂, hd₂⟩ := exists_physical_gap_drift_row hB hwc
    (show ContDiff ℝ ∞ Z₂ by
      rw [hZ₂]
      exact Complex.reCLM.contDiff.comp ((p₂.smooth ⊤).comp e.contDiff))
    (fun _ hx ↦ physical_gap_transport_eq_zero hB hw hx) t
  let v : S := ((H t : ℝ) : ℂ) • physicalGapSchwartzSlice p₁ t
  let z₂ := physicalGapSchwartzSlice p₂ t
  have hv (y : Space) : v y = (w (t, y) : ℂ) := by
    rw [show v = ((H t : ℝ) : ℂ) • physicalGapSchwartzSlice p₁ t from rfl,
      smul_apply, physicalGapSchwartzSlice_apply, hp₁, smul_eq_mul,
      ← Complex.ofReal_mul, ← mul_assoc, mul_inv_cancel₀ hH, one_mul]
  have hscaled : (((H t)⁻¹ : ℝ) : ℂ) • v = physicalGapSchwartzSlice p₁ t := by
    dsimp only [v]
    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hH, Complex.ofReal_one, one_smul]
  obtain ⟨u, hu₁, hu₂, _⟩ := hasDerivAt_physical_gap_separated_drift
    (V := V) (b := b) (δ := δ) hh hB hg hw V₀ t g₀ g₁ v z₂ hsym hg₁ hv
    p₁ p₂ hp₁ hp₂ (physicalGapSchwartzSlice_apply p₂ t) (d₁, d₂) hd₁ hd₂
  refine ⟨(d₁, d₂), u, hd₁, hd₂, hu₁, hu₂, ?_⟩
  have hd := hasDerivAt_physical_gap_rows_of_representatives
    (V := V) (b := b) (δ := δ) hh hB hg hw V₀ t g₀ g₁ v z₂ hsym hg₁ hv
    p₁ p₂ hp₁ hp₂ (physicalGapSchwartzSlice_apply p₂ t) (d₁, d₂) u hd₁ hd₂ hu₁ hu₂
  rwa [hscaled] at hd


local notation "Σ" => (volume + Measure.dirac (0 : Space))
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

private theorem eq_of_levelGapWeyl_rep
    {q : Space → Space → ℂ} {Q R : L² →L[ℂ] L²}
    (hQ : ∀ v : L², Q v =ᵐ[volume] weylFourierOp Σ q v)
    (hR : ∀ v : L², R v =ᵐ[volume] weylFourierOp Σ q v) : Q = R :=
  ContinuousLinearMap.ext fun v ↦ Lp.ext ((hQ v).trans (hR v).symm)

private theorem differentiable_levelGapWeyl_time_jet
    {K : Set Space} (hK : IsCompact K)
    {f : ℝ × (Space × Space) → ℂ} {e : ℝ × Space → ℂ}
    (hf : ContDiff ℝ ∞ f) (he : ContDiff ℝ ∞ e)
    (hExt : ∀ t y ξ, y ∉ K → f (t, y, ξ) = e (t, ξ))
    (hfreq : ∀ a, ∃ r > (0 : ℝ), ∃ F : Set Space, IsCompact F ∧
      ∀ t ∈ Metric.ball a r, ∀ ξ ∉ F, (∀ y, f (t, y, ξ) = 0) ∧ e (t, ξ) = 0)
    {Q : ℝ → L² →L[ℂ] L²}
    (hQ : ∀ t (v : L²), Q t v =ᵐ[volume] weylFourierOp Σ
      (levelGapShiftAmplitude (fun y ξ ↦ f (t, y, ξ)) (fun ξ ↦ e (t, ξ))) v) :
    Differentiable ℝ Q ∧ Continuous (deriv Q) := by
  have hjet {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {u : ℝ × X → ℂ} (hu : ContDiff ℝ ∞ u) (t : ℝ) (x : X) :
      HasDerivAt (fun s ↦ u (s, x)) (levelGapTimeJet u (t, x)) t :=
    (hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have hft : ContDiff ℝ ∞ (levelGapTimeJet f) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have het : ContDiff ℝ ∞ (levelGapTimeJet e) :=
    (he.fderiv_right (by simp)).clm_apply contDiff_const
  have hExt' (t : ℝ) (y ξ : Space) (hy : y ∉ K) :
      levelGapTimeJet f (t, y, ξ) = levelGapTimeJet e (t, ξ) :=
    ((hjet hf t (y, ξ)).congr_of_eventuallyEq (.of_forall fun s ↦ (hExt s y ξ hy).symm)).unique
      (hjet he t ξ)
  have hfreq' (a : ℝ) : ∃ r > (0 : ℝ), ∃ F : Set Space, IsCompact F ∧
      ∀ t ∈ Metric.ball a r, ∀ ξ ∉ F,
        (∀ y, levelGapTimeJet f (t, y, ξ) = 0) ∧ levelGapTimeJet e (t, ξ) = 0 := by
    obtain ⟨r, hr, F, hF, hZ⟩ := hfreq a
    refine ⟨r, hr, F, hF, fun t ht ξ hξ ↦ ?_⟩
    have hball : ∀ᶠ s in 𝓝 t, s ∈ Metric.ball a r := Metric.isOpen_ball.mem_nhds ht
    exact ⟨fun y ↦ ((hjet hf t (y, ξ)).congr_of_eventuallyEq
      (hball.mono fun s hs ↦ ((hZ s hs ξ hξ).1 y).symm)).unique (hasDerivAt_const t 0),
      ((hjet he t ξ).congr_of_eventuallyEq
        (hball.mono fun s hs ↦ ((hZ s hs ξ hξ).2).symm)).unique (hasDerivAt_const t 0)⟩
  obtain ⟨P, P', hP, hP', hPd, _, _⟩ :=
    exists_levelGapWeylCurve_of_compact_slices hK hf he hExt hfreq
  obtain ⟨R, _, hR, _, hRd, _, _⟩ :=
    exists_levelGapWeylCurve_of_compact_slices hK hft het hExt' hfreq'
  have hpeq : P = Q := funext fun t ↦ eq_of_levelGapWeyl_rep (hP t) (hQ t)
  have hreq : R = P' := funext fun t ↦ eq_of_levelGapWeyl_rep (hR t) (hP' t)
  subst P
  subst R
  have hder : deriv Q = P' := funext fun t ↦ (hPd t).deriv
  rw [hder]
  exact ⟨fun t ↦ (hPd t).differentiableAt, continuous_iff_continuousAt.mpr
    fun t ↦ (hRd t).continuousAt⟩

/-- Quantization of a smooth compact radial Hill profile is differentiable in
operator norm, and its operator-norm derivative is continuous. -/
theorem differentiable_levelGapPhysicalWeylCurve
    {V : ℝ → ℝ} {P : ℝ → Mat} {χ : ℝ → ℝ}
    {j : Fin 3} {l u c : ℝ} (hl : 0 < l) (hc : 0 < c)
    (hP : ContDiff ℝ ∞ (levelGapProfiles V P χ j))
    (hs : ∀ k ∉ Icc l u, ∀ θ, levelGapProfiles V P χ j (k, θ) = 0)
    {K : Set Space} (hK : IsCompact K) (y₀ : Space)
    {B : ℝ × Space → LevelMetric} {H θ : ℝ → ℝ}
    (hB : ContDiff ℝ ∞ B) (hH : ContDiff ℝ ∞ H) (hθ : ContDiff ℝ ∞ θ)
    (hHp : ∀ t, 0 < H t)
    (hell : ∀ t y ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (B (t, y)) ξ)
    (hExt : ∀ t y, y ∉ K → B (t, y) = B (t, y₀)) (i k : Fin 2)
    {Q : ℝ → L² →L[ℂ] L²}
    (hQ : ∀ t (v : L²), Q t v =ᵐ[volume] weylFourierOp Σ
      (levelGapPhysicalAmplitude V P χ j B H θ y₀ i k t) v) :
    Differentiable ℝ Q ∧ Continuous (deriv Q) := by
  let f (p : ℝ × (Space × Space)) :=
    (levelGapPhysicalProfile V P χ j B H θ p.1 p.2.1 p.2.2 i k : ℂ)
  let e (p : ℝ × Space) := f (p.1, y₀, p.2)
  have hg := (contDiff_levelGapPhysicalProfile hl hP
    (fun k hk θ ↦ hs k (fun h ↦ (not_le_of_gt hk) h.1) θ) hB hH hθ).comp
      ((contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd)
  have hf : ContDiff ℝ ∞ f :=
    Complex.ofRealCLM.contDiff.comp (contDiff_pi.mp (contDiff_pi.mp hg i) k)
  have he : ContDiff ℝ ∞ e := hf.comp
    (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  have hE (t : ℝ) (y ξ : Space) (hy : y ∉ K) : f (t, y, ξ) = e (t, ξ) := by
    simp only [f, e, levelGapPhysicalProfile, hExt t y hy]
  have hz (a : ℝ) : ∃ r > (0 : ℝ), ∃ F : Set Space, IsCompact F ∧
      ∀ t ∈ Metric.ball a r, ∀ ξ ∉ F, (∀ y, f (t, y, ξ) = 0) ∧ e (t, ξ) = 0 := by
    obtain ⟨r, hr, F, hF, hbound⟩ := exists_levelGapAngularRadius_outer_support
      (u := u) hc hH.continuous hHp hell a
    refine ⟨r, hr, F, hF, fun t ht ξ hξ ↦ ?_⟩
    have hzero (y : Space) : f (t, y, ξ) = 0 := by
      simp only [f, levelGapPhysicalProfile,
        hs _ (fun h ↦ (not_le_of_gt (hbound t ht ξ hξ y)) h.2),
        Matrix.zero_apply, Complex.ofReal_zero]
    exact ⟨hzero, hzero y₀⟩
  exact differentiable_levelGapWeyl_time_jet hK hf he hE hz hQ


/-- The signed error density in the weighted physical pairing, with the four
ordered products kept separate for their subsequent estimates. -/
@[expose] def physicalGapSignedError
    (H r F : ℝ → ℝ) (δ : ℝ) (z Az AstarQz Bz BQz u : ℝ → GapL²)
    (p : Fin 4 → ℝ → GapL²) (Q Qslow C R : ℝ → GapL² →L[ℝ] GapL²) (t : ℝ) : ℝ :=
  let W := r t ^ 2 * Real.exp (-2 * F t) * H t ^ (1 / 2 : ℝ)
  let W' := (2 * r t * deriv r t - r t ^ 2 * (2 * deriv F t + δ / 2)) *
    (Real.exp (-2 * F t) * H t ^ (1 / 2 : ℝ))
  (W * (H t)⁻¹) * (inner ℝ (z t) (AstarQz t - p 0 t) +
    inner ℝ (z t) (Q t (Az t) - p 1 t) -
    inner ℝ (z t) ((C t).adjoint (C t (z t)) - p 2 t) -
    inner ℝ (z t) ((R t).adjoint (R t (z t)) - p 3 t)) +
  W * (inner ℝ (z t) (BQz t - Q t (Bz t)) + inner ℝ (z t) (Qslow t (z t)) +
    inner ℝ (u t) (Q t (z t)) + inner ℝ (z t) (Q t (u t))) +
  W' * inner ℝ (z t) (Q t (z t))

private theorem continuous_levelGapWeylBlock {Q : ℝ → Blocks}
    (hQ : ∀ i j, Continuous (fun t ↦ Q t i j)) :
    Continuous (fun t ↦ levelGapWeylBlock (Q t)) :=
  continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    (levelGapWeylBlockEntry i j).continuous.comp (hQ i j)

private theorem continuous_deriv_levelGapWeylBlock {Q : ℝ → Blocks}
    (hQ : ∀ i j, Differentiable ℝ (fun t ↦ Q t i j) ∧
      Continuous (deriv (fun t ↦ Q t i j))) :
    Continuous (deriv (fun t ↦ levelGapWeylBlock (Q t))) := by
  have he : deriv (fun t ↦ levelGapWeylBlock (Q t)) =
      fun t ↦ levelGapWeylBlock (fun i j ↦ deriv (fun s ↦ Q s i j) t) := by
    funext t
    exact (hasDerivAt_levelGapWeylBlock (fun i j ↦
      ((hQ i j).1 t).hasDerivAt)).deriv
  rw [he]
  exact continuous_levelGapWeylBlock fun i j ↦ (hQ i j).2

private theorem hasDerivAt_physicalGapSchwartzPair (p₁ p₂ : 𝓢(ST, ℂ)) (t : ℝ) :
    HasDerivAt (fun a ↦ (WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ a,
      spacetimeSchwartzSliceL2 p₂ a) : GapL²))
      (WithLp.toLp 2 (spacetimeSchwartzSliceL2
        (lineDerivOpCLM ℝ 𝓢(ST, ℂ) ((1, 0) : ST) p₁) t, spacetimeSchwartzSliceL2
        (lineDerivOpCLM ℝ 𝓢(ST, ℂ) ((1, 0) : ST) p₂) t)) t :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ L² L²).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    t (HasDerivAt.prodMk (hasDerivAt_spacetimeSchwartzSliceL2 p₁ t)
      (hasDerivAt_spacetimeSchwartzSliceL2 p₂ t))

private theorem hasDerivAt_physicalGapScheduleScale (h δ t : ℝ) :
    HasDerivAt (sourceScheduleScale h δ) (-δ * sourceScheduleScale h δ t) t := by
  have he : -δ * sourceScheduleScale h δ t = h * (Real.exp (-δ * t) * -δ) := by
    unfold sourceScheduleScale
    ring
  rw [he]
  change HasDerivAt (fun s ↦ h * Real.exp (-δ * s)) _ t
  simpa only [id_eq, mul_one] using (((hasDerivAt_id t).const_mul (-δ)).exp.const_mul h)

/-- The neighboring square inequality for actual Schwartz rows and Weyl blocks.
The signed density is integrable by its identity with the energy derivative
minus the square density. The three pointwise pairing identities identify the
ordered adjoint actions and the common-midpoint principal products. -/
theorem integral_physical_gap_neighboring_squares_le_of_weyl_blocks
    {B : Fin 3 → ST → ℝ} {w : ST → ℝ} (hw : ContDiff ℝ ∞ w)
    (hB : ∀ j, ContDiff ℝ ∞ (B j))
    {a b h δ γ R : ℝ} (hab : a ≤ b) (hh : 0 < h) (hδ : 0 ≤ δ)
    {A widths : ℕ → ℝ} (ht : ∀ j, 0 < widths j) (i : ℕ)
    (ha : ∀ y, (a, y) ∉ tsupport w) (hb : ∀ y, (b, y) ∉ tsupport w)
    (p₁ p₂ : 𝓢(ST, ℂ))
    (hp₁ : ∀ t y, p₁ (t, y) = ((sourceScheduleScale h δ t)⁻¹ * w (t, y) : ℝ))
    (hp₂ : ∀ t y, p₂ (t, y) = (scalarTransport (fun j ↦ B j ∘ levelPhysicalCoordinates)
      (w ∘ levelPhysicalCoordinates) (scalarSliceMap t y) : ℝ))
    (Az AstarQz Bz BQz u : ℝ → GapL²) (p : Fin 4 → ℝ → GapL²)
    (Q Qfast Qslow C Sroot : ℝ → Blocks)
    (hQreg : ∀ i j, Differentiable ℝ (fun t ↦ Q t i j) ∧
      Continuous (deriv (fun t ↦ Q t i j)))
    (hCreg : ∀ i j, Continuous (fun t ↦ C t i j))
    (hSreg : ∀ i j, Continuous (fun t ↦ Sroot t i j)) :
    let H := sourceScheduleScale h δ
    let z (t : ℝ) : GapL² := WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ t, spacetimeSchwartzSliceL2 p₂ t)
    let r := levelRamp (A i) R
    let F := smoothLevel γ (δ / 32) A widths i
    let G := smoothLevel γ (δ / 32) A widths (i + 1)
    let q := fun t ↦ levelGapWeylBlock (Q t)
    let qf := fun t ↦ levelGapWeylBlock (Qfast t)
    let qs := fun t ↦ levelGapWeylBlock (Qslow t)
    let c := fun t ↦ levelGapWeylBlock (C t)
    let s := fun t ↦ levelGapWeylBlock (Sroot t)
    let errors := physicalGapSignedError H r F δ z Az AstarQz Bz BQz u p q qs c s
    (∀ t ∈ uIcc a b, HasDerivAt z ((H t)⁻¹ • Az t + u t - Bz t) t) →
    (∀ t, HasDerivAt q ((H t)⁻¹ • qf t + qs t) t) →
    (∀ t ∈ uIcc a b, inner ℝ (Az t) (q t (z t)) = inner ℝ (z t) (AstarQz t)) →
    (∀ t ∈ uIcc a b, inner ℝ (Bz t) (q t (z t)) = -inner ℝ (z t) (BQz t)) →
    (∀ t ∈ uIcc a b, inner ℝ (z t) (qf t (z t) + p 0 t + p 1 t) =
      inner ℝ (z t) (p 2 t + p 3 t)) →
    IntervalIntegrable errors volume a b ∧
      ∀ J ∈ ({F, G} : Set (ℝ → ℝ)),
        (∫ t in a..b, (r t * Real.exp (-J t) * H t ^ (-(1 / 4) : ℝ)) ^ 2 *
          ‖c t (z t)‖ ^ 2) ≤ -(∫ t in a..b, errors t) := by
  intro H z r F G q qf qs c s errors hz hq hA hBq hp
  let q' (t : ℝ) := (H t)⁻¹ • qf t + qs t
  let W (t : ℝ) := r t ^ 2 * Real.exp (-2 * F t) * H t ^ (1 / 2 : ℝ)
  let W' (t : ℝ) := (2 * r t * deriv r t - r t ^ 2 * (2 * deriv F t + δ / 2)) *
    (Real.exp (-2 * F t) * H t ^ (1 / 2 : ℝ))
  let square (J : ℝ → ℝ) (t : ℝ) :=
    (r t * Real.exp (-J t) * H t ^ (-(1 / 4) : ℝ)) ^ 2
  let squares (t : ℝ) := square F t * (‖c t (z t)‖ ^ 2 + ‖s t (z t)‖ ^ 2)
  have hHp (t : ℝ) : 0 < H t := mul_pos hh (Real.exp_pos _)
  have hHc : Continuous H := continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_physicalGapScheduleScale h δ t).continuousAt
  have hr := contDiff_levelRamp (A i) R
  have hF := contDiff_smoothLevel γ (δ / 32) A widths i
  have hG := contDiff_smoothLevel γ (δ / 32) A widths (i + 1)
  have hW (t : ℝ) : HasDerivAt W (W' t) t :=
    hasDerivAt_annular_gap_weight
      ((hr.differentiable (by simp) t).hasDerivAt)
      ((hF.differentiable (by simp) t).hasDerivAt)
      (hasDerivAt_physicalGapScheduleScale h δ t) (hHp t)
  have hWc : Continuous W := continuous_iff_continuousAt.mpr fun t ↦ (hW t).continuousAt
  have hW'c : Continuous W' := by
    unfold W'
    exact (((continuous_const.mul hr.continuous).mul (hr.continuous_deriv (by simp))).sub
      ((hr.continuous.pow 2).mul ((continuous_const.mul (hF.continuous_deriv (by simp))).add
        continuous_const))).mul
      ((Real.continuous_exp.comp (continuous_const.mul hF.continuous)).mul
        (hHc.rpow_const fun t ↦ Or.inl (hHp t).ne'))
  have hzc : Continuous z := continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_physicalGapSchwartzPair p₁ p₂ t).continuousAt
  have hdz : Continuous (deriv z) := by
    have hd : deriv z = fun t ↦ (WithLp.toLp 2 (spacetimeSchwartzSliceL2
        (lineDerivOpCLM ℝ 𝓢(ST, ℂ) ((1, 0) : ST) p₁) t, spacetimeSchwartzSliceL2
        (lineDerivOpCLM ℝ 𝓢(ST, ℂ) ((1, 0) : ST) p₂) t) : GapL²) :=
      funext fun t ↦ (hasDerivAt_physicalGapSchwartzPair p₁ p₂ t).deriv
    rw [hd]
    exact continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_physicalGapSchwartzPair _ _ t).continuousAt
  have hqc : Continuous q := continuous_iff_continuousAt.mpr fun t ↦ (hq t).continuousAt
  have hq'c : Continuous q' := by
    have he : deriv q = q' := funext fun t ↦ (hq t).deriv
    rw [← he]
    exact continuous_deriv_levelGapWeylBlock hQreg
  have hq'apply (t : ℝ) : q' t (z t) = (H t)⁻¹ • qf t (z t) + qs t (z t) := by
    have he := level_gap_physical_weyl_blocks_derivative_apply hq t (z t)
    have he' := (ContinuousLinearMap.apply ℝ GapL² (z t)).hasFDerivAt.comp_hasDerivAt t (hq t)
    exact he'.unique he
  have hc : Continuous (fun t ↦ c t (z t)) := (continuous_levelGapWeylBlock hCreg).clm_apply hzc
  have hs : Continuous (fun t ↦ s t (z t)) := (continuous_levelGapWeylBlock hSreg).clm_apply hzc
  have hsquare {J : ℝ → ℝ} (hJ : Continuous J) : Continuous (square J) :=
    (((hr.continuous.mul (Real.continuous_exp.comp hJ.neg)).mul
      (hHc.rpow_const fun t ↦ Or.inl (hHp t).ne')).pow 2)
  have hsquares : Continuous squares :=
    (hsquare hF.continuous).mul ((hc.norm.pow 2).add (hs.norm.pow 2))
  let dEnergy (t : ℝ) :=
    W' t * inner ℝ (z t) (q t (z t)) + W t *
      (inner ℝ (deriv z t) (q t (z t)) +
        inner ℝ (z t) (q' t (z t) + q t (deriv z t)))
  have hdEnergy : Continuous dEnergy := by
    have hqz := hqc.clm_apply hzc
    exact (hW'c.mul (hzc.inner hqz)).add (hWc.mul
      ((hdz.inner hqz).add (hzc.inner ((hq'c.clm_apply hzc).add (hqc.clm_apply hdz)))))
  have herr : IntervalIntegrable errors volume a b := by
    apply ((hdEnergy.sub hsquares).intervalIntegrable a b).congr
    intro t ht'
    have hit := uIoc_subset_uIcc ht'
    have he := annular_gap_weighted_square_pairing_eq (H t) (W t) (W' t)
      (q t) (q' t) (qf t) (qs t) (c t) (s t) (z t) (Az t) (AstarQz t)
      (Bz t) (BQz t) (u t) (p 0 t) (p 1 t) (p 2 t) (p 3 t)
      (hq'apply t) (hA t hit) (hBq t hit) (hp t hit)
    have hde : dEnergy t = squares t + errors t := by
      dsimp only [dEnergy, squares, square, errors, physicalGapSignedError]
      rw [(hz t hit).deriv, ← annular_gap_squared_ramp_div_scale _ _ _ (hHp t)]
      simpa only [W, W', add_assoc] using he
    change dEnergy t - squares t = errors t
    rw [hde, add_sub_cancel_left]
  refine ⟨herr, ?_⟩
  exact integral_physical_gap_neighboring_squares_le hw hB hab hh hδ ht i ha hb p₁ p₂ hp₁ hp₂
    Az AstarQz Bz BQz u p q q' qf qs c s hz (fun t _ ↦ hq t) (fun t _ ↦ hq'apply t)
    hA hBq hp (hsquares.intervalIntegrable a b)
    (((hsquare hF.continuous).mul (hc.norm.pow 2)).intervalIntegrable a b)
    (((hsquare hG.continuous).mul (hc.norm.pow 2)).intervalIntegrable a b) herr


/-- A smooth compact graph test yields the two neighboring integrated physical
Weyl squares on a finite time interval. The lower endpoint precedes the test
support. The pointwise ordered pairings retain their signed error integral. -/
theorem integral_compact_test_physical_gap_neighboring_squares_le
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    {Ω : Set ST} (w : weightedLevelCompactTests Ω) {a h δ γ R b₀ : ℝ}
    (hstart : ∀ x ∈ tsupport (w : ST → ℝ), a < x.1) (hh : 0 < h) (hδ : 0 ≤ δ)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hsym : ∀ i j, g j i = g i j)
    {A widths : ℕ → ℝ} (ht : ∀ j, 0 < widths j) (i : ℕ)
    {V₀ : ℝ → ℝ} {P : ℝ → Mat} {χ θ : ℝ → ℝ}
    {l u₀ ε : ℝ} (hl : 0 < l) (hε : 0 < ε)
    (hP : ContDiff ℝ ∞ P) (hχ : ContDiff ℝ ∞ χ)
    (hprofiles : ∀ n, ContDiff ℝ ∞ (levelGapProfiles V₀ P χ n))
    (hχs : ∀ k ∉ Icc l u₀, χ k = 0)
    {K : Set Space} (hK : IsCompact K) (y₀ : Space)
    {m : ST → LevelMetric} (hm : ContDiff ℝ ∞ m)
    (hmetric : ∀ i j x, g i j x = m x (EuclideanSpace.single j 1) i)
    (hell : ∀ t y ξ, ε * ‖ξ‖ ^ 2 ≤ levelMetricSq (m (t, y)) ξ)
    (hExt : ∀ t y, y ∉ K → m (t, y) = m (t, y₀))
    (hθ : ContDiff ℝ ∞ θ)
    (hθd : ∀ t, HasDerivAt θ (sourceScheduleScale h δ t)⁻¹ t)
    (Q Qfast Qslow C Sroot : ℝ → Blocks)
    (hQ : ∀ t i j (v : L²), Q t i j v =ᵐ[volume] weylFourierOp Σ
      (levelGapPhysicalAmplitude V₀ P χ 0 m (sourceScheduleScale h δ) θ y₀ i j t) v)
    (hC : ∀ t i j (v : L²), C t i j v =ᵐ[volume] weylFourierOp Σ
      (levelGapPhysicalAmplitude V₀ P χ 1 m (sourceScheduleScale h δ) θ y₀ i j t) v)
    (hS : ∀ t i j (v : L²), Sroot t i j v =ᵐ[volume] weylFourierOp Σ
      (levelGapPhysicalAmplitude V₀ P χ 2 m (sourceScheduleScale h δ) θ y₀ i j t) v)
    (hQfast : ∀ t i j (v : L²), Qfast t i j v =ᵐ[volume] weylFourierOp Σ
      (levelGapPhysicalAmplitude V₀ (deriv P) χ 0 m (sourceScheduleScale h δ) θ y₀ i j t) v)
    (hQslow : ∀ t i j (v : L²), Qslow t i j v =ᵐ[volume] weylFourierOp Σ
      (levelGapShiftAmplitude
        (fun y ξ ↦
          let k := fun a ↦ levelGapAngularRadius (m (a, y)) (sourceScheduleScale h δ a) ξ
          (2 * χ (k t) * deriv χ (k t) * deriv k t) • (P (θ t) i j : ℂ))
        (fun ξ ↦
          let k := fun a ↦ levelGapAngularRadius (m (a, y₀)) (sourceScheduleScale h δ a) ξ
          (2 * χ (k t) * deriv χ (k t) * deriv k t) • (P (θ t) i j : ℂ))) v) :
    ∃ (b : ℝ) (p₁ p₂ : 𝓢(ST, ℂ)) (g₁ : ℝ → Fin 3 → Fin 3 → S)
      (d u : ℝ → L² × L²),
      a < b ∧ (∀ x ∈ tsupport (w : ST → ℝ), x.1 < b) ∧
      (∀ t y, p₁ (t, y) = ((sourceScheduleScale h δ t)⁻¹ * (w : ST → ℝ) (t, y) : ℝ)) ∧
      (∀ t y, p₂ (t, y) = (scalarTransport (fun j ↦ B j ∘ levelPhysicalCoordinates)
        (w ∘ levelPhysicalCoordinates) (scalarSliceMap t y) : ℝ)) ∧
      (∀ t i j, g₁ t j i = g₁ t i j) ∧
      (∀ t i j y, (g i j (t, y) : ℂ) = (g i j (t, y₀) : ℂ) + g₁ t i j y) ∧
      let H := sourceScheduleScale h δ
      let z (t : ℝ) : GapL² := WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ t, spacetimeSchwartzSliceL2 p₂ t)
      let M (t : ℝ) := annularPhysicalHillAction (H t) (V₀ t) (fun i j ↦ (g i j (t, y₀) : ℂ))
        (g₁ t) (physicalGapSchwartzSlice p₁ t, physicalGapSchwartzSlice p₂ t)
      let Az (t : ℝ) : GapL² := WithLp.toLp 2 ((annularRealSchwartzPart (M t).1).toLp 2,
        (annularRealSchwartzPart (M t).2).toLp 2)
      let B' := fun j ↦ B j ∘ levelPhysicalCoordinates
      let Z₁ := fun x : CT ↦ (H x.1)⁻¹ * (w : ST → ℝ) (levelPhysicalCoordinates x)
      let Z₂ := scalarTransport B' (w ∘ levelPhysicalCoordinates)
      let res (t : ℝ) (y : Space) :=
        let x := scalarSliceMap t y
        annularPhysicalRemainder δ b₀ (H t) (V (t, y) - (H t)⁻¹ ^ 2 * V₀ t)
          (annularPhysicalMetricCorrection (g₁ t) y).re (Z₁ x, Z₂ x) +
          (0, physicalLevelOperator B g V b₀ w (t, y))
      (∀ t, ((d t).1 : Space → ℂ) =ᵐ[volume] (fun y ↦
        (annularPhysicalDrift B' Z₁ (scalarSliceMap t y) : ℝ))) ∧
      (∀ t, ((d t).2 : Space → ℂ) =ᵐ[volume] (fun y ↦
        (annularPhysicalDrift B' Z₂ (scalarSliceMap t y) : ℝ))) ∧
      (∀ t, ((u t).1 : Space → ℂ) =ᵐ[volume] (fun y ↦ ((res t y).1 : ℂ))) ∧
      (∀ t, ((u t).2 : Space → ℂ) =ᵐ[volume] (fun y ↦ ((res t y).2 : ℂ))) ∧
      let r := levelRamp (A i) R
      let F := smoothLevel γ (δ / 32) A widths i
      let G := smoothLevel γ (δ / 32) A widths (i + 1)
      let q := fun t ↦ levelGapWeylBlock (Q t)
      let qf := fun t ↦ levelGapWeylBlock (Qfast t)
      let qs := fun t ↦ levelGapWeylBlock (Qslow t)
      let c := fun t ↦ levelGapWeylBlock (C t)
      let s := fun t ↦ levelGapWeylBlock (Sroot t)
      let Bz := fun t ↦ WithLp.toLp 2 (d t)
      let uz := fun t ↦ WithLp.toLp 2 (u t)
      ∀ (AstarQz BQz : ℝ → GapL²) (p : Fin 4 → ℝ → GapL²),
        (∀ t ∈ uIcc a b, inner ℝ (Az t) (q t (z t)) = inner ℝ (z t) (AstarQz t)) →
        (∀ t ∈ uIcc a b, inner ℝ (Bz t) (q t (z t)) = -inner ℝ (z t) (BQz t)) →
        (∀ t ∈ uIcc a b, inner ℝ (z t) (qf t (z t) + p 0 t + p 1 t) =
          inner ℝ (z t) (p 2 t + p 3 t)) →
        let errors := physicalGapSignedError H r F δ z Az AstarQz Bz BQz uz p q qs c s
        IntervalIntegrable errors volume a b ∧
          ∀ J ∈ ({F, G} : Set (ℝ → ℝ)),
            (∫ t in a..b, (r t * Real.exp (-J t) * H t ^ (-(1 / 4) : ℝ)) ^ 2 *
              ‖c t (z t)‖ ^ 2) ≤ -(∫ t in a..b, errors t) := by
  have hw := w.property.1
  have hwc := w.property.2.1
  obtain ⟨p₁, p₂, hp₁, hp₂⟩ := exists_physical_gap_schwartz_rows hw hwc hB h δ
  obtain ⟨b, hab, hb, _⟩ := exists_physical_gap_time_endpoints hw hwc hB hstart h δ p₁ p₂ hp₁ hp₂
  have hext (t : ℝ) (i j : Fin 3) (y : Space) (hy : y ∉ K) :
      g i j (t, y) = g i j (t, y₀) := by
    rw [hmetric, hmetric, hExt t y hy]
  obtain ⟨g₁, hg₁sym, hg₁⟩ := exists_physical_gap_metric_schwartz hK hg hsym y₀ hext
  choose d u hd₁ hd₂ hu₁ hu₂ hdu using fun t ↦
    exists_physical_gap_interval_row_derivative (V := V) (b := b₀) hh hB hg hw hwc V₀ t
      (fun i j ↦ (g i j (t, y₀) : ℂ)) (g₁ t) (hg₁sym t) (hg₁ t) p₁ p₂ hp₁ hp₂
  refine ⟨b, p₁, p₂, g₁, d, u, hab, hb, hp₁, hp₂, hg₁sym, hg₁, hd₁, hd₂, hu₁, hu₂, ?_⟩
  intro r F G q qf qs c s Bz uz AstarQz BQz p hA hD hp
  have hHp (t : ℝ) : 0 < sourceScheduleScale h δ t := mul_pos hh (Real.exp_pos _)
  have hH : ContDiff ℝ ∞ (sourceScheduleScale h δ) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  obtain ⟨Q₁, C₁, S₁, Qf₁, Qs₁, hQ₁, _, _, hQf₁, hQs₁, hQd⟩ :=
    exists_levelGapPhysicalWeylBlocks hl hε hP hχ hprofiles hχs hK y₀ hm hH hθ hHp hθd hell hExt
  have heQ : Q₁ = Q := funext fun t ↦ funext fun i ↦ funext fun j ↦
    eq_of_levelGapWeyl_rep (hQ₁ t i j) (hQ t i j)
  have heQf : Qf₁ = Qfast := funext fun t ↦ funext fun i ↦ funext fun j ↦
    eq_of_levelGapWeyl_rep (hQf₁ t i j) (hQfast t i j)
  have heQs : Qs₁ = Qslow := funext fun t ↦ funext fun i ↦ funext fun j ↦
    eq_of_levelGapWeyl_rep (hQs₁ t i j) (hQslow t i j)
  rw [heQ, heQf, heQs] at hQd
  have hz {n : Fin 3} (k : ℝ) (hk : k ∉ Icc l u₀) (ϑ : ℝ) :
      levelGapProfiles V₀ P χ n (k, ϑ) = 0 :=
    levelGapProfiles_eq_zero_of_cutoff_zero (hχs k hk) n ϑ
  have hreg {n : Fin 3} {T : ℝ → Blocks}
      (hT : ∀ t i j (v : L²), T t i j v =ᵐ[volume] weylFourierOp Σ
        (levelGapPhysicalAmplitude V₀ P χ n m (sourceScheduleScale h δ) θ y₀ i j t) v)
      (i j : Fin 2) : Differentiable ℝ (fun t ↦ T t i j) ∧
        Continuous (deriv (fun t ↦ T t i j)) :=
    differentiable_levelGapPhysicalWeylCurve hl hε (hprofiles n) hz hK y₀
      hm hH hθ hHp hell hExt i j (fun t ↦ hT t i j)
  exact integral_physical_gap_neighboring_squares_le_of_weyl_blocks hw hB hab.le hh hδ ht i
    (fun y hy ↦ (lt_irrefl a) (hstart (a, y) hy))
    (fun y hy ↦ (lt_irrefl b) (hb (b, y) hy)) p₁ p₂ hp₁ hp₂
    _ AstarQz Bz BQz uz p Q Qfast Qslow C Sroot (hreg hQ)
    (fun i j ↦ (hreg hC i j).1.continuous) (fun i j ↦ (hreg hS i j).1.continuous)
    (fun t _ ↦ hdu t) hQd hA hD hp

end NLW
