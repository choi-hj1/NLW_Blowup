module

public import NLW.Angular.ForcedLineEquation
public import NLW.Angular.ForcedWithin

import NLW.Angular.WithinIntegration
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The forced Burgers line equation on the closed profile domain -/

public section

open Set Filter MeasureTheory
open scoped ContDiff Topology Interval

namespace NLW

/-- The damped integral solves its scalar equation with a within derivative at
every time from the initial slice onward. -/
theorem hasDerivWithinAt_dampedIntegral_Ici {b κ₀ κ : ℝ} {g : ℝ → ℝ}
    (hκ : κ₀ ≤ κ) (hg : ContinuousOn g (Ici κ₀)) :
    HasDerivWithinAt (dampedIntegral b κ₀ g)
      (g κ - b * dampedIntegral b κ₀ g κ) (Ici κ₀) κ := by
  let gExt (s : ℝ) := g (max κ₀ s)
  have hgExt : Continuous gExt := continuousOn_univ.mp <|
    hg.comp (continuous_const.max continuous_id).continuousOn
      (fun s _ ↦ le_max_left κ₀ s)
  have heq : EqOn (dampedIntegral b κ₀ g) (dampedIntegral b κ₀ gExt) (Ici κ₀) := by
    intro s hs
    unfold dampedIntegral
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hs] at ht
    simp only [gExt, max_eq_right ht.1]
  have h := (hasDerivAt_dampedIntegral b κ₀ hgExt κ).hasDerivWithinAt.congr_of_mem heq hκ
  rwa [← heq hκ, show gExt κ = g κ from congrArg g (max_eq_right hκ)] at h

/-- The integrating factor solves the characteristic equation on the closed time
half-line when the forcing is continuous on the corresponding profile domain. -/
theorem hasDerivWithinAt_forcedBurgCharacteristic {b n κ₀ κ : ℝ} {v y₀ : ℝ × ℝ}
    {a : ℝ × ℝ → ℝ} {F : ℝ × (ℝ × ℝ) × ℝ → ℝ}
    (hb : 0 < b) (hκ : κ₀ ≤ κ) (hnc : |n * a y₀ * burgIntegral b κ| < 1)
    (hF : ContinuousOn F (Ici κ₀ ×ˢ univ)) (θ₀ : ℝ) :
    let p := burgCharacteristic b n (a y₀) v y₀ θ₀ κ
    let qθ := deriv (fun t ↦ burgWave b n v a (p.1, p.2.1, t)) p.2.2
    let U := forcedBurgCharacteristic b n (a y₀) κ₀ v y₀ θ₀ F
    HasDerivWithinAt U (F p - (b + n * b ^ 2 * κ ^ 2 * qθ) * U κ) (Ici κ₀) κ := by
  intro p qθ U
  let J := burgJacobian b n (a y₀) θ₀
  let path := burgCharacteristic b n (a y₀) v y₀ θ₀
  let g (s : ℝ) := J s * F (path s)
  let V := dampedIntegral b κ₀ g
  have hI := continuous_burgIntegral b
  have hpath : Continuous path := by unfold path burgCharacteristic; fun_prop
  have hJc : Continuous J := by unfold J burgJacobian; fun_prop
  have hg : ContinuousOn g (Ici κ₀) :=
    hJc.continuousOn.mul (hF.comp hpath.continuousOn (fun _ hs ↦ ⟨hs, mem_univ _⟩))
  have hJ : HasDerivAt J (n * b ^ 2 * κ ^ 2 * qθ * J κ) κ :=
    hasDerivAt_burgJacobian (v := v) hb hnc θ₀
  have hJ₀ : J κ ≠ 0 := (burgJacobian_pos hnc θ₀).ne'
  refine (((hasDerivWithinAt_dampedIntegral_Ici (b := b) hκ hg).fun_div
    hJ.hasDerivWithinAt hJ₀).congr_deriv ?_)
  change ((J κ * F p - b * V κ) * J κ - V κ * (n * b ^ 2 * κ ^ 2 * qθ * J κ)) / (J κ) ^ 2 =
    F p - (b + n * b ^ 2 * κ ^ 2 * qθ) * (V κ / J κ)
  field_simp [hJ₀]
  ring

/-- The Eulerian characteristic equation holds with a within derivative on the
closed profile domain, including at the zero-data time. -/
theorem fderivWithin_forcedBurgWave_characteristic {b n κ₀ : ℝ} {v : ℝ × ℝ}
    {a : ℝ × ℝ → ℝ} {F : ℝ × (ℝ × ℝ) × ℝ → ℝ} {p : ℝ × (ℝ × ℝ) × ℝ}
    (hb : 0 < b) (ha : ContDiff ℝ ∞ a)
    (hF : ContDiffOn ℝ ∞ F (Ici κ₀ ×ˢ univ))
    (hsmall : ∀ κ ∈ Ici κ₀, ∀ y₀, |n * a y₀ * burgIntegral b κ| < 1)
    (hp : κ₀ ≤ p.1) :
    let Q := forcedBurgWave b n κ₀ v a F
    let qθ := deriv (fun t ↦ burgWave b n v a (p.1, p.2.1, t)) p.2.2
    fderivWithin ℝ Q (Ici κ₀ ×ˢ univ) p
      (1, v, n * b ^ 2 * p.1 ^ 2 * burgWave b n v a p) =
        F p - (b + n * b ^ 2 * p.1 ^ 2 * qθ) * Q p := by
  intro Q qθ
  let z := burgCharacteristicLabel b n v a p
  let path := burgCharacteristic b n (a z.1) v z.1 z.2
  let U := forcedBurgCharacteristic b n (a z.1) κ₀ v z.1 z.2 F
  have hpath : path p.1 = p := burgCharacteristic_burgCharacteristicLabel b n v a p
  have hnc := hsmall p.1 hp z.1
  have hcurve : HasDerivAt path (1, v, n * b ^ 2 * p.1 ^ 2 * burgWave b n v a p) p.1 := by
    have h := hasDerivAt_burgCharacteristic (v := v) hb hnc z.2
    change HasDerivAt path (1, v, n * b ^ 2 * p.1 ^ 2 * burgWave b n v a (path p.1))
      p.1 at h
    rwa [hpath] at h
  have heq : EqOn (fun s ↦ Q (path s)) U (Ici κ₀) :=
    fun s hs ↦ forcedBurgWave_burgCharacteristic (hsmall s hs z.1) F z.2
  have hvalue : U p.1 = Q p := (heq hp).symm.trans (congrArg Q hpath)
  have hforced := (hasDerivWithinAt_forcedBurgCharacteristic hb hp hnc
    hF.continuousOn z.2).congr_of_mem heq hp
  change HasDerivWithinAt (fun s ↦ Q (path s))
    (F (path p.1) - (b + n * b ^ 2 * p.1 ^ 2 *
      deriv (fun t ↦ burgWave b n v a ((path p.1).1, (path p.1).2.1, t)) (path p.1).2.2) * U p.1)
    (Ici κ₀) p.1 at hforced
  rw [hpath, hvalue] at hforced
  have hQ := (contDiffOn_forcedBurgWave (v := v) (convex_Ici κ₀) (uniqueDiffOn_Ici κ₀) le_rfl
    ha hF hsmall).differentiableOn (by simp) p ⟨hp, mem_univ _⟩
  have hcomp := hQ.hasFDerivWithinAt.comp_hasDerivWithinAt_of_eq p.1
    hcurve.hasDerivWithinAt (fun _ hs ↦ ⟨hs, mem_univ _⟩) hpath.symm
  exact (hcomp.derivWithin (uniqueDiffOn_Ici κ₀ p.1 hp)).symm.trans
    (hforced.derivWithin (uniqueDiffOn_Ici κ₀ p.1 hp))

private theorem forcedBurgWave_cover_transport_within
    {b n κ₀ κ φ : ℝ} {v y : ℝ × ℝ} {a : ℝ × ℝ → ℝ}
    {F : ℝ × (ℝ × ℝ) × ℝ → ℝ} (hb : 0 < b)
    (ha : ContDiff ℝ ∞ a) (hF : ContDiffOn ℝ ∞ F (Ici κ₀ ×ˢ univ))
    (hκ : κ₀ ≤ κ)
    (hsmall : ∀ s ∈ Ici κ₀, ∀ y₀, |n * a y₀ * burgIntegral b s| < 1)
    {p : WaveLattice} {M d : ℕ} (hs : (M : ℝ) * (quadValue p.2 / d) = n * b)
    (θ : ℝ) :
    let Q := forcedBurgWave b n κ₀ v a F
    let q := burgWave b n v a
    let S := fun t : ℝ ↦ (κ, y, (M : ℝ) * t + φ)
    fderivWithin ℝ (fun x : ProfilePoint ↦ (Q (x.1, x.2, (S θ).2.2) : ℂ))
      (profileDomain κ₀) (κ, y) (1, v) +
      ((b : ℂ) * (Q (S θ) : ℂ) + (↑(-b * κ ^ 2) : ℂ) *
        ((↑(-(quadValue p.2 / d)) : ℂ) *
          deriv (fun t ↦ (q (S t) : ℂ) * (Q (S t) : ℂ)) θ)) = (F (S θ) : ℂ) := by
  intro Q q S
  let z := (S θ).2.2
  let X := S θ
  let D : Set (ℝ × (ℝ × ℝ) × ℝ) := Ici κ₀ ×ˢ univ
  let L := fderivWithin ℝ Q D X
  let c := n * b ^ 2 * κ ^ 2 * q X
  have hnc := hsmall κ hκ (y - (κ - 1) • v)
  have hQ : HasFDerivWithinAt Q L D X :=
    ((contDiffOn_forcedBurgWave (v := v) (convex_Ici κ₀) (uniqueDiffOn_Ici κ₀) le_rfl
      ha hF hsmall).differentiableOn (by simp) X ⟨hκ, mem_univ _⟩).hasFDerivWithinAt
  have hq : DifferentiableAt ℝ q X :=
    (contDiffAt_burgWave (p := X) ha hnc).differentiableAt (by simp)
  have hplane : HasFDerivAt (fun x : ℝ × (ℝ × ℝ) ↦ (x.1, x.2, z))
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).prod
          (0 : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ))) (κ, y) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const z (κ, y)))
  have hslow : fderivWithin ℝ (fun x : ProfilePoint ↦ (Q (x.1, x.2, z) : ℂ))
      (profileDomain κ₀) (κ, y) (1, v) = (L (1, v, 0) : ℂ) := by
    have h := hQ.comp (κ, y) hplane.hasFDerivWithinAt
      (fun (x : ProfilePoint) (hx : x ∈ profileDomain κ₀) ↦
        show (x.1, x.2, z) ∈ D from ⟨hx.1, mem_univ _⟩)
    have hd := (Complex.ofRealCLM.hasFDerivAt.comp_hasFDerivWithinAt (κ, y) h).fderivWithin
      (uniqueDiffOn_profile_domain κ₀ (κ, y) ⟨hκ, mem_univ y⟩)
    exact DFunLike.congr_fun hd (1, v)
  have hangle : HasDerivAt (fun t : ℝ ↦ (κ, y, t)) (0, 0, 1) z :=
    (hasDerivAt_const z κ).prodMk ((hasDerivAt_const z y).prodMk (hasDerivAt_id' z))
  have hqangle := hq.hasFDerivAt.comp_hasDerivAt z hangle
  have hcurve : HasDerivAt S (0, 0, (M : ℝ)) θ := by
    have hz : HasDerivAt (fun t : ℝ ↦ (M : ℝ) * t + φ) (M : ℝ) θ := by
      simpa only [mul_one] using (((hasDerivAt_id' θ).const_mul (M : ℝ)).add_const φ)
    exact (hasDerivAt_const θ κ).prodMk ((hasDerivAt_const θ y).prodMk hz)
  have hscale : ((0, 0, (M : ℝ)) : ℝ × (ℝ × ℝ) × ℝ) =
      (M : ℝ) • ((0, 0, 1) : ℝ × (ℝ × ℝ) × ℝ) := by simp
  have hqcurve := hq.hasFDerivAt.comp_hasDerivAt θ hcurve
  have hQcurve := hQ.comp_hasDerivAt θ hcurve (Eventually.of_forall fun t ↦
    show S t ∈ D from ⟨hκ, mem_univ _⟩)
  rw [hscale, map_smul] at hqcurve hQcurve
  have hprod := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (hqcurve.mul hQcurve)
  have hprod' : deriv (fun t ↦ (q (S t) : ℂ) * (Q (S t) : ℂ)) θ =
      (↑((M : ℝ) * fderiv ℝ q X (0, 0, 1) * Q X + q X * ((M : ℝ) * L (0, 0, 1))) : ℂ) := by
    have hcast : (fun t ↦ (q (S t) : ℂ) * (Q (S t) : ℂ)) =
        (fun t ↦ ((q (S t) * Q (S t) : ℝ) : ℂ)) :=
      funext fun t ↦ (Complex.ofReal_mul _ _).symm
    rw [hcast]
    exact hprod.deriv
  have hsplit : ((1, v, c) : ℝ × (ℝ × ℝ) × ℝ) =
      (1, v, 0) + c • ((0, 0, 1) : ℝ × (ℝ × ℝ) × ℝ) := by simp
  have heq : L (1, v, c) = F X - (b + n * b ^ 2 * κ ^ 2 *
      deriv (fun t ↦ q (κ, y, t)) z) * Q X :=
    fderivWithin_forcedBurgWave_characteristic hb ha hF hsmall hκ
  have hqder : deriv (fun t ↦ q (κ, y, t)) z = fderiv ℝ q X (0, 0, 1) := hqangle.deriv
  rw [hsplit, map_add, map_smul, hqder] at heq
  have halg : L (1, v, 0) + (b * Q X +
      (-b * κ ^ 2) * (-(quadValue p.2 / d) *
        ((M : ℝ) * fderiv ℝ q X (0, 0, 1) * Q X + q X * ((M : ℝ) * L (0, 0, 1))))) =
      F X := by
    calc
      _ = L (1, v, 0) + c * L (0, 0, 1) +
          (b + n * b ^ 2 * κ ^ 2 * fderiv ℝ q X (0, 0, 1)) * Q X := by
        have hh : (-b * κ ^ 2) * -(quadValue p.2 / d) * (M : ℝ) = n * b ^ 2 * κ ^ 2 := by
          calc
            _ = (M : ℝ) * (quadValue p.2 / d) * b * κ ^ 2 := by ring
            _ = _ := by rw [hs]; ring
        unfold c
        linear_combination (fderiv ℝ q X (0, 0, 1) * Q X + q X * L (0, 0, 1)) * hh
      _ = _ := by
        change L (1, v, 0) + c • L (0, 0, 1) + _ = _
        rw [heq, sub_add_cancel]
  rw [hslow, hprod']
  exact_mod_cast halg

private theorem continuousOn_fderivWithin_slow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Set E} (hu : UniqueDiffOn ℝ u) {f : E → ℝ → ℂ}
    (hf : ContDiffOn ℝ 1 f.uncurry (u ×ˢ univ)) :
    ContinuousOn (fun x : E × ℝ ↦ fderivWithin ℝ (fun y ↦ f y x.2) u x.1)
      (u ×ˢ univ) := by
  let ι : E →L[ℝ] E × ℝ := (ContinuousLinearMap.id ℝ E).prod 0
  have hD := (hf.fderivWithin (hu.prod uniqueDiffOn_univ) (m := 0) (by simp)).continuousOn
  refine (hD.clm_comp (continuousOn_const (c := ι))).congr ?_
  intro x hx
  have hj : HasFDerivWithinAt (fun y : E ↦ (y, x.2)) ι u x.1 :=
    (hasFDerivAt_id x.1).prodMk (hasFDerivAt_const x.2 x.1) |>.hasFDerivWithinAt
  exact (((hf.differentiableOn_one x hx).hasFDerivWithinAt).comp x.1 hj
    (fun y hy ↦ show (y, x.2) ∈ u ×ˢ (univ : Set ℝ) from ⟨hy, mem_univ _⟩)).fderivWithin
    (hu x.1 hx.1)

/-- Within a convex slow domain, the directional derivative of a Fourier
coefficient is the coefficient of the within directional derivative. -/
theorem fderivWithin_line_wave_coefficients_slow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Set E} (hc : Convex ℝ u) (hu : UniqueDiffOn ℝ u) {x : E} (hx : x ∈ u)
    {f : E → ℝ → ℂ} (hf : ContDiffOn ℝ 1 f.uncurry (u ×ˢ univ))
    {p : WaveLattice} (hp : p.1 ≠ 0) (w : E) (r : WaveLattice) :
    fderivWithin ℝ (fun y ↦ lineWaveCoefficients p (f y) r) u x w =
      lineWaveCoefficients p (fun θ ↦ fderivWithin ℝ (fun y ↦ f y θ) u x w) r := by
  by_cases hr : r ∈ range (fun k : ℤ ↦ k • p)
  · obtain ⟨k, rfl⟩ := hr
    let T : ℝ := 2 * Real.pi
    let χ (θ : ℝ) : ℂ := AddCircle.fourier (-k) (θ : AddCircle (T - 0))
    let G (y : E) (t : ℝ) := χ (T * t) • f y (T * t)
    let D (y : E) (t : ℝ) := χ (T * t) • fderivWithin ℝ (fun z ↦ f z (T * t)) u y
    have hχ : Continuous χ := (AddCircle.fourier (-k)).continuous.comp continuous_quotient_mk'
    have hscale : Continuous (fun z : E × ℝ ↦ (z.1, T * z.2)) := by fun_prop
    have hmap : MapsTo (fun z : E × ℝ ↦ (z.1, T * z.2)) (u ×ˢ Icc 0 1) (u ×ˢ univ) :=
      fun _ hz ↦ ⟨hz.1, mem_univ _⟩
    have hχs : Continuous (fun z : E × ℝ ↦ χ (T * z.2)) :=
      hχ.comp (continuous_const.mul continuous_snd)
    have hG : ContinuousOn G.uncurry (u ×ˢ Icc 0 1) :=
      hχs.continuousOn.smul (hf.continuousOn.comp hscale.continuousOn hmap)
    have hD : ContinuousOn D.uncurry (u ×ˢ Icc 0 1) :=
      hχs.continuousOn.smul ((continuousOn_fderivWithin_slow hu hf).comp hscale.continuousOn hmap)
    have hslice (y : E) (hy : y ∈ u) (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) :
        HasFDerivWithinAt (G · t) (D y t) u y := by
      have hj : Differentiable ℝ (fun z : E ↦ (z, T * t)) := by fun_prop
      have hz := (hf.differentiableOn_one.comp hj.differentiableOn
        (fun _ hz ↦ ⟨hz, mem_univ _⟩) y hy).hasFDerivWithinAt
      exact hz.const_smul (χ (T * t))
    have hder := (hasFDerivWithinAt_unit_intervalIntegral hc hG hD hslice hx).fderivWithin (hu x hx)
    have hDi : IntervalIntegrable (D x) volume 0 1 :=
      (hD.uncurry_left x hx).intervalIntegrable_of_Icc zero_le_one
    have hcoeff (g : ℝ → ℂ) :
        AddCircle.fourierCoeffOn Real.two_pi_pos g k =
          ∫ t in (0 : ℝ)..1, χ (T * t) • g (T * t) := by
      rw [AddCircle.fourierCoeffOn_eq_integral]
      change _ = ∫ t in (0 : ℝ)..1, (fun θ ↦ χ θ • g θ) (T * t)
      simpa only [T, χ, mul_zero, mul_one, sub_zero, one_div] using
        (intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) (c := T)
          (fun θ ↦ χ θ • g θ) Real.two_pi_pos.ne').symm
    simp_rw [line_wave_coefficients_apply_zsmul hp, hcoeff]
    change (fderivWithin ℝ (fun y ↦ ∫ t in (0 : ℝ)..1, G y t) u x) w = _
    rw [hder, ContinuousLinearMap.intervalIntegral_apply hDi]
    rfl
  · simp only [lineWaveCoefficients, line_embedding_apply_of_not_mem_range _ hr,
      fderivWithin_const_apply]
    rfl

private theorem line_wave_coefficients_add {p : WaveLattice} (hp : p.1 ≠ 0)
    {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (r : WaveLattice) :
    lineWaveCoefficients p (fun θ ↦ f θ + g θ) r =
      lineWaveCoefficients p f r + lineWaveCoefficients p g r := by
  by_cases hr : r ∈ range (fun k : ℤ ↦ k • p)
  · obtain ⟨k, rfl⟩ := hr
    let χ (θ : ℝ) : ℂ := AddCircle.fourier (-k) (θ : AddCircle (2 * Real.pi - 0))
    have hχ : Continuous χ := (AddCircle.fourier (-k)).continuous.comp continuous_quotient_mk'
    simp only [line_wave_coefficients_apply_zsmul hp, AddCircle.fourierCoeffOn_eq_integral]
    change (1 / (2 * Real.pi - 0)) • (∫ θ in (0 : ℝ)..(2 * Real.pi), χ θ • (f θ + g θ)) = _
    simp only [smul_add]
    have hf' : Continuous (fun θ ↦ χ θ • f θ) := hχ.smul hf
    have hg' : Continuous (fun θ ↦ χ θ • g θ) := hχ.smul hg
    rw [intervalIntegral.integral_add
      (hf'.intervalIntegrable 0 (2 * Real.pi)) (hg'.intervalIntegrable 0 (2 * Real.pi)), smul_add]
  · simp only [lineWaveCoefficients, line_embedding_apply_of_not_mem_range _ hr, add_zero]

private theorem line_wave_coefficients_const_mul {p : WaveLattice} (hp : p.1 ≠ 0)
    (c : ℂ) (f : ℝ → ℂ) (r : WaveLattice) :
    lineWaveCoefficients p (fun θ ↦ c * f θ) r = c * lineWaveCoefficients p f r := by
  by_cases hr : r ∈ range (fun k : ℤ ↦ k • p)
  · obtain ⟨k, rfl⟩ := hr
    simp only [line_wave_coefficients_apply_zsmul hp, AddCircle.fourierCoeffOn_const_mul]
  · simp only [lineWaveCoefficients, line_embedding_apply_of_not_mem_range _ hr, mul_zero]

/-- The Fourier transform of a conservative linearized Burgers equation on a
covering circle, with slow differentiation within a convex domain. The incident
profile is carried by `M • p`, and the transported profile and source by `p`. -/
theorem line_wave_coefficients_transport_within
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Set E} (hc : Convex ℝ u) (hu : UniqueDiffOn ℝ u) {x : E} (hx : x ∈ u) (w : E)
    {p : WaveLattice} (hp : p.1 ≠ 0) {M : ℕ} (hM : 0 < M) (d : ℕ)
    {q S : ℝ → ℂ} {U : E → ℝ → ℂ}
    (hq : ContDiff ℝ ∞ q) (hqp : Function.Periodic q (2 * Real.pi))
    (hU : ContDiffOn ℝ 1 U.uncurry (u ×ˢ univ))
    (hUs : ContDiff ℝ ∞ (U x)) (hUp : Function.Periodic (U x) (2 * Real.pi))
    (b c : ℂ)
    (heq : ∀ θ, fderivWithin ℝ (fun y ↦ U y θ) u x w +
      (b * U x θ + c * ((↑(-(quadValue p.2 / (d : ℝ))) : ℂ) *
        deriv (fun t ↦ q ((M : ℝ) * t) * U x t) θ)) = S θ)
    (r : WaveLattice) :
    fderivWithin ℝ (fun y ↦ lineWaveCoefficients p (U y) r) u x w +
      (b * lineWaveCoefficients p (U x) r +
        c * latticeAxialDerivative d
          (latticeConv (lineWaveCoefficients (M • p) q) (lineWaveCoefficients p (U x))) r) =
    lineWaveCoefficients p S r := by
  let D (θ : ℝ) := fderivWithin ℝ (fun y ↦ U y θ) u x w
  let A (θ : ℝ) := (↑(-(quadValue p.2 / (d : ℝ))) : ℂ) *
    deriv (fun t ↦ q ((M : ℝ) * t) * U x t) θ
  have hD : Continuous D := by
    apply continuousOn_univ.mp
    exact ((continuousOn_fderivWithin_slow hu hU).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun θ _ ↦ ⟨hx, mem_univ θ⟩)).clm_apply continuousOn_const
  have hprod : ContDiff ℝ 1 (fun t ↦ q ((M : ℝ) * t) * U x t) :=
    ((hq.comp (contDiff_const.mul contDiff_id)).mul hUs).of_le (by simp)
  have hA : Continuous A := continuous_const.mul (hprod.continuous_deriv le_rfl)
  have hS : S = fun θ ↦ D θ + (b * U x θ + c * A θ) := funext fun θ ↦ (heq θ).symm
  rw [fderivWithin_line_wave_coefficients_slow hc hu hx hU hp,
    lattice_axial_derivative_conv_line_wave_coefficients_nsmul_left hp hM d hqp hUp hq hUs, hS]
  change lineWaveCoefficients p D r + (b * lineWaveCoefficients p (U x) r +
    c * lineWaveCoefficients p A r) = _
  have hbU : Continuous (fun θ ↦ b * U x θ) := continuous_const.mul hUs.continuous
  have hcA : Continuous (fun θ ↦ c * A θ) := continuous_const.mul hA
  rw [line_wave_coefficients_add hp hD (show Continuous (fun θ ↦ b * U x θ + c * A θ)
      from hbU.add hcA), line_wave_coefficients_add hp hbU hcA,
    line_wave_coefficients_const_mul hp b (U x), line_wave_coefficients_const_mul hp c A]

private theorem contDiffOn_covered_forcedBurgWave
    {b n κ₀ φ : ℝ} {v : ℝ × ℝ} {a : ℝ × ℝ → ℝ}
    {F : ℝ × (ℝ × ℝ) × ℝ → ℝ} {M : ℕ}
    (ha : ContDiff ℝ ∞ a) (hF : ContDiffOn ℝ ∞ F (Ici κ₀ ×ˢ univ))
    (hsmall : ∀ s ∈ Ici κ₀, ∀ y₀, |n * a y₀ * burgIntegral b s| < 1) :
    ContDiffOn ℝ ∞
      (fun t : ProfilePoint × ℝ ↦
        (forcedBurgWave b n κ₀ v a F (t.1.1, t.1.2, (M : ℝ) * t.2 + φ) : ℂ))
      (profileDomain κ₀ ×ˢ univ) := by
  let reparam (t : ProfilePoint × ℝ) : ℝ × (ℝ × ℝ) × ℝ :=
    (t.1.1, t.1.2, (M : ℝ) * t.2 + φ)
  have hQ := contDiffOn_forcedBurgWave (v := v) (convex_Ici κ₀) (uniqueDiffOn_Ici κ₀)
    le_rfl ha hF hsmall
  have hd : ContDiff ℝ ∞ reparam := by unfold reparam; fun_prop
  have hm : MapsTo reparam (profileDomain κ₀ ×ˢ univ) (Ici κ₀ ×ˢ univ) :=
    fun _ h ↦ ⟨h.1.1, mem_univ _⟩
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn (hQ.comp hd.contDiffOn hm)

private theorem contDiff_angle_slice {u : Set ProfilePoint} {x : ProfilePoint}
    {f : ProfilePoint → ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f.uncurry (u ×ˢ univ)) (hx : x ∈ u) :
    ContDiff ℝ ∞ (f x) := by
  let slice (θ : ℝ) : ProfilePoint × ℝ := (x, θ)
  have hd : ContDiff ℝ ∞ slice := contDiff_const.prodMk contDiff_id
  have hm : MapsTo slice univ (u ×ˢ univ) := fun _ _ ↦ ⟨hx, mem_univ _⟩
  exact contDiffOn_univ.mp (hf.comp hd.contDiffOn hm)

/-- The forced characteristic solution satisfies the normalized lattice equation
at every mode on the closed profile domain, including the initial slice. -/
theorem forced_burg_wave_lattice_equation_within
    {b n κ₀ κ φ : ℝ} {v y : ℝ × ℝ} {a : ℝ × ℝ → ℝ}
    {F : ℝ × (ℝ × ℝ) × ℝ → ℝ} {p : WaveLattice} {M d : ℕ}
    (hp : p.1 ≠ 0) (hM : 0 < M) (hb : 0 < b)
    (hs : quadValue (M • p).2 / (d : ℝ) = n * b)
    (ha : ContDiff ℝ ∞ a) (hF : ContDiffOn ℝ ∞ F (Ici κ₀ ×ˢ univ))
    (hFp : ∀ s ∈ Ici κ₀, ∀ z,
      Function.Periodic (fun θ ↦ F (s, z, θ)) (2 * Real.pi * (M : ℝ)))
    (hκ : κ₀ ≤ κ)
    (hsmall : ∀ s ∈ Ici κ₀, ∀ y₀, |n * a y₀ * burgIntegral b s| < 1)
    (r : WaveLattice) :
    let U := coveredLineCoefficients p M φ (forcedBurgWave b n κ₀ v a F)
    let q := lineWaveCoefficients (M • p) (fun θ ↦ (burgWave b n v a (κ, y, θ + φ) : ℂ))
    fderivWithin ℝ (fun x ↦ U x r) (profileDomain κ₀) (κ, y) (1, v) +
      ((b : ℂ) * U (κ, y) r + (↑(-b * κ ^ 2) : ℂ) *
        latticeAxialDerivative d (latticeConv q (U (κ, y))) r) =
      coveredLineCoefficients p M φ F (κ, y) r := by
  intro U q
  let Q := forcedBurgWave b n κ₀ v a F
  let W := burgWave b n v a
  let P (x : ProfilePoint) (θ : ℝ) := (Q (x.1, x.2, (M : ℝ) * θ + φ) : ℂ)
  let I (θ : ℝ) := (W (κ, y, θ + φ) : ℂ)
  have hnc := hsmall κ hκ (y - (κ - 1) • v)
  have hP : ContDiffOn ℝ ∞ P.uncurry (profileDomain κ₀ ×ˢ univ) :=
    contDiffOn_covered_forcedBurgWave (v := v) (M := M) (φ := φ) ha hF hsmall
  have hx : (κ, y) ∈ profileDomain κ₀ := ⟨hκ, mem_univ _⟩
  have hPs : ContDiff ℝ ∞ (P (κ, y)) := contDiff_angle_slice hP hx
  have hIs : ContDiff ℝ ∞ I := by
    apply contDiff_iff_contDiffAt.mpr
    intro θ
    have hmap : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (κ, y, t + φ)) θ := by fun_prop
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp θ
      ((contDiffAt_burgWave ha hnc).comp θ hmap)
  have hIp : Function.Periodic I (2 * Real.pi) := by
    intro θ
    change (W (κ, y, θ + 2 * Real.pi + φ) : ℂ) = _
    rw [add_right_comm θ (2 * Real.pi) φ]
    exact congrArg Complex.ofReal (periodic_burgWave hnc (θ + φ))
  have hQp : Function.Periodic (fun θ ↦ Q (κ, y, θ)) (2 * Real.pi * (M : ℝ)) := by
    simpa only [Int.cast_natCast] using
      (periodic_forcedBurgWave_of_Icc (m := (M : ℤ)) hκ hnc
        (fun s hs z ↦ by simpa only [Int.cast_natCast] using hFp s hs.1 z))
  have hPp : Function.Periodic (P (κ, y)) (2 * Real.pi) := by
    intro θ
    have hangle : (M : ℝ) * (θ + 2 * Real.pi) + φ =
        (M : ℝ) * θ + φ + 2 * Real.pi * (M : ℝ) := by ring
    exact congrArg Complex.ofReal (congrArg (fun t ↦ Q (κ, y, t)) hangle |>.trans (hQp _))
  have hs' : (M : ℝ) * (quadValue p.2 / d) = n * b := by
    rw [← natCast_zsmul] at hs
    change quadValue ((M : ℤ) • p.2) / (d : ℝ) = n * b at hs
    simpa only [quad_value_zsmul, Int.cast_natCast, mul_div_assoc] using hs
  exact line_wave_coefficients_transport_within ((convex_Ici κ₀).prod convex_univ)
    (uniqueDiffOn_profile_domain κ₀) hx (1, v) hp hM d hIs hIp (hP.of_le (by simp))
    hPs hPp (b : ℂ) (↑(-b * κ ^ 2) : ℂ)
    (forcedBurgWave_cover_transport_within hb ha hF hκ hsmall hs') r

/-- Before multiplication by the normalizing factor `-b`, the projected
transport equation has coupling `κ ^ 2` times the fast radial derivative. -/
theorem forced_burg_wave_projected_lattice_equation_within
    {b n κ₀ κ φ : ℝ} {v y : ℝ × ℝ} {a : ℝ × ℝ → ℝ}
    {F : ℝ × (ℝ × ℝ) × ℝ → ℝ} {p : WaveLattice} {M d : ℕ}
    (hp : p.1 ≠ 0) (hM : 0 < M) (hb : 0 < b)
    (hs : quadValue (M • p).2 / (d : ℝ) = n * b)
    (ha : ContDiff ℝ ∞ a) (hF : ContDiffOn ℝ ∞ F (Ici κ₀ ×ˢ univ))
    (hFp : ∀ s ∈ Ici κ₀, ∀ z,
      Function.Periodic (fun θ ↦ F (s, z, θ)) (2 * Real.pi * (M : ℝ)))
    (hκ : κ₀ ≤ κ)
    (hsmall : ∀ s ∈ Ici κ₀, ∀ y₀, |n * a y₀ * burgIntegral b s| < 1)
    (r : WaveLattice) :
    let U := coveredLineCoefficients p M φ (forcedBurgWave b n κ₀ v a F)
    let q := lineWaveCoefficients (M • p) (fun θ ↦ (burgWave b n v a (κ, y, θ + φ) : ℂ))
    (-(b : ℂ)⁻¹) * fderivWithin ℝ (fun x ↦ U x r) (profileDomain κ₀) (κ, y) (1, v) -
      U (κ, y) r + (κ : ℂ) ^ 2 * latticeAxialDerivative d (latticeConv q (U (κ, y))) r =
      (-(b : ℂ)⁻¹) * coveredLineCoefficients p M φ F (κ, y) r := by
  intro U q
  have hb₀ : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have heq : fderivWithin ℝ (fun x ↦ U x r) (profileDomain κ₀) (κ, y) (1, v) +
      ((b : ℂ) * U (κ, y) r + (↑(-b * κ ^ 2) : ℂ) *
        latticeAxialDerivative d (latticeConv q (U (κ, y))) r) =
      coveredLineCoefficients p M φ F (κ, y) r :=
    forced_burg_wave_lattice_equation_within hp hM hb hs ha hF hFp hκ hsmall r
  push_cast at heq
  field_simp [hb₀]
  linear_combination -heq

/-- At the initial slice the covered solution has zero data at all modes,
and its within transport derivative equals the covered forcing coefficient. -/
theorem forced_burg_wave_lattice_initial_within
    {b n κ₀ φ : ℝ} {v y : ℝ × ℝ} {a : ℝ × ℝ → ℝ}
    {F : ℝ × (ℝ × ℝ) × ℝ → ℝ} {p : WaveLattice} {M d : ℕ}
    (hp : p.1 ≠ 0) (hM : 0 < M) (hb : 0 < b)
    (hs : quadValue (M • p).2 / (d : ℝ) = n * b)
    (ha : ContDiff ℝ ∞ a) (hF : ContDiffOn ℝ ∞ F (Ici κ₀ ×ˢ univ))
    (hFp : ∀ s ∈ Ici κ₀, ∀ z,
      Function.Periodic (fun θ ↦ F (s, z, θ)) (2 * Real.pi * (M : ℝ)))
    (hsmall : ∀ s ∈ Ici κ₀, ∀ y₀, |n * a y₀ * burgIntegral b s| < 1) :
    let U := coveredLineCoefficients p M φ (forcedBurgWave b n κ₀ v a F)
    U (κ₀, y) = 0 ∧ ∀ r : WaveLattice,
      fderivWithin ℝ (fun x ↦ U x r) (profileDomain κ₀) (κ₀, y) (1, v) =
        coveredLineCoefficients p M φ F (κ₀, y) r := by
  intro U
  have hzero : U (κ₀, y) = 0 :=
    covered_line_coefficients_forcedBurgWave_initial p M φ b n κ₀ v y a F
  refine ⟨hzero, fun r ↦ ?_⟩
  let q := lineWaveCoefficients (M • p) (fun θ ↦ (burgWave b n v a (κ₀, y, θ + φ) : ℂ))
  have heq : fderivWithin ℝ (fun x ↦ U x r) (profileDomain κ₀) (κ₀, y) (1, v) +
      ((b : ℂ) * U (κ₀, y) r + (↑(-b * κ₀ ^ 2) : ℂ) *
        latticeAxialDerivative d (latticeConv q (U (κ₀, y))) r) =
      coveredLineCoefficients p M φ F (κ₀, y) r :=
    forced_burg_wave_lattice_equation_within hp hM hb hs ha hF hFp le_rfl hsmall r
  simpa only [hzero, latticeAxialDerivative, lattice_conv_zero_right, Pi.zero_apply,
    mul_zero, add_zero] using heq

/-- The projected equation within the profile domain, expressed using the
phase-shifted coefficients and radial frequency of an incident label. -/
theorem IncidentLabels.forced_burg_wave_projected_lattice_equation_within
    {N Λ M : ℕ} (labels : IncidentLabels N Λ) (hN : 0 < N) (hΛ : 0 < Λ)
    (i : AngularIndex N) {p : WaveLattice} (hp : p.1 ≠ 0) (hM : 0 < M)
    (hcover : labels.q i = M • p)
    {κ₀ κ φ : ℝ} {y : ℝ × ℝ} {lam : ℝ × ℝ → ℝ} (hlam : ContDiff ℝ ∞ lam)
    {F : ℝ × (ℝ × ℝ) × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F (Ici κ₀ ×ˢ univ))
    (hFp : ∀ s ∈ Ici κ₀, ∀ z,
      Function.Periodic (fun θ ↦ F (s, z, θ)) (2 * Real.pi * (M : ℝ)))
    (hκ : κ₀ ≤ κ)
    (hsmall : ∀ s ∈ Ici κ₀, ∀ y₀,
      |angularTemporal N i * incidentAmplitude N Λ lam y₀ *
        burgIntegral (angularDamping N Λ i) s| < 1)
    (r : WaveLattice) :
    let b := angularDamping N Λ i
    let n := angularTemporal N i
    let v := incidentVelocity N Λ i
    let U := coveredLineCoefficients p M φ
      (forcedBurgWave b n κ₀ v (incidentAmplitude N Λ lam) F)
    let q := incidentLineCoefficients labels i (incidentWave N Λ lam i) κ y φ
    (-(b : ℂ)⁻¹) * fderivWithin ℝ (fun x ↦ U x r) (profileDomain κ₀) (κ, y) (1, v) -
      U (κ, y) r +
      (κ : ℂ) ^ 2 * latticeAxialDerivative labels.d (latticeConv q (U (κ, y))) r =
      (-(b : ℂ)⁻¹) * coveredLineCoefficients p M φ F (κ, y) r := by
  intro b n v U q
  have hΛ' : (0 : ℝ) < Λ := Nat.cast_pos.mpr hΛ
  have hb : 0 < b :=
    (div_pos (pow_pos hΛ' 2) (by norm_num)).trans_le (angular_damping_bounds hN _ i).1
  have hn : 0 < n := zero_lt_one.trans_le (angular_temporal_bounds hN i).1
  have ha : ContDiff ℝ ∞ (incidentAmplitude N Λ lam) := by
    unfold incidentAmplitude
    exact (contDiff_const.mul hlam).div_const _
  have hs : quadValue (M • p).2 / (labels.d : ℝ) = n * b := by
    rw [← hcover, labels.radial_eq i]
    change angularRadial N Λ i = n * (angularRadial N Λ i / n)
    rw [mul_div_left_comm, div_self hn.ne', mul_one]
  simpa only [q, incidentLineCoefficients, incidentWave, hcover] using
    (_root_.NLW.forced_burg_wave_projected_lattice_equation_within hp hM hb hs ha hF hFp hκ
      hsmall r)

end NLW
