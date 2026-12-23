module

public import NLW.Angular.GraphMean
public import NLW.Angular.SignTrace
public import NLW.Angular.FrameChart

import NLW.Angular.HigherHeatSolution
import NLW.Angular.InwardNormalCorrector
import NLW.Angular.CubicMean
import NLW.Angular.PeriodicParts
import NLW.Angular.TiltStability
import NLW.Angular.WithinIntegration
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The inward sign mean in projection coordinates -/

public section

open scoped ContDiff Interval

namespace NLW

local notation "Plane" => ℝ × ℝ
local notation "PhaseSpace" => Plane × Plane

/-- Periodicity in both lifted torus coordinates, with the slow coordinate fixed. -/
@[expose] def InwardPhasePeriodic (f : PhaseSpace → ℝ) : Prop :=
  Function.Periodic f ((2 * Real.pi, 0), 0) ∧ Function.Periodic f ((0, 2 * Real.pi), 0)

private theorem InwardPhasePeriodic.first {f : PhaseSpace → ℝ} (h : InwardPhasePeriodic f)
    (a b : ℝ) (y : Plane) : f ((a + 2 * Real.pi, b), y) = f ((a, b), y) := by
  simpa only [Prod.mk_add_mk, add_zero] using h.1 ((a, b), y)

private theorem InwardPhasePeriodic.second {f : PhaseSpace → ℝ} (h : InwardPhasePeriodic f)
    (a b : ℝ) (y : Plane) : f ((a, b + 2 * Real.pi), y) = f ((a, b), y) := by
  simpa only [Prod.mk_add_mk, add_zero] using h.2 ((a, b), y)

private theorem contDiff_direction {f : PhaseSpace → ℝ} (h : ContDiff ℝ 2 f) (v : PhaseSpace) :
    ContDiff ℝ 1 (fun z => fderiv ℝ f z v) :=
  (h.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const

private theorem phase_periodic_direction {f : PhaseSpace → ℝ}
    (h : InwardPhasePeriodic f) (z : PhaseSpace) :
    InwardPhasePeriodic (fun p => fderiv ℝ f p z) :=
  ⟨periodic_fderiv_apply h.1 z, periodic_fderiv_apply h.2 z⟩

private theorem continuous_direction_slice {f : PhaseSpace → ℝ} (h : ContDiff ℝ 1 f)
    (y : Plane) (v : PhaseSpace) :
    Continuous (fun θ => fderiv ℝ f (θ, y) v) :=
  ((h.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk continuous_const)).clm_apply
    continuous_const

private theorem angularMean_sub_bound {f g : Plane → ℝ} {K : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hK : ∀ θ, |f θ - g θ| ≤ K) :
    |angularMean f - angularMean g| ≤ K := by
  rw [← angularMean_sub hf hg]
  exact (abs_angularMean_le (hf.sub hg)).trans
    ((angularMean_mono (hf.sub hg).abs continuous_const hK).trans_eq (angularMean_const K))

private theorem phase_add (f g : Plane → ℝ) : f + g = fun θ => f θ + g θ := rfl

private theorem phase_mul (f g : Plane → ℝ) : f * g = fun θ => f θ * g θ := rfl

/-- The round projection-chart Laplacian, with the two lifted coordinate
directions and their radial combination evaluated at the chart point. -/
@[expose] noncomputable def inwardRoundLaplacian {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (J ε : ℝ)
    (f : E → ℝ) (p d₁ d₂ dᵣ : E) : ℝ :=
  graphSecond f p d₁ + graphSecond f p d₂ -
    (J ^ 2)⁻¹ * (graphSecond f p dᵣ + 2 * ε * fderiv ℝ f p dᵣ)

/-- The round divergence of the flux. The radial direction is frozen in the
Hessian term, with the first-order drift supplied by the last term. -/
@[expose] noncomputable def inwardRoundFluxDiv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (J ε : ℝ)
    (U B : E → ℝ) (p d₁ d₂ dᵣ : E) : ℝ :=
  fderiv ℝ (fun z => U z * fderiv ℝ B z d₁) p d₁ +
    fderiv ℝ (fun z => U z * fderiv ℝ B z d₂) p d₂ -
    (J ^ 2)⁻¹ * (fderiv ℝ (fun z => U z * fderiv ℝ B z dᵣ) p dᵣ +
      2 * ε * (U p * fderiv ℝ B p dᵣ))

/-- Angular averaging of the round Laplacian leaves the round operator in
the slow variables. The lifted radial direction is evaluated at the point. -/
theorem angularMean_inwardRoundLaplacian {f : PhaseSpace → ℝ}
    (hf : ContDiff ℝ 2 f) (hp : InwardPhasePeriodic f)
    (J ε : ℝ) (x v₁ v₂ vᵣ w₁ w₂ wᵣ : Plane) :
    angularMean (fun θ => inwardRoundLaplacian J ε f (θ, x)
      (v₁, ε • w₁) (v₂, ε • w₂) (vᵣ, ε • wᵣ)) =
      ε ^ 2 * inwardRoundLaplacian J 1 (fun y => angularMean (fun θ => f (θ, y)))
        x w₁ w₂ wᵣ := by
  let Y₁ : PhaseSpace := (v₁, ε • w₁)
  let Y₂ : PhaseSpace := (v₂, ε • w₂)
  let Yᵣ : PhaseSpace := (vᵣ, ε • wᵣ)
  have h₂ (v : PhaseSpace) : Continuous (fun θ => graphSecond f (θ, x) v) :=
    continuous_direction_slice (contDiff_direction hf v) x v
  have h₁ := continuous_direction_slice (hf.of_le (show (1 : ℕ∞ω) ≤ 2 by decide)) x Yᵣ
  change angularMean (fun θ => inwardRoundLaplacian J ε f (θ, x) Y₁ Y₂ Yᵣ) = _
  unfold inwardRoundLaplacian
  have hfactor : Continuous (fun _ : Plane => (J ^ 2)⁻¹) := continuous_const
  have hdrift : Continuous (fun _ : Plane => 2 * ε) := continuous_const
  have hsub := angularMean_sub ((h₂ Y₁).add (h₂ Y₂))
    (hfactor.mul ((h₂ Yᵣ).add (hdrift.mul h₁)))
  simp only [phase_add, phase_mul] at hsub
  rw [hsub, angularMean_add (h₂ Y₁) (h₂ Y₂), angularMean_const_mul,
    angularMean_add (g := fun θ => 2 * ε * fderiv ℝ f (θ, x) Yᵣ)
      (h₂ Yᵣ) (hdrift.mul h₁), angularMean_const_mul]
  simp only [Y₁, Y₂, Yᵣ]
  rw [angularMean_graphSecond_eq hf hp.first hp.second,
    angularMean_graphSecond_eq hf hp.first hp.second,
    angularMean_graphSecond_eq hf hp.first hp.second,
    angularMean_fderiv_eq_fderiv_angularMean (hf.of_le (by decide)) hp.first hp.second,
    map_smul, smul_eq_mul]
  ring

/-- The averaged round flux divergence, including the radial drift. Each mean
flux component is taken along a frozen lifted direction. -/
theorem angularMean_inwardRoundFluxDiv {U B : PhaseSpace → ℝ}
    (hU : ContDiff ℝ 1 U) (hB : ContDiff ℝ 2 B)
    (hUp : InwardPhasePeriodic U) (hBp : InwardPhasePeriodic B)
    (J ε : ℝ) (x v₁ v₂ vᵣ w₁ w₂ wᵣ : Plane) :
    let V := fun (v : PhaseSpace) (y : Plane) =>
      angularMean (fun θ => U (θ, y) * fderiv ℝ B (θ, y) v)
    let Y₁ : PhaseSpace := (v₁, ε • w₁)
    let Y₂ : PhaseSpace := (v₂, ε • w₂)
    let Yᵣ : PhaseSpace := (vᵣ, ε • wᵣ)
    angularMean (fun θ => inwardRoundFluxDiv J ε U B (θ, x) Y₁ Y₂ Yᵣ) =
      ε * (fderiv ℝ (V Y₁) x w₁ + fderiv ℝ (V Y₂) x w₂ -
        (J ^ 2)⁻¹ * (fderiv ℝ (V Yᵣ) x wᵣ + 2 * V Yᵣ x)) := by
  intro V Y₁ Y₂ Yᵣ
  let F := fun (v : PhaseSpace) (z : PhaseSpace) => U z * fderiv ℝ B z v
  have hF (v : PhaseSpace) : ContDiff ℝ 1 (F v) := hU.mul (contDiff_direction hB v)
  have hp (v : PhaseSpace) : InwardPhasePeriodic (F v) :=
    ⟨hUp.1.mul (phase_periodic_direction hBp v).1, hUp.2.mul (phase_periodic_direction hBp v).2⟩
  have hc (v : PhaseSpace) := continuous_direction_slice (hF v) x v
  have hcᵣ : Continuous (fun θ => F Yᵣ (θ, x)) :=
    (hF Yᵣ).continuous.comp (continuous_id.prodMk continuous_const)
  change angularMean (fun θ => fderiv ℝ (F Y₁) (θ, x) Y₁ + fderiv ℝ (F Y₂) (θ, x) Y₂ -
    (J ^ 2)⁻¹ * (fderiv ℝ (F Yᵣ) (θ, x) Yᵣ + 2 * ε * F Yᵣ (θ, x))) = _
  have hfactor : Continuous (fun _ : Plane => (J ^ 2)⁻¹) := continuous_const
  have hdrift : Continuous (fun _ : Plane => 2 * ε) := continuous_const
  have hsub := angularMean_sub ((hc Y₁).add (hc Y₂))
    (hfactor.mul ((hc Yᵣ).add (hdrift.mul hcᵣ)))
  simp only [phase_add, phase_mul] at hsub
  rw [hsub, angularMean_add (hc Y₁) (hc Y₂), angularMean_const_mul,
    angularMean_add (g := fun θ => 2 * ε * F Yᵣ (θ, x))
      (hc Yᵣ) (hdrift.mul hcᵣ), angularMean_const_mul]
  have hd (v w : Plane) :
      angularMean (fun θ => fderiv ℝ (F (v, ε • w)) (θ, x) (v, ε • w)) =
        ε * fderiv ℝ (V (v, ε • w)) x w := by
    rw [angularMean_fderiv_eq_fderiv_angularMean (hF _) (hp _).first (hp _).second,
      map_smul, smul_eq_mul]
  rw [show angularMean (fun θ => fderiv ℝ (F Y₁) (θ, x) Y₁) = _ from hd v₁ w₁,
    show angularMean (fun θ => fderiv ℝ (F Y₂) (θ, x) Y₂) = _ from hd v₂ w₂,
    show angularMean (fun θ => fderiv ℝ (F Yᵣ) (θ, x) Yᵣ) = _ from hd vᵣ wᵣ]
  change _ = ε * (fderiv ℝ (V Y₁) x w₁ + fderiv ℝ (V Y₂) x w₂ -
    (J ^ 2)⁻¹ * (fderiv ℝ (V Yᵣ) x wᵣ + 2 * angularMean (fun θ => F Yᵣ (θ, x))))
  ring

private theorem fderiv_direction_swap {f : PhaseSpace → ℝ} (hf : ContDiff ℝ 2 f)
    (p a b : PhaseSpace) :
    fderiv ℝ (fun z => fderiv ℝ f z a) p b =
      fderiv ℝ (fun z => fderiv ℝ f z b) p a := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.contDiffAt.fderiv_right_succ (n := 1)).differentiableAt_one
  rw [fderiv_clm_apply hd (differentiableAt_const a),
    fderiv_clm_apply hd (differentiableAt_const b), fderiv_const_apply, fderiv_const_apply]
  change fderiv ℝ f p 0 + fderiv ℝ (fderiv ℝ f) p b a =
    fderiv ℝ f p 0 + fderiv ℝ (fderiv ℝ f) p a b
  rw [(hf.contDiffAt.isSymmSndFDerivAt (x := p) (by simp)).eq b a]

/-- The slow derivative of one averaged flux component equals twice the mixed
term. Integration by parts transfers the two fast derivatives between factors. -/
theorem fderiv_angularMean_inward_flux_component {Q : PhaseSpace → ℝ}
    (hQ : ContDiff ℝ 2 Q) (hp : InwardPhasePeriodic Q) (x d v w : Plane) :
    let q := fun z => fderiv ℝ Q z (d, 0)
    let KQ := fun z => fderiv ℝ Q z (v, 0)
    let S := fun z => fderiv ℝ Q z (0, w)
    fderiv ℝ (fun y => angularMean (fun θ => q (θ, y) * KQ (θ, y))) x w =
      2 * angularMean (fun θ => q (θ, x) * fderiv ℝ S (θ, x) (v, 0)) := by
  intro q KQ S
  have hq := contDiff_direction hQ (d, 0)
  have hk := contDiff_direction hQ (v, 0)
  have hs := contDiff_direction hQ (0, w)
  have hsplit (θ : Plane) :
      fderiv ℝ (fun z => q z * KQ z) (θ, x) (0, w) =
        fderiv ℝ S (θ, x) (d, 0) * KQ (θ, x) +
          q (θ, x) * fderiv ℝ S (θ, x) (v, 0) := by
    rw [fderiv_fun_mul (hq.differentiable one_ne_zero _) (hk.differentiable one_ne_zero _)]
    change q (θ, x) * fderiv ℝ KQ (θ, x) (0, w) +
      KQ (θ, x) * fderiv ℝ q (θ, x) (0, w) = _
    rw [fderiv_direction_swap hQ (θ, x) (v, 0) (0, w),
      fderiv_direction_swap hQ (θ, x) (d, 0) (0, w)]
    ring
  rw [← angularMean_fderiv_snd (f := fun z => q z * KQ z) (hq.mul hk)]
  simp_rw [hsplit]
  rw [angularMean_add (f := fun θ => fderiv ℝ S (θ, x) (d, 0) * KQ (θ, x))
    (g := fun θ => q (θ, x) * fderiv ℝ S (θ, x) (v, 0))
    ((continuous_direction_slice hs x (d, 0)).mul
      (hk.continuous.comp (continuous_id.prodMk continuous_const)))
    ((hq.continuous.comp (continuous_id.prodMk continuous_const)).mul
      (continuous_direction_slice hs x (v, 0)))]
  let s := fun θ : Plane => S (θ, x)
  let k := fun θ : Plane => KQ (θ, x)
  let q₀ := fun θ : Plane => q (θ, x)
  have hslice {F : PhaseSpace → ℝ} (hF : ContDiff ℝ 1 F) (θ u : Plane) :
      fderiv ℝ (fun α => F (α, x)) θ u = fderiv ℝ F (θ, x) (u, 0) := by
    exact congrArg (fun L : Plane →L[ℝ] ℝ => L u)
      (((hF.differentiable one_ne_zero (θ, x)).hasFDerivAt).comp θ
        (hasFDerivAt_prodMk_left θ x)).fderiv
  have hss : ContDiff ℝ 1 s := hs.comp (contDiff_prodMk_left x)
  have hkk : ContDiff ℝ 1 k := hk.comp (contDiff_prodMk_left x)
  have hqq : ContDiff ℝ 1 q₀ := hq.comp (contDiff_prodMk_left x)
  have hsp := phase_periodic_direction hp (0, w)
  have hkp := phase_periodic_direction hp (v, 0)
  have hqp := phase_periodic_direction hp (d, 0)
  have hibp₁ := angularMean_fderiv_mul_eq_neg hss hkk
    (fun a b => hsp.first a b x) (fun a b => hsp.second a b x)
    (fun a b => hkp.first a b x) (fun a b => hkp.second a b x) d
  have hibp₂ := angularMean_fderiv_mul_eq_neg hss hqq
    (fun a b => hsp.first a b x) (fun a b => hsp.second a b x)
    (fun a b => hqp.first a b x) (fun a b => hqp.second a b x) v
  simp only [s, k, q₀, hslice (F := S) hs, hslice (F := KQ) hk,
    hslice (F := q) hq] at hibp₁ hibp₂
  rw [hibp₁]
  rw [show (fun θ => q (θ, x) * fderiv ℝ S (θ, x) (v, 0)) =
    (fun θ => fderiv ℝ S (θ, x) (v, 0) * q (θ, x)) by
      funext θ; exact mul_comm _ _, hibp₂]
  have hswap (θ : Plane) : fderiv ℝ KQ (θ, x) (d, 0) = fderiv ℝ q (θ, x) (v, 0) :=
    fderiv_direction_swap hQ (θ, x) (v, 0) (d, 0)
  simp_rw [hswap]
  ring

/-- The mixed Laplacian contributes one quarter of the divergence of the
leading flux. Its combination with the flux term leaves minus one quarter. -/
theorem inward_mixed_laplacian_sub_flux {Q : PhaseSpace → ℝ}
    (hQ : ContDiff ℝ 2 Q) (hp : InwardPhasePeriodic Q) (x d v₁ v₂ : Plane) :
    let q := fun z => fderiv ℝ Q z (d, 0)
    let V := fun (v : Plane) (y : Plane) =>
      angularMean (fun θ => q (θ, y) * fderiv ℝ Q (θ, y) (v, 0))
    let divFlux := fderiv ℝ (V v₁) x (1, 0) + fderiv ℝ (V v₂) x (0, 1)
    (angularMean (fun θ => q (θ, x) *
        fderiv ℝ (fun z => fderiv ℝ Q z (0, (1, 0))) (θ, x) (v₁, 0)) +
      angularMean (fun θ => q (θ, x) *
        fderiv ℝ (fun z => fderiv ℝ Q z (0, (0, 1))) (θ, x) (v₂, 0))) / 2 -
      divFlux / 2 = -divFlux / 4 := by
  intro q V divFlux
  dsimp only [divFlux, V]
  rw [show fderiv ℝ (fun y => angularMean
      (fun θ => q (θ, y) * fderiv ℝ Q (θ, y) (v₁, 0))) x (1, 0) = _ from
        fderiv_angularMean_inward_flux_component hQ hp x d v₁ (1, 0),
    show fderiv ℝ (fun y => angularMean
      (fun θ => q (θ, y) * fderiv ℝ Q (θ, y) (v₂, 0))) x (0, 1) = _ from
        fderiv_angularMean_inward_flux_component hQ hp x d v₂ (0, 1)]
  ring

/-- The potential displacement on a corrected graph, estimated by integrating
the velocity along the segment joining radius one to the graph. -/
theorem abs_inward_potential_displacement {G R : ℝ → ℝ} {ε Q c₀ H C M : ℝ}
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hQ : |Q + c₀| ≤ M) (hH : |H| ≤ M)
    (hG : ∀ κ, HasDerivAt G (R κ / 2) κ)
    (hR : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |R (1 + t * (ε ^ 2 * (Q + c₀) + ε ^ 3 * H)) - 1| ≤ C * ε) :
    |G (1 + ε ^ 2 * (Q + c₀) + ε ^ 3 * H) - G 1 - ε ^ 2 * (Q + c₀) / 2| ≤
      (C * M + M / 2) * ε ^ 3 := by
  let s := ε ^ 2 * (Q + c₀) + ε ^ 3 * H
  have hs : |s| ≤ 2 * M * ε ^ 2 := by
    have hM : 0 ≤ M := (abs_nonneg _).trans hQ
    calc
      |s| ≤ ε ^ 2 * M + ε ^ 3 * M := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hε _), abs_of_nonneg (pow_nonneg hε _)]
        gcongr
      _ ≤ 2 * M * ε ^ 2 := by
        have h := mul_le_mul_of_nonneg_left hε₁ (mul_nonneg hM (sq_nonneg ε))
        have hpow : M * ε ^ 3 ≤ M * ε ^ 2 := by nlinarith only [h]
        linarith only [hpow]
  let g := fun t : ℝ => G (1 + t * s) - t * s / 2
  have hderiv (t : ℝ) :
      HasDerivAt g ((R (1 + t * s) - 1) * s / 2) t := by
    have ha : HasDerivAt (fun u : ℝ => 1 + u * s) s t := by
      simpa only [one_mul, id_eq] using (((hasDerivAt_id t).mul_const s).const_add 1)
    convert ((hG (1 + t * s)).comp t ha).sub ((hasDerivAt_id t).mul_const (s / 2)) using 1
    · ext u
      change G (1 + u * s) - u * s / 2 = G (1 + u * s) - u * (s / 2)
      ring
    · ring
  have hseg : |g 1 - g 0| ≤ C * M * ε ^ 3 := by
    have hm := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f := g) (f' := fun t => (R (1 + t * s) - 1) * s / 2) (C := C * M * ε ^ 3)
      (fun t _ => (hderiv t).hasDerivWithinAt)
    rw [Real.norm_eq_abs] at hm
    apply hm
    intro t ht
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have htR := hR t (Set.Ico_subset_Icc_self ht)
    calc
      |R (1 + t * s) - 1| * |s| / 2 ≤ (C * ε) * (2 * M * ε ^ 2) / 2 := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul htR hs (abs_nonneg _) ((abs_nonneg _).trans htR)) (by norm_num)
      _ = C * M * ε ^ 3 := by ring
  have heq : G (1 + ε ^ 2 * (Q + c₀) + ε ^ 3 * H) - G 1 - ε ^ 2 * (Q + c₀) / 2 =
      (g 1 - g 0) + ε ^ 3 * H / 2 := by
    dsimp only [g]
    rw [one_mul, zero_mul, add_zero, show 1 + ε ^ 2 * (Q + c₀) + ε ^ 3 * H = 1 + s by
      dsimp only [s]; ring]
    dsimp only [s]
    ring
  rw [heq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg hε _), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ C * M * ε ^ 3 + ε ^ 3 * M / 2 :=
      add_le_add hseg (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH
        (pow_nonneg hε _)) (by norm_num))
    _ = _ := by ring

/-- Averaging the displaced potential eliminates the zero-mean leading
oscillation and leaves the constant half-displacement. The bound uses the
velocity on the full segment and the size of the higher trace terms at one. -/
theorem abs_angularMean_inward_displaced_potential {G R : Plane → ℝ → ℝ}
    {Q H F₀ T : Plane → ℝ} {ε c₀ Gb H₀ D₁ C M A : ℝ}
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hD : 1 ≤ D₁)
    (hQ : Continuous Q) (hF₀ : Continuous F₀)
    (hGgraph : Continuous (fun θ => G θ (1 + ε ^ 2 * (Q θ + c₀) + ε ^ 3 * H θ)))
    (hmeanQ : angularMean Q = 0) (hmeanF₀ : angularMean F₀ = 0)
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hQM : ∀ θ, |Q θ + c₀| ≤ M) (hHM : ∀ θ, |H θ| ≤ M)
    (hG : ∀ θ κ, HasDerivAt (G θ) (R θ κ / 2) κ)
    (hR : ∀ θ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |R θ (1 + t * (ε ^ 2 * (Q θ + c₀) + ε ^ 3 * H θ)) - 1| ≤ C * ε)
    (htrace : ∀ θ, G θ 1 = Gb + ε ^ 2 * (H₀ + F₀ θ) + T θ)
    (hT : ∀ θ, |T θ| ≤ A * (ε ^ 3 * D₁ ^ 10)) :
    |angularMean (fun θ => G θ (1 + ε ^ 2 * (Q θ + c₀) + ε ^ 3 * H θ)) -
      (Gb + ε ^ 2 * (H₀ + c₀ / 2))| ≤ (A + C * M + M / 2) * (ε ^ 3 * D₁ ^ 10) := by
  let P := fun θ => Gb + ε ^ 2 * (H₀ + F₀ θ) + ε ^ 2 * (Q θ + c₀) / 2
  have hP : Continuous P :=
    (continuous_const.add (continuous_const.mul (continuous_const.add hF₀))).add
      ((continuous_const.mul (hQ.add continuous_const)).div_const _)
  have hmeanP : angularMean P = Gb + ε ^ 2 * (H₀ + c₀ / 2) := by
    have hp : P = fun θ => (Gb + ε ^ 2 * (H₀ + c₀ / 2)) +
        (ε ^ 2 * F₀ θ + (ε ^ 2 / 2) * Q θ) := by
      funext θ
      dsimp only [P]
      ring
    rw [hp, angularMean_add (g := fun θ => ε ^ 2 * F₀ θ + (ε ^ 2 / 2) * Q θ)
      (continuous_const (y := Gb + ε ^ 2 * (H₀ + c₀ / 2)))
      ((continuous_const (y := ε ^ 2)).mul hF₀ |>.add
        ((continuous_const (y := ε ^ 2 / 2)).mul hQ)),
      angularMean_add (f := fun θ => ε ^ 2 * F₀ θ) (g := fun θ => (ε ^ 2 / 2) * Q θ)
        ((continuous_const (y := ε ^ 2)).mul hF₀)
        ((continuous_const (y := ε ^ 2 / 2)).mul hQ), angularMean_const,
      angularMean_const_mul, angularMean_const_mul, hmeanF₀, hmeanQ]
    ring
  rw [← hmeanP]
  refine angularMean_sub_bound hGgraph hP fun θ => ?_
  let B := 1 + ε ^ 2 * (Q θ + c₀) + ε ^ 3 * H θ
  have hd := abs_inward_potential_displacement hε hε₁ (hQM θ) (hHM θ) (hG θ) (hR θ)
  change |G θ B - P θ| ≤ _
  rw [show G θ B - P θ = (G θ B - G θ 1 - ε ^ 2 * (Q θ + c₀) / 2) + T θ by
    rw [htrace]; dsimp only [P]; ring]
  calc
    _ ≤ (C * M + M / 2) * ε ^ 3 + A * (ε ^ 3 * D₁ ^ 10) :=
      (abs_add_le _ _).trans (add_le_add hd (hT θ))
    _ ≤ (C * M + M / 2) * (ε ^ 3 * D₁ ^ 10) + A * (ε ^ 3 * D₁ ^ 10) := by
      exact add_le_add (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right (pow_nonneg hε _) (one_le_pow₀ hD))
        (show 0 ≤ C * M + M / 2 by positivity)) le_rfl
    _ = _ := by ring

/-- The round graph tilt uses the projection-chart cometric on the lifted
angular derivatives of the graph. -/
@[expose] noncomputable def inwardRoundTilt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (J ε U : ℝ) (B : E → ℝ)
    (p d₀ d₁ d₂ dᵣ : E) : ℝ :=
  B p - 1 / U - fderiv ℝ B p d₀ / ε +
    ((fderiv ℝ B p d₁) ^ 2 + (fderiv ℝ B p d₂) ^ 2 -
      (J ^ 2)⁻¹ * (fderiv ℝ B p dᵣ) ^ 2) / (4 * ε ^ 2)

/-- The pointwise round equation on a graph, in divergence form. The round
drift uses the first-order graph chain rule. -/
theorem inward_round_graph_identity {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G R : ℝ × E → ℝ} {B : E → ℝ}
    (hG : ContDiff ℝ 2 G) (hR : ContDiff ℝ 1 R) (hB : ContDiff ℝ 2 B)
    (hGR : ∀ z, R z = 2 * fderiv ℝ G z (1, 0))
    (J ε L : ℝ) (p d₀ d₁ d₂ dᵣ : E) :
    let U := R ∘ fun z => (B z, z)
    let H := G ∘ fun z => (B z, z)
    let U₁ := fderiv ℝ R (B p, p) (1, 0)
    flatGraphResidual ε (B p) (U p) U₁ L (fderiv ℝ R (B p, p) (0, d₀))
      (inwardRoundLaplacian J ε G (B p, p) (0, d₁) (0, d₂) (0, dᵣ)) =
    inwardRoundTilt J ε (U p) B p d₀ d₁ d₂ dᵣ * U₁ +
      fderiv ℝ U p d₀ / ε + 2 * L +
      inwardRoundLaplacian J ε H p d₁ d₂ dᵣ / (2 * ε ^ 2) +
      U p * inwardRoundLaplacian J ε B p d₁ d₂ dᵣ / (4 * ε ^ 2) -
      inwardRoundFluxDiv J ε U B p d₁ d₂ dᵣ / (2 * ε ^ 2) := by
  intro U H U₁
  have hvertical (z : ℝ × E) : fderiv ℝ G z (1, 0) = R z / 2 := by
    rw [hGR]
    ring
  have hdB := hB.differentiable (by decide : (2 : ℕ∞ω) ≠ 0)
  have hdR := hR.differentiable one_ne_zero
  have hdG := hG.differentiable (by decide : (2 : ℕ∞ω) ≠ 0)
  have hU : DifferentiableAt ℝ U p :=
    (hdR (B p, p)).comp (f := fun z => (B z, z)) p
      ((hdB p).prodMk differentiableAt_id)
  have hfirstR (d : E) : fderiv ℝ U p d =
      fderiv ℝ R (B p, p) (0, d) + U₁ * fderiv ℝ B p d :=
    fderiv_graph_apply d (hdR _) (hdB _)
  have hfirstG : fderiv ℝ H p dᵣ =
      fderiv ℝ G (B p, p) (0, dᵣ) + U p / 2 * fderiv ℝ B p dᵣ := by
    rw [show fderiv ℝ H p dᵣ = _ from fderiv_graph_apply dᵣ (hdG _) (hdB _), hvertical]
    rfl
  have hsecond (d : E) : graphSecond H p d =
      graphSecond G (B p, p) (0, d) +
        fderiv ℝ R (B p, p) (0, d) * fderiv ℝ B p d +
        (U₁ / 2) * (fderiv ℝ B p d) ^ 2 + (U p / 2) * graphSecond B p d :=
    graphSecond_comp_graph hG hB hvertical p d
  have hflux (d : E) : fderiv ℝ (fun z => U z * fderiv ℝ B z d) p d =
      U p * graphSecond B p d + fderiv ℝ B p d * fderiv ℝ U p d := by
    have hd : DifferentiableAt ℝ (fun z => fderiv ℝ B z d) p :=
      (hB.contDiffAt.fderiv_right_succ (n := 1)).differentiableAt_one.clm_apply
        (differentiableAt_const d)
    rw [fderiv_fun_mul hU hd]
    rfl
  simp only [flatGraphResidual, inwardRoundTilt, inwardRoundLaplacian, inwardRoundFluxDiv]
  rw [hfirstG, hsecond d₁, hsecond d₂, hsecond dᵣ, hflux d₁, hflux d₂, hflux dᵣ,
    hfirstR d₀, hfirstR d₁, hfirstR d₂, hfirstR dᵣ]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem angularMean_div {f : Plane → ℝ} (b : ℝ) :
    angularMean (fun θ => f θ / b) = angularMean f / b := by
  simpa only [div_eq_mul_inv, mul_comm _ b⁻¹] using angularMean_const_mul b⁻¹ f

/-- The torus-averaged graph identity with the round projection operators.
The variables in the chart are held fixed in the angular integration. -/
theorem angularMean_inward_round_graph_identity {G R : ℝ × PhaseSpace → ℝ}
    {B : PhaseSpace → ℝ}
    (hG : ContDiff ℝ 2 G) (hR : ContDiff ℝ 1 R) (hB : ContDiff ℝ 2 B)
    (hGR : ∀ z, R z = 2 * fderiv ℝ G z (1, 0))
    (hBp : InwardPhasePeriodic B)
    (hRp : ∀ κ, InwardPhasePeriodic (fun z => R (κ, z)))
    (hGp : ∀ κ, InwardPhasePeriodic (fun z => G (κ, z)))
    (J ε L : ℝ) (hε : ε ≠ 0) (x d v₁ v₂ vᵣ w₁ w₂ wᵣ : Plane)
    (hU₀ : ∀ θ, R (B (θ, x), (θ, x)) ≠ 0) :
    let U := R ∘ fun z => (B z, z)
    let H := G ∘ fun z => (B z, z)
    let U₁ := fun z => fderiv ℝ R (B z, z) (1, 0)
    let Y₁ : PhaseSpace := (v₁, ε • w₁)
    let Y₂ : PhaseSpace := (v₂, ε • w₂)
    let Yᵣ : PhaseSpace := (vᵣ, ε • wᵣ)
    let V := fun (Y : PhaseSpace) (y : Plane) =>
      angularMean (fun θ => U (θ, y) * fderiv ℝ B (θ, y) Y)
    angularMean (fun θ =>
      let z := (θ, x)
      flatGraphResidual ε (B z) (U z) (U₁ z) L (fderiv ℝ R (B z, z) (0, (d, 0)))
        (inwardRoundLaplacian J ε G (B z, z) (0, Y₁) (0, Y₂) (0, Yᵣ))) =
      angularMean (fun θ => inwardRoundTilt J ε (U (θ, x)) B (θ, x) (d, 0)
        Y₁ Y₂ Yᵣ * U₁ (θ, x)) + 2 * L +
      inwardRoundLaplacian J 1 (fun y => angularMean (fun θ => H (θ, y))) x w₁ w₂ wᵣ / 2 +
      angularMean (fun θ => U (θ, x) * inwardRoundLaplacian J ε B (θ, x) Y₁ Y₂ Yᵣ) /
        (4 * ε ^ 2) -
      (fderiv ℝ (V Y₁) x w₁ + fderiv ℝ (V Y₂) x w₂ -
        (J ^ 2)⁻¹ * (fderiv ℝ (V Yᵣ) x wᵣ + 2 * V Yᵣ x)) / (2 * ε) := by
  intro U H U₁ Y₁ Y₂ Yᵣ V
  have hperiod {f : ℝ × PhaseSpace → ℝ} (hf : ∀ κ, InwardPhasePeriodic (fun z => f (κ, z))) :
      InwardPhasePeriodic (f ∘ fun z => (B z, z)) := by
    constructor
    · intro z
      change f (B (z + ((2 * Real.pi, 0), 0)), z + ((2 * Real.pi, 0), 0)) = f (B z, z)
      rw [hBp.1 z]
      exact (hf (B z)).1 z
    · intro z
      change f (B (z + ((0, 2 * Real.pi), 0)), z + ((0, 2 * Real.pi), 0)) = f (B z, z)
      rw [hBp.2 z]
      exact (hf (B z)).2 z
  have hgraph (n : ℕ∞ω) (h : n ≤ 2) : ContDiff ℝ n (fun z => (B z, z)) :=
    (hB.of_le h).prodMk contDiff_id
  have hU : ContDiff ℝ 1 U := hR.comp (hgraph 1 (by decide))
  have hH : ContDiff ℝ 2 H := hG.comp (hgraph 2 le_rfl)
  have hs : Continuous (fun θ : Plane => (θ, x)) := continuous_id.prodMk continuous_const
  have hUc : Continuous (fun θ => U (θ, x)) := hU.continuous.comp hs
  have hU₁ : Continuous (fun θ => U₁ (θ, x)) :=
    ((hR.continuous_fderiv one_ne_zero).comp ((hgraph 1 (by decide)).continuous.comp hs)).clm_apply
      continuous_const
  have hd (i : PhaseSpace) :
      Continuous (fun θ => fderiv ℝ B (θ, x) i) :=
    continuous_direction_slice (hB.of_le (by decide)) x i
  let P := fun θ => inwardRoundTilt J ε (U (θ, x)) B (θ, x) (d, 0) Y₁ Y₂ Yᵣ * U₁ (θ, x)
  have hP : Continuous P := by
    dsimp only [P, inwardRoundTilt]
    exact ((((hB.continuous.comp hs).sub (continuous_const.div hUc hU₀)).sub
      ((hd (d, 0)).div_const ε)).add
      (((((hd Y₁).pow 2).add ((hd Y₂).pow 2)).sub
        (continuous_const.mul ((hd Yᵣ).pow 2))).div_const (4 * ε ^ 2))).mul hU₁
  have htime := continuous_direction_slice hU x (d, 0)
  have hLap {f : PhaseSpace → ℝ} (hf : ContDiff ℝ 2 f) :
      Continuous (fun θ => inwardRoundLaplacian J ε f (θ, x) Y₁ Y₂ Yᵣ) := by
    have hc (v : PhaseSpace) : Continuous (fun θ => graphSecond f (θ, x) v) :=
      continuous_direction_slice (contDiff_direction hf v) x v
    exact ((hc Y₁).add (hc Y₂)).sub (continuous_const.mul ((hc Yᵣ).add
      (continuous_const.mul (continuous_direction_slice (hf.of_le (by decide)) x Yᵣ))))
  have hflux (v : PhaseSpace) : ContDiff ℝ 1 (fun z => U z * fderiv ℝ B z v) :=
    hU.mul (contDiff_direction hB v)
  have hdiv : Continuous (fun θ => inwardRoundFluxDiv J ε U B (θ, x) Y₁ Y₂ Yᵣ) := by
    have hc (v : PhaseSpace) := continuous_direction_slice (hflux v) x v
    exact ((hc Y₁).add (hc Y₂)).sub (continuous_const.mul ((hc Yᵣ).add
      (continuous_const.mul ((hflux Yᵣ).continuous.comp hs))))
  have h₁ := hP.add (htime.div_const ε)
  have h₂ := h₁.add (continuous_const (y := 2 * L))
  have h₃ := h₂.add ((hLap hH).div_const (2 * ε ^ 2))
  have h₄ := h₃.add ((hUc.mul (hLap hB)).div_const (4 * ε ^ 2))
  have hpoint (θ : Plane) :
      flatGraphResidual ε (B (θ, x)) (U (θ, x)) (U₁ (θ, x)) L
        (fderiv ℝ R (B (θ, x), (θ, x)) (0, (d, 0)))
        (inwardRoundLaplacian J ε G (B (θ, x), (θ, x)) (0, Y₁) (0, Y₂) (0, Yᵣ)) =
      P θ + fderiv ℝ U (θ, x) (d, 0) / ε + 2 * L +
        inwardRoundLaplacian J ε H (θ, x) Y₁ Y₂ Yᵣ / (2 * ε ^ 2) +
        U (θ, x) * inwardRoundLaplacian J ε B (θ, x) Y₁ Y₂ Yᵣ / (4 * ε ^ 2) -
        inwardRoundFluxDiv J ε U B (θ, x) Y₁ Y₂ Yᵣ / (2 * ε ^ 2) :=
    inward_round_graph_identity hG hR hB hGR J ε L (θ, x) (d, 0) Y₁ Y₂ Yᵣ
  dsimp only
  simp_rw [hpoint]
  have hs₄ := angularMean_sub h₄ (hdiv.div_const (2 * ε ^ 2))
  have hs₃ := angularMean_add h₃ ((hUc.mul (hLap hB)).div_const (4 * ε ^ 2))
  have hs₂ := angularMean_add h₂ ((hLap hH).div_const (2 * ε ^ 2))
  have hs₁ := angularMean_add h₁ (continuous_const (y := 2 * L))
  have hs₀ := angularMean_add hP (htime.div_const ε)
  simp only [phase_add, phase_mul] at hs₄ hs₃ hs₂ hs₁ hs₀
  change angularMean (fun θ => P θ + fderiv ℝ U (θ, x) (d, 0) / ε + 2 * L +
    inwardRoundLaplacian J ε H (θ, x) Y₁ Y₂ Yᵣ / (2 * ε ^ 2) +
    U (θ, x) * inwardRoundLaplacian J ε B (θ, x) Y₁ Y₂ Yᵣ / (4 * ε ^ 2) -
    inwardRoundFluxDiv J ε U B (θ, x) Y₁ Y₂ Yᵣ / (2 * ε ^ 2)) = _
  rw [hs₄, hs₃, hs₂, hs₁, hs₀, angularMean_const]
  simp only [angularMean_div]
  rw [angularMean_fderiv_eq_fderiv_angularMean hU (hperiod hRp).first (hperiod hRp).second,
    map_zero, zero_div, add_zero,
    show angularMean (fun θ => inwardRoundLaplacian J ε H (θ, x) Y₁ Y₂ Yᵣ) = _ from
      angularMean_inwardRoundLaplacian hH (hperiod hGp) J ε x v₁ v₂ vᵣ w₁ w₂ wᵣ,
    show angularMean (fun θ => inwardRoundFluxDiv J ε U B (θ, x) Y₁ Y₂ Yᵣ) = _ from
      angularMean_inwardRoundFluxDiv hU hB (hperiod hRp) hBp J ε x v₁ v₂ vᵣ w₁ w₂ wᵣ]
  have hlapScale (t : ℝ) : ε ^ 2 * t / (2 * ε ^ 2) = t / 2 := by
    field_simp [hε]
  have hfluxScale (t : ℝ) : ε * t / (2 * ε ^ 2) = t / (2 * ε) := by
    field_simp [hε]
  rw [hlapScale, hfluxScale]

/-- The pre-trace loss from the inward potential is smaller than the scale `ε^(1/256)` of the heat
trace (3.26). -/
theorem inward_pretrace_scale_le {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ε * (ε ^ (-1 / 128 : ℝ)) ^ (10 : ℕ) ≤ ε ^ (1 / 256 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
  conv_lhs => lhs; rw [← Real.rpow_one ε]
  rw [← Real.rpow_add hε]
  exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)

/-- Apply the heat trace replacement and flux absorption to a signed envelope
with a lower as well as an upper bound on its leading term. -/
theorem angular_gamma_bounds_of_heat_trace {N : ℕ} (hN : 1 ≤ N) {Λ B c C : ℝ}
    (hΛ : 4 ≤ Λ) (hc : 0 < c) (hlarge : 40 * (245760 : ℝ) ^ 2 * B / c ≤ Λ)
    {lam : Plane → ℝ} (hsmooth : ContDiff ℝ ∞ lam) {y : Plane}
    (hlam : |lam y| ≤ 1) (hx : |fderiv ℝ lam y (1, 0)| ≤ B)
    (hy : |fderiv ℝ lam y (0, 1)| ≤ B)
    {H : ℝ → UnitSphere → ℝ} {F : Space → ℝ} {z : UnitSphere} {J ℓ Γ R E : ℝ}
    (hbase : -(C / (Λ ^ 2 * (N : ℝ))) ≤
      2 * ℓ + angularEnvelopeFunctional N Λ (lam y) + F (z : Space) / 2)
    (hsign : 2 * ℓ + angularEnvelopeFunctional N Λ (lam y) + F (z : Space) / 2 ≤
      -(c / (Λ ^ 2 * (N : ℝ))))
    (hmean : -Γ = 2 * ℓ + angularEnvelopeFunctional N Λ (lam y) +
      ((J ^ 2)⁻¹ * sphereLaplacian (H 1) z) / 2 -
      (fderiv ℝ (angularFluxX N Λ lam) y (1, 0) +
        fderiv ℝ (angularFluxY N Λ lam) y (0, 1)) / 4 + R)
    (htrace : |F (z : Space) - (J ^ 2)⁻¹ * sphereLaplacian (H 1) z| ≤ E)
    (hsmall : |R| + E / 2 ≤ c / (4 * Λ ^ 2 * (N : ℝ))) :
    c / (2 * Λ ^ 2 * (N : ℝ)) ≤ Γ ∧ Γ ≤ (C + c / 2) / (Λ ^ 2 * (N : ℝ)) := by
  refine ⟨angular_gamma_lower_bound_of_heat_trace hN hΛ hc hlarge hsmooth
    hlam hx hy hsign hmean htrace hsmall, ?_⟩
  have hΛpos : 0 < Λ := (by norm_num : (0 : ℝ) < 4).trans_le hΛ
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hfluxBound : 40 * (245760 : ℝ) ^ 2 * B / (Λ ^ 3 * (N : ℝ)) ≤
      c / (Λ ^ 2 * (N : ℝ)) := by
    calc
      _ ≤ Λ * c / (Λ ^ 3 * (N : ℝ)) :=
        div_le_div_of_nonneg_right ((div_le_iff₀ hc).mp hlarge) (by positivity)
      _ = _ := by field_simp [hΛpos.ne', hNpos.ne']
  have hflux := (abs_le.mp
    ((abs_angular_flux_divergence_le hN hΛ hsmooth hlam hx hy).trans hfluxBound)).2
  have herr := (abs_le.mp ((abs_angular_mean_error_le_of_heat_trace hmean htrace).trans hsmall)).1
  have hfour : c / (4 * Λ ^ 2 * (N : ℝ)) = (c / (Λ ^ 2 * (N : ℝ))) / 4 := by ring
  rw [hfour] at herr
  rw [add_div, show (c / 2) / (Λ ^ 2 * (N : ℝ)) = (c / (Λ ^ 2 * (N : ℝ))) / 2 by ring]
  linarith only [herr, hflux, hbase]

/-- On an exterior neighborhood, the envelope vanishes and the target is
constant. Every slow derivative of the deviation from the exterior limit
therefore has the same norm as the corresponding derivative of the sign-mean
error. -/
theorem norm_iteratedFDeriv_angular_gamma_exterior {N : ℕ} (hN : 1 ≤ N)
    {Λ : ℝ} (hΛ : 4 ≤ Λ) {lam F Γ : Plane → ℝ} {x : Plane} {ℓ Astar : ℝ}
    (hd : Differentiable ℝ lam)
    (hfar : ∀ᶠ y in nhds x, lam y = 0 ∧ F y = -2 * Astar) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun y => Γ y - (Astar - 2 * ℓ)) x‖ =
      ‖iteratedFDeriv ℝ m (fun y => -Γ y -
        (2 * ℓ + angularEnvelopeFunctional N Λ (lam y) + F y / 2 -
          (fderiv ℝ (angularFluxX N Λ lam) y (1, 0) +
            fderiv ℝ (angularFluxY N Λ lam) y (0, 1)) / 4)) x‖ := by
  have he : (fun y => -Γ y -
        (2 * ℓ + angularEnvelopeFunctional N Λ (lam y) + F y / 2 -
          (fderiv ℝ (angularFluxX N Λ lam) y (1, 0) +
            fderiv ℝ (angularFluxY N Λ lam) y (0, 1)) / 4)) =ᶠ[nhds x]
      -(fun y => Γ y - (Astar - 2 * ℓ)) := by
    filter_upwards [hfar] with y hy
    rw [fderiv_angularFluxX_apply hN Λ (hd y), fderiv_angularFluxY_apply hN Λ (hd y),
      hy.1, hy.2, (angular_envelope_bounds hN hΛ).1]
    simp only [mul_zero, zero_mul, add_zero, zero_div, sub_zero, Pi.neg_apply]
    ring
  rw [(he.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_neg, Pi.neg_apply, norm_neg]

/-- Exact second-order reciprocal expansion with its cubic remainder. This
form keeps the actual second coefficient of the inverse velocity. -/
theorem inward_velocity_reciprocal_expansion {ε U q a : ℝ} (hU : U ≠ 0)
    (hinv : 1 / U = 1 - ε * q + ε ^ 2 * a) :
    U = 1 + ε * q + ε ^ 2 * (q ^ 2 - a) +
      ε ^ 3 * U * (q ^ 3 - 2 * q * a - ε * (q ^ 2 - a) * a) := by
  have hprod : U * (1 - ε * q + ε ^ 2 * a) = 1 := by
    rw [← hinv, div_eq_mul_inv, one_mul, mul_inv_cancel₀ hU]
  have halg : (1 + ε * q + ε ^ 2 * (q ^ 2 - a)) * (1 - ε * q + ε ^ 2 * a) +
      ε ^ 3 * (q ^ 3 - 2 * q * a - ε * (q ^ 2 - a) * a) = 1 := by ring
  calc
    U = U * ((1 + ε * q + ε ^ 2 * (q ^ 2 - a)) * (1 - ε * q + ε ^ 2 * a) +
        ε ^ 3 * (q ^ 3 - 2 * q * a - ε * (q ^ 2 - a) * a)) := by rw [halg, mul_one]
    _ = _ := by
      rw [mul_add, ← mul_assoc U, mul_comm U (1 + ε * q + ε ^ 2 * (q ^ 2 - a)),
        mul_assoc, hprod, mul_one]
      ring

/-- The exact reciprocal coefficient on the corrected graph. The fast and
slow parts occur together in the directional derivatives of the slope. -/
theorem inward_corrected_graph_velocity {Q H : PhaseSpace → ℝ} (hQ : ContDiff ℝ 2 Q)
    (hH : ContDiff ℝ 2 H) {ε J U c₀ : ℝ} (hε : ε ≠ 0) (hU : U ≠ 0)
    (p d₀ d₁ d₂ dᵣ : PhaseSpace) :
    let B := fun z => 1 + ε ^ 2 * (Q z + c₀) + ε ^ 3 * H z
    let E := inwardRoundTilt J ε U B p d₀ d₁ d₂ dᵣ
    let q := fderiv ℝ Q p d₀
    let S := fun v => fderiv ℝ Q p v + ε * fderiv ℝ H p v
    let a := Q p + c₀ + ε * H p - fderiv ℝ H p d₀ +
      (S d₁ ^ 2 + S d₂ ^ 2 - (J ^ 2)⁻¹ * S dᵣ ^ 2) / 4 - E / ε ^ 2
    U = 1 + ε * q + ε ^ 2 * (q ^ 2 - a) +
      ε ^ 3 * U * (q ^ 3 - 2 * q * a - ε * (q ^ 2 - a) * a) := by
  intro B E q S a
  have hder (v : PhaseSpace) : fderiv ℝ B p v = ε ^ 2 * S v := by
    have hQd := (hQ.differentiable (by decide) p).hasFDerivAt
    have hHd := (hH.differentiable (by decide) p).hasFDerivAt
    have hd : HasFDerivAt B
        (ε ^ 2 • fderiv ℝ Q p + ε ^ 3 • fderiv ℝ H p) p :=
      (((hQd.add_const c₀).const_smul (ε ^ 2)).const_add 1).add (hHd.const_smul (ε ^ 3))
    rw [hd.fderiv]
    change ε ^ 2 * fderiv ℝ Q p v + ε ^ 3 * fderiv ℝ H p v = _
    dsimp only [S]
    ring
  apply inward_velocity_reciprocal_expansion hU
  dsimp only [a, q, E, inwardRoundTilt]
  rw [hder d₀, hder d₁, hder d₂, hder dᵣ]
  dsimp only [S, B]
  field_simp [hε]
  ring

/-- At any fixed slow order the finite higher-profile tail at radius one
costs at most the order-three scale. The coefficient indexed by zero here
is the first higher coefficient of the potential. -/
theorem norm_iteratedFDeriv_inward_potential_tail {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ε D₁ : ℝ} (hε : 0 ≤ ε) (hD : 0 ≤ D₁) (hscale : ε * D₁ ^ 8 ≤ 1)
    (s : Finset ℕ) (m : ℕ) (x : X) {V : ℕ → X → ℝ} {C : ℕ → ℝ}
    (hV : ∀ j ∈ s, ContDiffAt ℝ m (V j) x)
    (hC : ∀ j ∈ s, 0 ≤ C j)
    (hbound : ∀ j ∈ s, ‖iteratedFDeriv ℝ m (V j) x‖ ≤ C j * D₁ ^ (8 * j + 10)) :
    ‖iteratedFDeriv ℝ m (fun y => ∑ j ∈ s, ε ^ (j + 3) * V j y) x‖ ≤
      (∑ j ∈ s, C j) * (ε ^ 3 * D₁ ^ 10) := by
  change ‖iteratedFDeriv ℝ m (fun y => ∑ j ∈ s, ε ^ (j + 3) • V j y) x‖ ≤ _
  rw [iteratedFDeriv_fun_sum_apply (fun j hj => (hV j hj).const_smul (ε ^ (j + 3)))]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  change ‖iteratedFDeriv ℝ m (fun y => (ε ^ (j + 3)) • V j y) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hV j hj), norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hε _)]
  calc
    _ ≤ ε ^ (j + 3) * (C j * D₁ ^ (8 * j + 10)) :=
      mul_le_mul_of_nonneg_left (hbound j hj) (pow_nonneg hε _)
    _ = (C j * (ε ^ 3 * D₁ ^ 10)) * (ε * D₁ ^ 8) ^ j := by
      rw [pow_add, pow_add, pow_mul, mul_pow]
      ring
    _ ≤ C j * (ε ^ 3 * D₁ ^ 10) :=
      mul_le_of_le_one_right (mul_nonneg (hC j hj)
        (mul_nonneg (pow_nonneg hε _) (pow_nonneg hD _)))
        (pow_le_one₀ (mul_nonneg hε (pow_nonneg hD _)) hscale)

/-- The averaged directional graph flux has leading order three. The
unweighted graph derivative has zero mean, including its slow component. -/
theorem angularMean_inward_corrected_flux {Q H W : PhaseSpace → ℝ}
    (hQ : ContDiff ℝ 2 Q) (hH : ContDiff ℝ 2 H) (hW : Continuous W)
    (hQp : InwardPhasePeriodic Q) (hHp : InwardPhasePeriodic H)
    (hQm : ∀ y, angularMean (fun θ => Q (θ, y)) = 0)
    (hHm : ∀ y, angularMean (fun θ => H (θ, y)) = 0)
    (ε c₀ : ℝ) (x d v w : Plane) :
    let q := fun z => fderiv ℝ Q z (d, 0)
    let B := fun z => 1 + ε ^ 2 * (Q z + c₀) + ε ^ 3 * H z
    let U := fun z => 1 + ε * q z + ε ^ 2 * W z
    let K := fun z => fderiv ℝ Q z (v, 0)
    let S := fun z => fderiv ℝ Q z (0, w) + fderiv ℝ H z (v, ε • w)
    angularMean (fun θ => U (θ, x) * fderiv ℝ B (θ, x) (v, ε • w)) =
      ε ^ 3 * angularMean (fun θ => q (θ, x) * K (θ, x)) +
      ε ^ 4 * angularMean (fun θ => q (θ, x) * S (θ, x) +
        W (θ, x) * (K (θ, x) + ε * S (θ, x))) := by
  intro q B U K S
  have hQ₁ : ContDiff ℝ 1 Q := hQ.of_le (by decide)
  have hH₁ : ContDiff ℝ 1 H := hH.of_le (by decide)
  have hder (z : PhaseSpace) : fderiv ℝ B z (v, ε • w) = ε ^ 2 * (K z + ε * S z) := by
    have hQd := (hQ₁.differentiable one_ne_zero z).hasFDerivAt
    have hHd := (hH₁.differentiable one_ne_zero z).hasFDerivAt
    have hd : HasFDerivAt B
        (ε ^ 2 • fderiv ℝ Q z + ε ^ 3 • fderiv ℝ H z) z :=
      (((hQd.add_const c₀).const_smul (ε ^ 2)).const_add 1).add (hHd.const_smul (ε ^ 3))
    rw [hd.fderiv]
    change ε ^ 2 * fderiv ℝ Q z (v, ε • w) + ε ^ 3 * fderiv ℝ H z (v, ε • w) = _
    have hsplit : fderiv ℝ Q z (v, ε • w) =
        fderiv ℝ Q z (v, 0) + ε * fderiv ℝ Q z (0, w) := by
      rw [show ((v, ε • w) : PhaseSpace) = (v, 0) + ε • (0, w) by simp,
        map_add, map_smul, smul_eq_mul]
    rw [hsplit]
    dsimp only [K, S]
    ring
  have hK : angularMean (fun θ => K (θ, x)) = 0 := by
    dsimp only [K]
    rw [angularMean_fderiv_eq_fderiv_angularMean hQ₁ hQp.first hQp.second, map_zero]
  have hSq : angularMean (fun θ => fderiv ℝ Q (θ, x) (0, w)) = 0 := by
    rw [angularMean_fderiv_snd hQ₁, funext hQm, fderiv_const_apply]
    rfl
  have hSh : angularMean (fun θ => fderiv ℝ H (θ, x) (v, ε • w)) = 0 := by
    rw [angularMean_fderiv_eq_fderiv_angularMean hH₁ hHp.first hHp.second, funext hHm,
      fderiv_const_apply]
    rfl
  have hqc := continuous_direction_slice hQ₁ x (d, 0)
  have hKc := continuous_direction_slice hQ₁ x (v, 0)
  have hSqc := continuous_direction_slice hQ₁ x (0, w)
  have hShc := continuous_direction_slice hH₁ x (v, ε • w)
  have hSc : Continuous (fun θ => S (θ, x)) := hSqc.add hShc
  have hS : angularMean (fun θ => S (θ, x)) = 0 := by
    dsimp only [S]
    rw [angularMean_add hSqc hShc, hSq, hSh, add_zero]
  have hWc := hW.comp (continuous_id.prodMk (continuous_const (y := x)))
  have hbase : Continuous (fun θ => ε ^ 2 * (K (θ, x) + ε * S (θ, x))) :=
    (continuous_const (y := ε ^ 2)).mul (hKc.add ((continuous_const (y := ε)).mul hSc))
  have hlead : Continuous (fun θ => ε ^ 3 * (q (θ, x) * K (θ, x))) :=
    (continuous_const (y := ε ^ 3)).mul (hqc.mul hKc)
  have htail : Continuous (fun θ => ε ^ 4 * (q (θ, x) * S (θ, x) +
      W (θ, x) * (K (θ, x) + ε * S (θ, x)))) :=
    (continuous_const (y := ε ^ 4)).mul ((hqc.mul hSc).add
      (hWc.mul (hKc.add ((continuous_const (y := ε)).mul hSc))))
  have heq (θ : Plane) : U (θ, x) * fderiv ℝ B (θ, x) (v, ε • w) =
      (ε ^ 2 * (K (θ, x) + ε * S (θ, x)) + ε ^ 3 * (q (θ, x) * K (θ, x))) +
        ε ^ 4 * (q (θ, x) * S (θ, x) + W (θ, x) * (K (θ, x) + ε * S (θ, x))) := by
    rw [hder]
    dsimp only [U]
    ring
  simp_rw [heq]
  have ha := angularMean_add (hbase.add hlead) htail
  simp only [phase_add] at ha
  rw [ha, angularMean_add hbase hlead]
  simp only [angularMean_const_mul]
  rw [angularMean_add (g := fun θ => ε * S (θ, x)) hKc
    ((continuous_const (y := ε)).mul hSc), angularMean_const_mul, hK, hS]
  ring

/-- In the physical projection chart the slow round operator is the rescaled
spherical Laplacian, with the chart point as radial direction. -/
theorem inwardRoundLaplacian_eq_sphereLaplacian {u : Space → ℝ}
    (hu : ContDiff ℝ ∞ u) (p y : UnitSphere) {J : ℝ}
    (hJ : 0 < J) (hy : J * dist y p < J) :
    let x := frameProjection p (J • (y : Space))
    let f := fun w => u (J⁻¹ • frameChart p J w)
    inwardRoundLaplacian J 1 f x (1, 0) (0, 1) x =
      (J ^ 2)⁻¹ * sphereLaplacian (fun z => u (z : Space)) y := by
  intro x f
  have h := inv_sq_mul_sphere_laplacian_eq_frame_chart hu p y hJ hy
  dsimp only at h
  rw [h]
  have hhem : J • (y : Space) ∈ frameChartHemisphere p J := by
    apply mem_frameChartHemisphere_of_dist_lt hJ p (sphereDilation hJ y)
    rwa [dist_sphereDilation hJ y p]
  have hf : ContDiffAt ℝ 2 f x :=
    (hu.of_le (by simp)).contDiffAt.comp x
      ((contDiffAt_frameChart p (frameProjection_mem_disk hhem)).const_smul _)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right_succ (n := 1)).differentiableAt_one
  have hs (z : Plane) : graphSecond f x z = iteratedFDeriv ℝ 2 f x ![z, z] := by
    rw [graphSecond, fderiv_clm_apply hd (differentiableAt_const z), fderiv_const_apply,
      iteratedFDeriv_two_apply]
    change fderiv ℝ f x 0 + fderiv ℝ (fderiv ℝ f) x z z = _
    rw [map_zero, zero_add]
    rfl
  simp only [inwardRoundLaplacian, hs, mul_one]
  rfl

private theorem graphSecond_add_smul {f : PhaseSpace → ℝ} (hf : ContDiff ℝ 2 f)
    (p a b : PhaseSpace) (ε : ℝ) :
    graphSecond f p (a + ε • b) = graphSecond f p a +
      2 * ε * fderiv ℝ (fun z => fderiv ℝ f z b) p a + ε ^ 2 * graphSecond f p b := by
  have hlin : (fun z => fderiv ℝ f z (a + ε • b)) =
      fun z => fderiv ℝ f z a + ε * fderiv ℝ f z b := by
    funext z
    rw [map_add, map_smul, smul_eq_mul]
  unfold graphSecond
  have hmul : ContDiff ℝ 1 (fun z => ε * fderiv ℝ f z b) :=
    contDiff_const.mul (contDiff_direction hf b)
  rw [hlin, fderiv_fun_add ((contDiff_direction hf a).differentiable one_ne_zero p)
    (hmul.differentiable one_ne_zero p),
    fderiv_const_mul ((contDiff_direction hf b).differentiable one_ne_zero p)]
  change fderiv ℝ (fun z => fderiv ℝ f z a) p (a + ε • b) +
      ε * fderiv ℝ (fun z => fderiv ℝ f z b) p (a + ε • b) = _
  rw [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    fderiv_direction_swap hf p a b]
  ring

private theorem angularMean_fast_sq_mul_time_eq_zero {Q : PhaseSpace → ℝ}
    (hQ : ContDiff ℝ 2 Q) (hp : InwardPhasePeriodic Q) (x d v : Plane) :
    angularMean (fun θ => fderiv ℝ Q (θ, x) (d, 0) * graphSecond Q (θ, x) (v, 0)) = 0 := by
  have hslice {f : PhaseSpace → ℝ} (hf : ContDiff ℝ 1 f) (θ z : Plane) :
      fderiv ℝ (fun α => f (α, x)) θ z = fderiv ℝ f (θ, x) (z, 0) :=
    congrArg (fun L : Plane →L[ℝ] ℝ => L z)
      (((hf.differentiable one_ne_zero (θ, x)).hasFDerivAt).comp θ
        (hasFDerivAt_prodMk_left θ x)).fderiv
  have hslice₁ := hslice (hQ.of_le (show (1 : ℕ∞ω) ≤ 2 by decide))
  have hslice₂ (θ : Plane) :
      graphSecond (fun α => Q (α, x)) θ v = graphSecond Q (θ, x) (v, 0) := by
    unfold graphSecond
    rw [show (fun α => fderiv ℝ (fun β => Q (β, x)) α v) =
      (fun α => fderiv ℝ Q (α, x) (v, 0)) from funext (fun α => hslice₁ α v)]
    exact hslice (contDiff_direction hQ (v, 0)) θ v
  have hz := angularMean_fderiv_mul_graphSecond_eq_zero
    (hQ.comp (contDiff_prodMk_left x)) (fun a b => hp.first a b x)
    (fun a b => hp.second a b x) d v
  change angularMean (fun θ => fderiv ℝ (fun α => Q (α, x)) θ d *
    graphSecond (fun α => Q (α, x)) θ v) = 0 at hz
  simpa only [hslice₁, hslice₂] using hz

/-- Exact expansion of the averaged velocity times the lifted graph Hessian.
The order-three fast pairing cancels, and the mixed term has coefficient two.
The slow second derivative and the lifted correction remain explicit. -/
theorem angularMean_inward_corrected_graphSecond {Q H W : PhaseSpace → ℝ}
    (hQ : ContDiff ℝ 2 Q) (hH : ContDiff ℝ 2 H) (hW : Continuous W)
    (hQp : InwardPhasePeriodic Q) (hHp : InwardPhasePeriodic H)
    (hQm : ∀ y, angularMean (fun θ => Q (θ, y)) = 0)
    (hHm : ∀ y, angularMean (fun θ => H (θ, y)) = 0)
    (ε c₀ : ℝ) (x d v w : Plane) :
    let q := fun z => fderiv ℝ Q z (d, 0)
    let B := fun z => 1 + ε ^ 2 * (Q z + c₀) + ε ^ 3 * H z
    let U := fun z => 1 + ε * q z + ε ^ 2 * W z
    let Y : PhaseSpace := (v, ε • w)
    let K₂ := fun z => graphSecond Q z (v, 0)
    let D := fun z => 2 * fderiv ℝ (fun a => fderiv ℝ Q a (0, w)) z (v, 0) +
      ε * graphSecond Q z (0, w) + graphSecond H z Y
    angularMean (fun θ => U (θ, x) * graphSecond B (θ, x) Y) =
      ε ^ 4 * angularMean (fun θ => W (θ, x) * K₂ (θ, x) + q (θ, x) * D (θ, x)) +
      ε ^ 5 * angularMean (fun θ => W (θ, x) * D (θ, x)) := by
  intro q B U Y K₂ D
  have hB : ContDiff ℝ 2 B :=
    (contDiff_const.add (contDiff_const.mul (hQ.add contDiff_const))).add
      (contDiff_const.mul hH)
  have hB₂ (p : PhaseSpace) : graphSecond B p Y =
      ε ^ 2 * graphSecond Q p Y + ε ^ 3 * graphSecond H p Y := by
    unfold graphSecond
    have h₁ (z : PhaseSpace) : fderiv ℝ B z Y =
        ε ^ 2 * fderiv ℝ Q z Y + ε ^ 3 * fderiv ℝ H z Y := by
      have hQd := (hQ.differentiable (by decide) z).hasFDerivAt
      have hHd := (hH.differentiable (by decide) z).hasFDerivAt
      have hd : HasFDerivAt B
          (ε ^ 2 • fderiv ℝ Q z + ε ^ 3 • fderiv ℝ H z) z :=
        (((hQd.add_const c₀).const_smul (ε ^ 2)).const_add 1).add (hHd.const_smul (ε ^ 3))
      rw [hd.fderiv]
      rfl
    have hQY : ContDiff ℝ 1 (fun z => ε ^ 2 * fderiv ℝ Q z Y) :=
      contDiff_const.mul (contDiff_direction hQ Y)
    have hHY : ContDiff ℝ 1 (fun z => ε ^ 3 * fderiv ℝ H z Y) :=
      contDiff_const.mul (contDiff_direction hH Y)
    rw [funext h₁, fderiv_fun_add
      (hQY.differentiable one_ne_zero p) (hHY.differentiable one_ne_zero p),
      fderiv_const_mul ((contDiff_direction hQ Y).differentiable one_ne_zero p),
      fderiv_const_mul ((contDiff_direction hH Y).differentiable one_ne_zero p)]
    rfl
  have hsplit (p : PhaseSpace) : graphSecond B p Y = ε ^ 2 * (K₂ p + ε * D p) := by
    rw [hB₂]
    have hY : (v, 0) + ε • (0, w) = Y := by simp [Y]
    have hq₂ : graphSecond Q p Y = graphSecond Q p (v, 0) +
        2 * ε * fderiv ℝ (fun z => fderiv ℝ Q z (0, w)) p (v, 0) +
          ε ^ 2 * graphSecond Q p (0, w) :=
      by simpa only [hY] using
        graphSecond_add_smul hQ p (v, 0) (0, w) ε
    rw [hq₂]
    dsimp only [K₂, D]
    ring
  have hBp : InwardPhasePeriodic B := by
    constructor
    · intro p
      dsimp only [B]
      rw [hQp.1 p, hHp.1 p]
    · intro p
      dsimp only [B]
      rw [hQp.2 p, hHp.2 p]
  have hBm : (fun y => angularMean (fun θ => B (θ, y))) = fun _ => 1 + ε ^ 2 * c₀ := by
    funext y
    dsimp only [B]
    have hQc : Continuous (fun θ => Q (θ, y)) :=
      hQ.continuous.comp (continuous_id.prodMk continuous_const)
    have hHc : Continuous (fun θ => H (θ, y)) :=
      hH.continuous.comp (continuous_id.prodMk continuous_const)
    rw [angularMean_add (f := fun θ => 1 + ε ^ 2 * (Q (θ, y) + c₀))
      (g := fun θ => ε ^ 3 * H (θ, y)) (continuous_const.add (continuous_const.mul
        (hQc.add continuous_const))) (continuous_const.mul hHc),
      angularMean_add (g := fun θ => ε ^ 2 * (Q (θ, y) + c₀)) continuous_const
        (continuous_const.mul (hQc.add continuous_const)),
      angularMean_const_mul, angularMean_const_mul,
      angularMean_add hQc (continuous_const (y := c₀)), angularMean_const, angularMean_const,
      hQm, hHm]
    ring
  -- The constant part of the graph's slow mean has zero Hessian.
  have hzero : angularMean (fun θ => graphSecond B (θ, x) Y) = 0 := by
    rw [show angularMean (fun θ => graphSecond B (θ, x) Y) = _ from
      angularMean_graphSecond_eq hB hBp.first hBp.second x v w ε,
      hBm, graphSecond]
    simp only [fderiv_const_apply]
    change ε ^ 2 * 0 = 0
    exact mul_zero _
  have hcancel : angularMean (fun θ => q (θ, x) * K₂ (θ, x)) = 0 :=
    angularMean_fast_sq_mul_time_eq_zero hQ hQp x d v
  have hqc := continuous_direction_slice (hQ.of_le (by decide)) x (d, 0)
  have hsc {f : PhaseSpace → ℝ} (hf : ContDiff ℝ 2 f) (a : PhaseSpace) :
      Continuous (fun θ => graphSecond f (θ, x) a) :=
    continuous_direction_slice (contDiff_direction hf a) x a
  have hKc := hsc hQ (v, 0)
  have hDc : Continuous (fun θ => D (θ, x)) :=
    (((continuous_const (y := (2 : ℝ))).mul
      (continuous_direction_slice (contDiff_direction hQ (0, w)) x (v, 0))).add
      ((continuous_const (y := ε)).mul (hsc hQ (0, w)))).add (hsc hH Y)
  have hWc := hW.comp (continuous_id.prodMk (continuous_const (y := x)))
  have hc₁ : Continuous (fun θ => ε ^ 3 * (q (θ, x) * K₂ (θ, x))) :=
    (continuous_const (y := ε ^ 3)).mul (hqc.mul hKc)
  have hc₂ : Continuous (fun θ => ε ^ 4 * (W (θ, x) * K₂ (θ, x) + q (θ, x) * D (θ, x))) :=
    (continuous_const (y := ε ^ 4)).mul ((hWc.mul hKc).add (hqc.mul hDc))
  have hc₃ : Continuous (fun θ => ε ^ 5 * (W (θ, x) * D (θ, x))) :=
    (continuous_const (y := ε ^ 5)).mul (hWc.mul hDc)
  have heq (θ : Plane) : U (θ, x) * graphSecond B (θ, x) Y =
      graphSecond B (θ, x) Y + ε ^ 3 * (q (θ, x) * K₂ (θ, x)) +
        ε ^ 4 * (W (θ, x) * K₂ (θ, x) + q (θ, x) * D (θ, x)) +
        ε ^ 5 * (W (θ, x) * D (θ, x)) := by
    rw [hsplit]
    dsimp only [U]
    ring
  simp_rw [heq]
  have ha₃ := angularMean_add (((hsc hB Y).add hc₁).add hc₂) hc₃
  have ha₂ := angularMean_add ((hsc hB Y).add hc₁) hc₂
  simp only [phase_add] at ha₃ ha₂
  rw [ha₃, ha₂, angularMean_add (hsc hB Y) hc₁]
  simp only [angularMean_const_mul, hzero, hcancel, mul_zero, zero_add]

/-- The normal-velocity trace and the corrected tilt give the leading
averaged product. The oscillatory leading part of the normal derivative
has mean zero. -/
theorem abs_angularMean_inward_tilt_mul_trace_sub {E U₁ Z : Plane → ℝ}
    {ε Γ C M K : ℝ} (hε : 0 ≤ ε)
    (hE : Continuous E) (hU₁ : Continuous U₁) (hZ : Continuous Z)
    (hZm : angularMean Z = 0)
    (hEclose : ∀ θ, |E θ + ε ^ 2 * Γ| ≤ C * ε ^ 3)
    (hU₁bound : angularMean (fun θ => |U₁ θ|) ≤ M)
    (htrace : ∀ θ, |U₁ θ - (-1 + Z θ)| ≤ K * ε) :
    |angularMean (fun θ => E θ * U₁ θ) - ε ^ 2 * Γ| ≤
      (C * M + |Γ| * K) * ε ^ 3 := by
  have hrepl := abs_angularMean_mul_sub_const_mul_le (c := -(ε ^ 2 * Γ)) hE hU₁
    (fun θ => by simpa only [sub_neg_eq_add] using hEclose θ) hU₁bound
  have hm := angularMean_sub_bound (g := fun θ => -1 + Z θ) hU₁
    ((continuous_const (y := (-1 : ℝ))).add hZ) htrace
  rw [angularMean_add (continuous_const (y := (-1 : ℝ))) hZ, angularMean_const, hZm,
    add_zero, sub_neg_eq_add] at hm
  have heq : angularMean (fun θ => E θ * U₁ θ) - ε ^ 2 * Γ =
      (angularMean (fun θ => E θ * U₁ θ) - (-(ε ^ 2 * Γ)) * angularMean U₁) +
        (-(ε ^ 2 * Γ)) * (angularMean U₁ + 1) := by ring
  rw [heq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (pow_nonneg hε _)]
  calc
    _ ≤ C * ε ^ 3 * M + (ε ^ 2 * |Γ|) * (K * ε) :=
      add_le_add hrepl (mul_le_mul_of_nonneg_left hm (by positivity))
    _ = _ := by ring

private theorem norm_iteratedFDeriv_unit_integral_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {F : X × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (n : ℕ) (x : X) {C : ℝ}
    (hC : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ n (fun z => F (z, t)) x‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (fun z => ∫ t in (0 : ℝ)..1, F (z, t)) x‖ ≤ C := by
  have hi := iteratedFDerivWithin_unit_intervalIntegral (F := fun z t => F (z, t))
    convex_univ uniqueDiffOn_univ hF.contDiffOn n (Set.mem_univ x)
  simp only [iteratedFDerivWithin_univ] at hi
  rw [hi]
  have hnorm : ‖∫ t in (0 : ℝ)..1, iteratedFDeriv ℝ n (fun z => F (z, t)) x‖ ≤
      C * |(1 : ℝ) - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact hC t (Set.Ioc_subset_Icc_self ht)
  simpa only [sub_zero, abs_one, mul_one] using hnorm

/-- Angular averaging contracts the bound for every fixed slow Fréchet
derivative. The bound on the slices need only hold on the integration square. -/
theorem norm_iteratedFDeriv_angularMean_slices_le {F : PhaseSpace → ℝ}
    (hF : ContDiff ℝ ∞ F) (n : ℕ) (x : Plane) {C : ℝ}
    (hC : ∀ a b : ℝ, a ∈ Set.Icc 0 (2 * Real.pi) → b ∈ Set.Icc 0 (2 * Real.pi) →
      ‖iteratedFDeriv ℝ n (fun y => F ((a, b), y)) x‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (fun y => angularMean (fun θ => F (θ, y))) x‖ ≤ C := by
  let T := 2 * Real.pi
  let g := fun p : (Plane × ℝ) × ℝ => F ((p.1.2 * T, p.2 * T), p.1.1)
  have hT : 0 < T := Real.two_pi_pos
  have hg : ContDiff ℝ ∞ g := hF.comp (by fun_prop)
  let G := fun p : Plane × ℝ => ∫ t in (0 : ℝ)..1, g (p, t)
  have hG : ContDiff ℝ ∞ G := by
    rw [← contDiffOn_univ]
    exact contDiffOn_unit_intervalIntegral (F := fun p t => g (p, t))
      convex_univ uniqueDiffOn_univ hg.contDiffOn
  have hGnorm (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      ‖iteratedFDeriv ℝ n (fun y => G (y, s)) x‖ ≤ C := by
    apply norm_iteratedFDeriv_unit_integral_le (F := fun p : Plane × ℝ => g ((p.1, s), p.2))
      (hg.comp (by fun_prop))
    intro t ht
    exact hC (s * T) (t * T)
      ⟨mul_nonneg hs.1 hT.le, by simpa only [one_mul] using mul_le_mul_of_nonneg_right hs.2 hT.le⟩
      ⟨mul_nonneg ht.1 hT.le, by simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 hT.le⟩
  have hmean : (fun y => angularMean (fun θ => F (θ, y))) =
      fun y => ∫ s in (0 : ℝ)..1, G (y, s) := by
    funext y
    have hinner (s : ℝ) :
        G (y, s) = (∫ t in (0 : ℝ)..T, F ((s * T, t), y)) / T := by
      simpa only [G, g, zero_mul, one_mul, div_eq_mul_inv, smul_eq_mul, mul_comm] using
        (intervalIntegral.integral_comp_mul_right
          (fun t => F ((s * T, t), y)) (a := 0) (b := 1) hT.ne')
    simp_rw [hinner, div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const]
    have houter := intervalIntegral.integral_comp_mul_right
      (fun s => ∫ t in (0 : ℝ)..T, F ((s, t), y)) (a := 0) (b := 1) hT.ne'
    simp only [zero_mul, one_mul, smul_eq_mul] at houter
    rw [houter]
    change (∫ s in (0 : ℝ)..T, ∫ t in (0 : ℝ)..T, F ((s, t), y)) / T ^ 2 = _
    ring
  rw [hmean]
  exact norm_iteratedFDeriv_unit_integral_le hG n x hGnorm

/-- Integration of the displaced radial derivative preserves all fixed
parameter orders. The integrand is the graph height times the departure of
the radial potential derivative from one half. -/
theorem norm_iteratedFDeriv_inward_potential_displacement_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : ℝ × X → ℝ} {A : X → ℝ} {ε M : ℝ} (hε : ε ≠ 0)
    (hG : ContDiff ℝ ∞ G) (hA : ContDiff ℝ ∞ A) (n : ℕ) (x : X)
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ n (fun y => A y *
      (deriv (fun r => G (r, y)) (1 + t * (ε ^ 2 * A y)) - 1 / 2)) x‖ ≤ M) :
    ‖iteratedFDeriv ℝ n
      (fun y => G (1 + ε ^ 2 * A y, y) - G (1, y) - ε ^ 2 * A y / 2) x‖ ≤ ε ^ 2 * M := by
  let G₀ := fun p : ℝ × X => G p - G (1, p.2) - (p.1 - 1) / 2 + 1
  have hG₀ : ContDiff ℝ ∞ G₀ := by
    dsimp only [G₀]
    fun_prop
  have hd (r : ℝ) (y : X) :
      deriv (fun s => G₀ (s, y)) r = deriv (fun s => G (s, y)) r - 1 / 2 := by
    have hslice : ContDiff ℝ ∞ (fun s => G (s, y)) := hG.comp (contDiff_id.prodMk contDiff_const)
    have hid : HasDerivAt (fun s : ℝ => (s - 1) / 2) (1 / 2) r :=
      ((hasDerivAt_id r).sub_const 1).div_const 2
    exact ((((hslice.differentiable (by simp) r).hasDerivAt.sub_const (G (1, y))).sub hid).add_const 1).deriv
  have hend : (fun y : X => (G₀ (1, y) - (1 + ε * (0 : ℝ))) / ε ^ 2) = 0 := by
    funext y
    dsimp only [G₀, Pi.zero_apply]
    ring
  have hh := norm_iteratedFDeriv_inward_trace_remainder_le hε A (fun _ => 0) G₀ hG₀ hA
    contDiff_const n x (K := 0) (M := M)
  have hnormalized := hh (by rw [hend, iteratedFDeriv_zero, Pi.zero_apply, norm_zero])
    (by simpa only [hd] using hM)
  rw [zero_add] at hnormalized
  let p := fun y => (G₀ (1 + ε ^ 2 * A y, y) - (1 + ε * (0 : ℝ))) / ε ^ 2
  have hp : ContDiff ℝ ∞ p := by
    dsimp only [p]
    fun_prop
  have hform : (fun y => G (1 + ε ^ 2 * A y, y) - G (1, y) - ε ^ 2 * A y / 2) =
      fun y => ε ^ 2 • p y := by
    funext y
    dsimp only [p, G₀, smul_eq_mul]
    field_simp [hε]
    ring
  rw [hform, iteratedFDeriv_const_smul_apply' ((hp.of_le (by simp)).contDiffAt),
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
  exact mul_le_mul_of_nonneg_left hnormalized (sq_nonneg ε)

private theorem norm_iteratedFDeriv_displacement_sum_le {D H T : Plane → ℝ}
    {n : ℕ} {x : Plane} {ε D₁ M K C : ℝ}
    (hε : 0 ≤ ε) (hD₁ : 1 ≤ D₁) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hD : ContDiff ℝ n D) (hH : ContDiff ℝ n H) (hT : ContDiff ℝ n T)
    (hd : ‖iteratedFDeriv ℝ n D x‖ ≤ ε ^ 2 * (M * ε))
    (hh : ‖iteratedFDeriv ℝ n H x‖ ≤ K)
    (ht : ‖iteratedFDeriv ℝ n T x‖ ≤ C * (ε ^ 3 * D₁ ^ 10)) :
    ‖iteratedFDeriv ℝ n (fun y => D y + (ε ^ 3 / 2) * H y + T y) x‖ ≤
      (M + K / 2 + C) * (ε ^ 3 * D₁ ^ 10) := by
  have hscale (b : ℝ) (hb : 0 ≤ b) :
      ‖iteratedFDeriv ℝ n (fun y => b * H y) x‖ ≤ b * K := by
    have hsmul := iteratedFDeriv_const_smul_apply' (x := x) (a := b) hH.contDiffAt
    simp only [smul_eq_mul] at hsmul
    rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
    exact mul_le_mul_of_nonneg_left hh hb
  have hscaled : ContDiff ℝ n (fun y => (ε ^ 3 / 2) * H y) := contDiff_const.mul hH
  have hadd : ContDiff ℝ n (fun y => D y + (ε ^ 3 / 2) * H y) := hD.add hscaled
  rw [fun_iteratedFDeriv_add hadd hT, fun_iteratedFDeriv_add hD hscaled]
  calc
    _ ≤ (ε ^ 2 * (M * ε) + (ε ^ 3 / 2) * K) + C * (ε ^ 3 * D₁ ^ 10) :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add hd (hscale (ε ^ 3 / 2) (by positivity)))) ht)
    _ = (M + K / 2) * ε ^ 3 + C * (ε ^ 3 * D₁ ^ 10) := by ring
    _ ≤ (M + K / 2) * (ε ^ 3 * D₁ ^ 10) + C * (ε ^ 3 * D₁ ^ 10) :=
      add_le_add (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right (pow_nonneg hε _) (one_le_pow₀ hD₁))
        (show 0 ≤ M + K / 2 by positivity)) le_rfl
    _ = _ := by ring

/-- The displaced mean potential has the claimed order-three error at any
fixed slow order. The two estimates entering the proof are the radial
derivative on the displacement segment and the higher potential at one. -/
theorem norm_iteratedFDeriv_inward_displaced_potential_mean_le
    {G : ℝ × PhaseSpace → ℝ} {Q H F₀ T : PhaseSpace → ℝ} {H₀ : Plane → ℝ}
    {ε D₁ c₀ Gb M K C : ℝ} (hε : 0 < ε) (hD : 1 ≤ D₁) (hM₀ : 0 ≤ M) (hK₀ : 0 ≤ K)
    (hG : ContDiff ℝ ∞ G) (hQ : ContDiff ℝ ∞ Q) (hH : ContDiff ℝ ∞ H)
    (hT : ContDiff ℝ ∞ T)
    (hmeanQ : ∀ y, angularMean (fun θ => Q (θ, y)) = 0)
    (hmeanF₀ : ∀ y, angularMean (fun θ => F₀ (θ, y)) = 0)
    (hF₀ : Continuous F₀)
    (htrace : ∀ z, G (1, z) = Gb + ε ^ 2 * (H₀ z.2 + F₀ z) + T z)
    (n : ℕ) (x : Plane) :
    let A := fun z => Q z + c₀ + ε * H z
    (∀ θ : Plane, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ n (fun y => A (θ, y) *
        (deriv (fun r => G (r, (θ, y))) (1 + t * (ε ^ 2 * A (θ, y))) - 1 / 2)) x‖ ≤
        M * ε) →
    (∀ θ : Plane, ‖iteratedFDeriv ℝ n (fun y => H (θ, y)) x‖ ≤ K) →
    (∀ θ : Plane, ‖iteratedFDeriv ℝ n (fun y => T (θ, y)) x‖ ≤ C * (ε ^ 3 * D₁ ^ 10)) →
    ‖iteratedFDeriv ℝ n (fun y =>
      angularMean (fun θ => G (1 + ε ^ 2 * (Q (θ, y) + c₀) + ε ^ 3 * H (θ, y), (θ, y))) -
        (Gb + ε ^ 2 * (H₀ y + c₀ / 2))) x‖ ≤ (M + K / 2 + C) * (ε ^ 3 * D₁ ^ 10) := by
  intro A hseg hHbound hTbound
  let D := fun z : PhaseSpace => G (1 + ε ^ 2 * A z, z) - G (1, z) - ε ^ 2 * A z / 2
  let r := fun z : PhaseSpace => D z + (ε ^ 3 / 2) * H z + T z
  have hA : ContDiff ℝ ∞ A :=
    (hQ.add contDiff_const).add (contDiff_const.mul hH)
  have hD' : ContDiff ℝ ∞ D := by dsimp only [D]; fun_prop
  have hr : ContDiff ℝ ∞ r := by dsimp only [r]; fun_prop
  have hmean (y : Plane) :
      angularMean (fun θ => G (1 + ε ^ 2 * (Q (θ, y) + c₀) + ε ^ 3 * H (θ, y), (θ, y))) -
        (Gb + ε ^ 2 * (H₀ y + c₀ / 2)) = angularMean (fun θ => r (θ, y)) := by
    have hp (θ : Plane) :
        G (1 + ε ^ 2 * (Q (θ, y) + c₀) + ε ^ 3 * H (θ, y), (θ, y)) =
          (Gb + ε ^ 2 * (H₀ y + c₀ / 2)) +
            (ε ^ 2 * F₀ (θ, y) + (ε ^ 2 / 2) * Q (θ, y)) + r (θ, y) := by
      rw [show 1 + ε ^ 2 * (Q (θ, y) + c₀) + ε ^ 3 * H (θ, y) =
        1 + ε ^ 2 * A (θ, y) by dsimp only [A]; ring]
      dsimp only [r, D]
      rw [htrace]
      dsimp only [A]
      ring
    have hs : Continuous (fun θ : Plane => (θ, y)) := continuous_id.prodMk continuous_const
    have hFc := hF₀.comp hs
    have hQc := hQ.continuous.comp hs
    have hf : Continuous (fun θ => ε ^ 2 * F₀ (θ, y)) := continuous_const.mul hFc
    have hq : Continuous (fun θ => (ε ^ 2 / 2) * Q (θ, y)) := continuous_const.mul hQc
    have ha := angularMean_add
      ((continuous_const (y := Gb + ε ^ 2 * (H₀ y + c₀ / 2))).add (hf.add hq))
      (hr.continuous.comp hs)
    have hb := angularMean_add
      (continuous_const (y := Gb + ε ^ 2 * (H₀ y + c₀ / 2))) (hf.add hq)
    simp only [phase_add, Function.comp_def] at ha hb
    simp_rw [hp]
    rw [ha, hb, angularMean_add hf hq, angularMean_const_mul, angularMean_const_mul,
      angularMean_const, hmeanF₀, hmeanQ]
    ring
  rw [funext hmean]
  refine norm_iteratedFDeriv_angularMean_slices_le hr n x fun a b _ _ => ?_
  let θ : Plane := (a, b)
  let S := fun y : Plane => (θ, y)
  have hS : ContDiff ℝ ∞ S := contDiff_const.prodMk contDiff_id
  have hDslice : ContDiff ℝ n (fun y => D (S y)) := (hD'.comp hS).of_le (by simp)
  have hHslice : ContDiff ℝ n (fun y => H (S y)) := (hH.comp hS).of_le (by simp)
  have hTslice : ContDiff ℝ n (fun y => T (S y)) := (hT.comp hS).of_le (by simp)
  have hd : ‖iteratedFDeriv ℝ n (fun y => D (S y)) x‖ ≤ ε ^ 2 * (M * ε) :=
    norm_iteratedFDeriv_inward_potential_displacement_le (G := fun p => G (p.1, S p.2))
      hε.ne' (hG.comp (contDiff_fst.prodMk (hS.comp contDiff_snd))) (hA.comp hS) n x (hseg θ)
  exact norm_iteratedFDeriv_displacement_sum_le hε.le hD hM₀ hK₀
    hDslice hHslice hTslice hd (hHbound θ) (hTbound θ)

/-- Combining the frozen normalized Hessian coefficient with the mixed
terms yields the cubic functional and minus one quarter of the leading
slow flux divergence. -/
theorem inward_cubic_coefficient_sub_flux (N : ℕ) (Λ c : ℝ)
    {Q H : PhaseSpace → ℝ} (hQ : ContDiff ℝ 2 Q) (hH : ContDiff ℝ 2 H)
    (hQp : InwardPhasePeriodic Q) (hHp : InwardPhasePeriodic H) (x : Plane) :
    let d := angularTime N
    let v₁ := angularX N Λ
    let v₂ := angularY N Λ
    let q := fun z => fderiv ℝ Q z (d, 0)
    let V := fun (v : Plane) (y : Plane) =>
      angularMean (fun θ => q (θ, y) * fderiv ℝ Q (θ, y) (v, 0))
    let divFlux := fderiv ℝ (V v₁) x (1, 0) + fderiv ℝ (V v₂) x (0, 1)
    let Qx := fun θ => Q (θ, x)
    let Hx := fun θ => H (θ, x)
    let qx := fun θ => fderiv ℝ Qx θ d
    let K₂ := fun (f : Plane → ℝ) θ => graphSecond f θ v₁ + graphSecond f θ v₂
    let W := fun θ => qx θ ^ 2 - Qx θ + fderiv ℝ Hx θ d -
      planarNormSq (fderiv ℝ Qx θ v₁, fderiv ℝ Qx θ v₂) / 4 + c
    let mixed (v w : Plane) := angularMean (fun θ => q (θ, x) *
      fderiv ℝ (fun z => fderiv ℝ Q z (0, w)) (θ, x) (v, 0))
    (1 / 4) * angularMean (fun θ => W θ * K₂ Qx θ + qx θ * K₂ Hx θ) +
      ((mixed v₁ (1, 0) + mixed v₂ (0, 1)) / 2 - divFlux / 2) =
      angularFunctional N Λ Qx - divFlux / 4 := by
  intro d v₁ v₂ q V divFlux Qx Hx qx K₂ W mixed
  have hfrozen :
      (1 / 4) * angularMean (fun θ => W θ * K₂ Qx θ + qx θ * K₂ Hx θ) =
        angularFunctional N Λ Qx :=
    angularMean_cubic_coefficient_eq_angularFunctional N Λ c
      (hQ.comp (contDiff_prodMk_left x)) (hH.comp (contDiff_prodMk_left x))
      (fun a b => hQp.first a b x) (fun a b => hQp.second a b x)
      (fun a b => hHp.first a b x) (fun a b => hHp.second a b x)
  have hmixed : (mixed v₁ (1, 0) + mixed v₂ (0, 1)) / 2 - divFlux / 2 = -divFlux / 4 :=
    inward_mixed_laplacian_sub_flux hQ hQp x d v₁ v₂
  rw [hfrozen, hmixed, sub_eq_add_neg, neg_div]

end NLW
