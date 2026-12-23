module

public import NLW.Acoustic.GraphTrialResidual
public import NLW.Acoustic.GraphTrialTaylorCoefficients
public import NLW.Scalar.TrialGraphCutoff
public import NLW.Scalar.TrialSmoothedProfile

import NLW.Acoustic.FullWave
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Evaluation of the trial graph and its independent-angle residual -/

public section

open Function Filter Set ContinuousLinearMap
open scoped ContDiff Topology BigOperators RealInnerProductSpace

namespace NLW

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ

section FastChain

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private noncomputable def direction (D : X → X) (F : X → ℝ) (x : X) :=
  fderiv ℝ F x (D x)

private theorem fderiv_slice (F : X × ℝ → ℝ) {x : X} {r : ℝ}
    (hF : DifferentiableAt ℝ F (x, r)) (v : X) :
    fderiv ℝ (fun y ↦ F (y, r)) x v = fderiv ℝ F (x, r) (v, 0) := by
  rw [show fderiv ℝ (fun y ↦ F (y, r)) x = _ from
    (hF.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const r x))).fderiv]
  rfl

private theorem deriv_slice (F : X × ℝ → ℝ) {x : X} {r : ℝ}
    (hF : DifferentiableAt ℝ F (x, r)) :
    deriv (fun s ↦ F (x, s)) r = fderiv ℝ F (x, r) (0, 1) := by
  rw [← fderiv_apply_one_eq_deriv]
  rw [show fderiv ℝ (fun s ↦ F (x, s)) r = _ from
    (hF.hasFDerivAt.comp r ((hasFDerivAt_const x r).prodMk (hasFDerivAt_id r))).fderiv]
  rfl

private theorem second_direction {D : X → X} {F : X → ℝ} {x : X}
    (hD : DifferentiableAt ℝ D x) (hF : ContDiffAt ℝ ∞ F x) :
    direction D (direction D F) x =
      secondDifferential F x (D x) (D x) + fderiv ℝ F x (fderiv ℝ D x (D x)) := by
  unfold direction secondDifferential
  rw [show fderiv ℝ (fun y ↦ fderiv ℝ F y (D y)) x = _ from
    ((hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.clm_apply
      hD.hasFDerivAt |>.fderiv]
  simp only [add_apply, flip_apply]
  ac_rfl

private theorem fast_slice_jets {F : X × ℝ → ℝ} {x : X} {r : ℝ}
    (hF : ContDiffAt ℝ ∞ F (x, r)) :
    let B := fun y ↦ deriv (fun s ↦ F (y, s)) r
    (∀ v, secondDifferential F (x, r) (v, 0) (0, 1) = fderiv ℝ B x v) ∧
    secondDifferential F (x, r) (0, 1) (0, 1) =
      deriv (fun s ↦ deriv (fun t ↦ F (x, t)) s) r := by
  dsimp only
  let L := ContinuousLinearMap.apply ℝ ℝ ((0, 1) : X × ℝ)
  let G := fun q : X × ℝ ↦ L (fderiv ℝ F q)
  have hG : ContDiffAt ℝ ∞ G (x, r) :=
    L.contDiff.contDiffAt.comp _ (hF.fderiv_right (by simp))
  have hG' : fderiv ℝ G (x, r) = L.comp (fderiv ℝ (fderiv ℝ F) (x, r)) :=
    L.fderiv_comp_left ((hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
  have heq : (fun q : X × ℝ ↦ deriv (fun s ↦ F (q.1, s)) q.2) =ᶠ[𝓝 (x, r)] G :=
    ((hF.of_le (by simp) : ContDiffAt ℝ 1 F (x, r)).eventually (by simp)).mono
      fun q hq ↦ deriv_slice F (hq.differentiableAt (by simp))
  have h₁ := heq.comp_tendsto ((continuous_id.prodMk continuous_const).continuousAt
    (x := x) : ContinuousAt (fun y : X ↦ (y, r)) x)
  have h₂ := heq.comp_tendsto ((continuous_const.prodMk continuous_id).continuousAt
    (x := r) : ContinuousAt (fun s : ℝ ↦ (x, s)) r)
  change (fun y ↦ deriv (fun s ↦ F (y, s)) r) =ᶠ[𝓝 x] (fun y ↦ G (y, r)) at h₁
  change (fun s ↦ deriv (fun t ↦ F (x, t)) s) =ᶠ[𝓝 r] (fun s ↦ G (x, s)) at h₂
  constructor
  · intro v
    rw [h₁.fderiv_eq, fderiv_slice G (hG.differentiableAt (by simp)), hG']
    rfl
  · rw [h₂.deriv_eq, deriv_slice G (hG.differentiableAt (by simp)), hG']
    rfl

private theorem slow_slice_second {F : X × ℝ → ℝ} {x : X} {r : ℝ}
    (hF : ContDiffAt ℝ ∞ F (x, r)) (v : X) :
    secondDifferential F (x, r) (v, 0) (v, 0) =
      secondDifferential (fun y ↦ F (y, r)) x v v := by
  let L := ContinuousLinearMap.apply ℝ ℝ ((v, 0) : X × ℝ)
  let G := fun q : X × ℝ ↦ L (fderiv ℝ F q)
  have hG : ContDiffAt ℝ ∞ G (x, r) :=
    L.contDiff.contDiffAt.comp _ (hF.fderiv_right (by simp))
  have heq : (fun y ↦ fderiv ℝ (fun u ↦ F (u, r)) y v) =ᶠ[𝓝 x] (fun y ↦ G (y, r)) := by
    have h := ((hF.of_le (by simp) : ContDiffAt ℝ 1 F (x, r)).eventually (by simp))
    filter_upwards [((continuous_id.prodMk continuous_const).continuousAt
      (x := x) : ContinuousAt (fun y : X ↦ (y, r)) x).eventually h] with y hy
    exact fderiv_slice F (hy.differentiableAt (by simp)) v
  have hs (f : X → ℝ) (hf : ContDiffAt ℝ ∞ f x) :
      secondDifferential f x v v = fderiv ℝ (fun y ↦ fderiv ℝ f y v) x v := by
    unfold secondDifferential
    change _ = fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ f) x v
    rw [(ContinuousLinearMap.apply ℝ ℝ v).fderiv_comp_left
      ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))]
    rfl
  have hFr : ContDiffAt ℝ ∞ (fun y ↦ F (y, r)) x :=
    hF.comp x (contDiffAt_id.prodMk contDiffAt_const)
  rw [hs _ hFr, heq.fderiv_eq,
    fderiv_slice G (hG.differentiableAt (by simp)),
    show fderiv ℝ G (x, r) = _ from
      L.fderiv_comp_left ((hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))]
  rfl

private theorem second_direction_fast {D : X → X} {F : X × ℝ → ℝ} {θ : X → ℝ} {x : X}
    (hD : DifferentiableAt ℝ D x) (hθ : ContDiffAt ℝ ∞ θ x)
    (hF : ContDiffAt ℝ ∞ F (x, θ x)) :
    let r := θ x
    let B := fun y ↦ deriv (fun s ↦ F (y, s)) r
    direction D (direction D (fun y ↦ F (y, θ y))) x =
      direction D (direction D (fun y ↦ F (y, r))) x +
      2 * direction D θ x * direction D B x +
      direction D θ x ^ 2 * deriv (fun s ↦ deriv (fun t ↦ F (x, t)) s) r +
      direction D (direction D θ) x * B x := by
  dsimp only
  have hfr : ContDiffAt ℝ ∞ (fun y ↦ F (y, θ x)) x :=
    hF.comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hfc : ContDiffAt ℝ ∞ (fun y ↦ F (y, θ y)) x :=
    hF.comp x (contDiffAt_id.prodMk hθ)
  rw [second_direction hD hfc, second_direction hD hfr, second_direction hD hθ,
    second_differential_profile_graph (hF.of_le (by simp)) (hθ.of_le (by simp)),
    slow_slice_second hF, (fast_slice_jets hF).1, (fast_slice_jets hF).2,
    ← deriv_slice F (hF.differentiableAt (by simp))]
  let w := fderiv ℝ D x (D x)
  have hc : fderiv ℝ (fun y ↦ F (y, θ y)) x w =
      fderiv ℝ F (x, θ x) (w, fderiv ℝ θ x w) := by
    rw [show fderiv ℝ (fun y ↦ F (y, θ y)) x = _ from
      ((hF.differentiableAt (by simp)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).prodMk (hθ.differentiableAt (by simp)).hasFDerivAt)).fderiv]
    rfl
  rw [hc, fderiv_slice F (hF.differentiableAt (by simp)),
    show (w, fderiv ℝ θ x w) = (w, 0) + fderiv ℝ θ x w • ((0, 1) : X × ℝ) by simp,
    map_add, map_smul, ← deriv_slice F (hF.differentiableAt (by simp))]
  simp only [direction, smul_eq_mul]
  ring

end FastChain

section Independent

private theorem trace_add (f g : ST → ℝ) :
    graphWaveTrace (fun v ↦ f v + g v) = graphWaveTrace f + graphWaveTrace g :=
  map_add graphWaveTrace f g

private theorem trace_mul (c : ℝ) (f : ST → ℝ) :
    graphWaveTrace (fun v ↦ c * f v) = c * graphWaveTrace f :=
  map_smul graphWaveTrace c f

private theorem contDiff_fastPhase (h δ : ℝ) : ContDiff ℝ ∞ (acousticFastPhase h δ) := by
  change ContDiff ℝ ∞ (fun a ↦ acousticFastPhase h δ a)
  by_cases hd : δ = 0
  · simp only [acousticFastPhase, ite_eq_left hd]
    exact contDiff_id.div_const h
  · simp only [acousticFastPhase, ite_eq_right hd]
    exact (contDiff_const.mul contDiff_id).exp.div_const (δ * h)

private theorem direction_mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : X → X} {F G : X → ℝ} {x : X} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    direction D (fun y ↦ F y * G y) x =
      F x * direction D G x + G x * direction D F x := by
  unfold direction
  rw [show fderiv ℝ (fun y ↦ F y * G y) x = _ from (hF.hasFDerivAt.mul hG.hasFDerivAt).fderiv]
  rfl

private theorem independent_angle_wave {p : ℕ} {h δ : ℝ} (hh : 0 < h)
    {ψ : Point → ℝ} {V : ℝ → Point → ℝ} {q : Point}
    (hψ : ContDiffAt ℝ ∞ ψ q)
    (hs : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0))) ψ q ≠ 0)
    (hm : 0 < graphTrialMassSq δ ψ q) (hH : q.2 = acousticScale h δ q.1.1)
    (hV : ContDiffAt ℝ ∞ (fun w : Point × ℝ ↦ V w.2 w.1)
      (q, acousticFastPhase h δ q.1.1)) :
    let θ := fun w : Point ↦ acousticFastPhase h δ w.1.1
    let A := graphTrialRegularAmplitude (2 / ((p : ℝ) - 1)) δ ψ
    graphTrialResidual p δ ψ V (θ q) q =
      q.2 ^ 2 * graphTrialWave δ ψ (fun w ↦ A w * V (θ w) w) q /
        (graphTrialMassSq δ ψ q * A q) + V (θ q) q ^ p := by
  dsimp only
  let α := 2 / ((p : ℝ) - 1)
  let θ := fun w : Point ↦ acousticFastPhase h δ w.1.1
  let A := graphTrialRegularAmplitude α δ ψ
  let M := graphTrialMassSq δ ψ
  let H := fun w : Point ↦ acousticScale h δ w.1.1
  let J := fun w ↦ Real.log (M w)
  let t := fun w : Point ↦ w.1.1
  let X := graphTrialVector δ ψ
  let B := fun w ↦ deriv (fun s ↦ V s w) (θ q)
  let C := deriv (fun s ↦ deriv (fun u ↦ V u q) s) (θ q)
  let F := fun w : Point × ℝ ↦ A w.1 * V w.2 w.1
  have hX (v : ST) := contDiffAt_graphTrialVector hψ hs v
  have ht : ContDiff ℝ ∞ t := contDiff_fst.comp contDiff_fst
  have htD (v : ST) (w : Point) : direction (X v) t w = (X v w).1.1 := by
    unfold direction
    rw [show fderiv ℝ t w = _ from
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := w.1)).comp w (hasFDerivAt_fst (𝕜 := ℝ) (p := w))).fderiv]
    rfl
  have hM : ContDiffAt ℝ ∞ M q := by
    have h (v : ST) : ContDiffAt ℝ ∞ (fun w ↦ (X v w).1.1 ^ 2) q :=
      ((hX v).fst.fst).pow 2
    exact (h (1, 0)).sub (ContDiffAt.sum fun i _ ↦ h (0, EuclideanSpace.basisFun (Fin 3) ℝ i))
  have hJ : ContDiffAt ℝ ∞ J q := hM.log hm.ne'
  have hA : ContDiffAt ℝ ∞ A q :=
    (contDiffAt_const.mul ((hJ.div_const 2).add
      (contDiffAt_const.mul ht.contDiffAt))).exp
  have hAF : ContDiffAt ℝ ∞ (fun w : Point × ℝ ↦ A w.1) (q, θ q) :=
    hA.comp (f := Prod.fst) (g := A) (q, θ q) contDiffAt_fst
  have hF : ContDiffAt ℝ ∞ F (q, θ q) := hAF.mul hV
  have hθ : ContDiff ℝ ∞ θ := (contDiff_fastPhase h δ).comp ht
  have hfreq : ∀ w, (H w)⁻¹ = Real.exp (δ * w.1.1) / h := by
    intro w
    simp only [H, acousticScale, neg_mul, Real.exp_neg, mul_inv_rev, inv_inv, div_eq_mul_inv]
  have hfreq' (v : ST) : direction (X v) (fun w ↦ (H w)⁻¹) q =
      δ * (H q)⁻¹ * (X v q).1.1 := by
    have hd := (((ht.differentiable (by simp) q).hasFDerivAt.const_mul δ).exp).const_mul h⁻¹
    have he : (fun w ↦ (H w)⁻¹) = fun w ↦ h⁻¹ * Real.exp (δ * t w) :=
      funext fun w ↦ (hfreq w).trans (by rw [div_eq_inv_mul])
    unfold direction
    rw [he, hd.fderiv, hfreq q]
    change h⁻¹ * (Real.exp (δ * t q) * (δ * fderiv ℝ t q (X v q))) = _
    rw [show fderiv ℝ t q (X v q) = (X v q).1.1 from htD v q]
    ring
  have hθ₁ (v : ST) (w : Point) : direction (X v) θ w =
      (H w)⁻¹ * direction (X v) t w := by
    unfold direction
    rw [show fderiv ℝ θ w = _ from
      ((hasDerivAt_acoustic_fast_phase (δ := δ) hh (t w)).comp_hasFDerivAt w
        (ht.differentiable (by simp) w).hasFDerivAt).fderiv]
    rfl
  have hθ₂ (v : ST) : direction (X v) (direction (X v) θ) q =
      (H q)⁻¹ * (direction (X v) (direction (X v) t) q + δ * (X v q).1.1 ^ 2) := by
    have hd : DifferentiableAt ℝ (fun w ↦ (H w)⁻¹) q := by
      simp_rw [hfreq]
      exact ((((contDiff_const.mul ht).exp).div_const h).differentiable (by simp)) q
    have ht' : DifferentiableAt ℝ (direction (X v) t) q :=
      (((ht.contDiffAt.fderiv_right (m := ∞) (by simp)).clm_apply (hX v)).differentiableAt (by simp))
    rw [show direction (X v) θ = _ from funext (hθ₁ v), direction_mul hd ht', hfreq', htD]
    ring
  have hAd (v : ST) :
      direction (X v) A q = A q * α * (direction (X v) J q / 2 + δ * (X v q).1.1) := by
    have hd := (((hJ.differentiableAt (by simp)).hasFDerivAt.const_mul (2 : ℝ)⁻¹).add
      ((ht.differentiable (by simp) q).hasFDerivAt.const_mul δ)).const_mul α |>.exp
    unfold direction
    have hAe : A = (fun y ↦ Real.exp (α * ((fun y ↦ (2 : ℝ)⁻¹ * J y) + fun y ↦ δ * t y) y)) :=
      funext fun y ↦ by simp only [A, graphTrialRegularAmplitude, J, M, t, Pi.add_apply, div_eq_inv_mul]
    rw [show fderiv ℝ A q = A q • α • ((2 : ℝ)⁻¹ • fderiv ℝ J q + δ • fderiv ℝ t q) by
      rw [hAe, hd.fderiv]]
    simp only [smul_apply, add_apply, smul_eq_mul]
    rw [show fderiv ℝ t q (X v q) = _ from htD v q]
    ring
  have hB : DifferentiableAt ℝ B q := by
    let L := ContinuousLinearMap.apply ℝ ℝ ((0, 1) : Point × ℝ)
    have hloc : B =ᶠ[𝓝 q] (fun w ↦ L (fderiv ℝ (fun b : Point × ℝ ↦ V b.2 b.1) (w, θ q))) := by
      have he := ((hV.of_le (by simp) : ContDiffAt ℝ 1 _ _).eventually (by simp))
      filter_upwards [((continuous_id.prodMk continuous_const).continuousAt
        (x := q) : ContinuousAt (fun y : Point ↦ (y, θ q)) q).eventually he] with w hw
      exact deriv_slice _ (hw.differentiableAt (by simp))
    have hL : ContDiffAt ℝ ∞ (fun b : Point × ℝ ↦ L (fderiv ℝ (fun w ↦ V w.2 w.1) b))
        (q, θ q) := L.contDiff.contDiffAt.comp _ (hV.fderiv_right (m := ∞) (by simp))
    have hLs : ContDiffAt ℝ ∞ (fun w ↦ L (fderiv ℝ (fun b ↦ V b.2 b.1) (w, θ q))) q :=
      hL.comp (f := fun w ↦ (w, θ q))
        (g := fun b ↦ L (fderiv ℝ (fun w ↦ V w.2 w.1) b)) q
        (contDiffAt_id.prodMk contDiffAt_const)
    exact (hLs.differentiableAt (by simp)).congr_of_eventuallyEq hloc
  have hBF : (fun w ↦ deriv (fun s ↦ F (w, s)) (θ q)) = fun w ↦ A w * B w :=
    funext fun w ↦ deriv_const_mul_field (v := fun s ↦ V s w) (A w)
  have hCF : deriv (fun s ↦ deriv (fun u ↦ F (q, u)) s) (θ q) = A q * C := by
    simp_rw [show ∀ s, deriv (fun u ↦ F (q, u)) s = A q * deriv (fun u ↦ V u q) s from
      fun s ↦ deriv_const_mul_field (v := fun u ↦ V u q) (x := s) (A q)]
    exact deriv_const_mul_field (v := fun s ↦ deriv (fun u ↦ V u q) s) (A q)
  have hpoint (v : ST) :
      direction (X v) (direction (X v) (fun w ↦ F (w, θ w))) q =
        direction (X v) (direction (X v) (fun w ↦ F (w, θ q))) q +
        (2 * (H q)⁻¹ * A q) * ((X v q).1.1 * direction (X v) B q) +
        ((H q)⁻¹ ^ 2 * A q * C) * (X v q).1.1 ^ 2 +
        ((H q)⁻¹ * A q * B q) *
          (direction (X v) (direction (X v) t) q +
            α * ((X v q).1.1 * direction (X v) J q) +
            ((1 + 2 * α) * δ) * (X v q).1.1 ^ 2) := by
    rw [second_direction_fast ((hX v).differentiableAt (by simp)) hθ.contDiffAt hF]
    dsimp only
    rw [congrFun hBF q, hBF, hCF, hθ₁, hθ₂, direction_mul (hA.differentiableAt (by simp)) hB, hAd, htD]
    ring
  have htrace : graphTrialWave δ ψ (fun w ↦ A w * V (θ w) w) q =
      graphTrialWave δ ψ (fun w ↦ A w * V (θ q) w) q +
      (2 * (H q)⁻¹ * A q) * graphTrialPhasePair δ ψ B q +
      ((H q)⁻¹ ^ 2 * A q * C) * M q +
      ((H q)⁻¹ * A q * B q) *
        (graphTrialWave δ ψ t q + α * graphTrialPhasePair δ ψ J q +
          ((1 + 2 * α) * δ) * M q) := by
    unfold graphTrialWave graphTrialPhasePair
    change graphWaveTrace (fun v ↦ direction (X v) (direction (X v) (fun w ↦ F (w, θ w))) q) = _
    rw [funext hpoint]
    simp only [trace_add, trace_mul]
    rfl
  have algebra (k m a b c Z d W L J β η : ℝ)
      (hk : k ≠ 0) (hm : m ≠ 0) (ha : a ≠ 0) :
      c + Z + k * (2 * (d / m) + ((L + β * J) / m + (1 + 2 * β) * η) * b) +
        k * (k * (W / (m * a))) =
      k ^ 2 * (W + (2 * k⁻¹ * a) * d + (k⁻¹ ^ 2 * a * c) * m +
        (k⁻¹ * a * b) * (L + β * J + ((1 + 2 * β) * η) * m)) / (m * a) + Z := by
    field_simp
    ring
  change C + V (θ q) q ^ p + q.2 * (2 * (graphTrialPhasePair δ ψ B q / M q) +
    ((graphTrialWave δ ψ t q + α * graphTrialPhasePair δ ψ J q) / M q +
    (1 + 2 * α) * δ) * B q) +
    q.2 * (q.2 * (graphTrialWave δ ψ (fun w ↦ A w * V (θ q) w) q / (M q * A q))) =
      q.2 ^ 2 * graphTrialWave δ ψ (fun w ↦ A w * V (θ w) w) q / (M q * A q) + V (θ q) q ^ p
  rw [htrace, show H q = q.2 from hH.symm]
  exact algebra _ _ _ _ _ _ _ _ _ _ _ _
    (hH ▸ (mul_pos hh (Real.exp_pos _)).ne') hm.ne' (Real.exp_ne_zero _)

end Independent

section Pullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Extended" => (E × ℝ × ℝ) × ST

/-- Pull back the slow angles at a fixed fast angle and independent scale. -/
@[expose] noncomputable def graphTrialProfileOrbit (rate : E) (θ : ℝ) (q : Point) : Extended :=
  ((q.1.1 • rate, q.2, θ), q.1)

/-- Patch the clocked smoothed displacement to the reference on the early-time collar. -/
@[expose] noncomputable def graphTrialPatched (h δ : ℝ) (ref : ST → ℝ) (ψ : Point → ℝ) :
    ST → ℝ :=
  fun z ↦ ref z + trialGraphPerturbation (ψ ∘ graphTrialClockRestriction h δ - ref) z

private theorem contDiff_trialRestriction (h δ : ℝ) :
    ContDiff ℝ ∞ (graphTrialClockRestriction h δ) :=
  contDiff_id.prodMk (contDiff_const.mul ((contDiff_const.mul contDiff_fst).exp))

private theorem fderiv_trialRestriction (h δ : ℝ) (z v : ST) :
    fderiv ℝ (graphTrialClockRestriction h δ) z v =
      (v, -δ * v.1 * (graphTrialClockRestriction h δ z).2) := by
  have hd := (hasFDerivAt_id (𝕜 := ℝ) z).prodMk
    ((((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).const_mul (-δ)).exp).const_mul h)
  rw [show fderiv ℝ (graphTrialClockRestriction h δ) z = _ from hd.fderiv]
  change (v, h * (Real.exp (-δ * z.1) * (-δ * v.1))) = (v, -δ * v.1 * (h * Real.exp (-δ * z.1)))
  congr 1
  ring

private theorem eq_fderiv_of_eqOn {s : Set ST} (hu : UniqueDiffOn ℝ s)
    {F G : ST → ℝ} (h : EqOn F G s) {z : ST} (hz : z ∈ s)
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    fderiv ℝ F z = fderiv ℝ G z := by
  rw [← hF.fderivWithin (hu z hz), ← hG.fderivWithin (hu z hz), fderivWithin_congr' h hz]

private theorem graphTrialSlope_restrict {h δ : ℝ} {ψ : Point → ℝ} {z : ST}
    (hψ : DifferentiableAt ℝ ψ (graphTrialClockRestriction h δ z)) :
    1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0))) ψ
      (graphTrialClockRestriction h δ z) =
      phaseGraphSlope 1 (ψ ∘ graphTrialClockRestriction h δ) z := by
  unfold phaseGraphSlope acousticFieldDeriv
  rw [one_mul, fderiv_comp z hψ ((contDiff_trialRestriction h δ).differentiable (by simp) z),
    ContinuousLinearMap.comp_apply, fderiv_trialRestriction]
  simp only [trialClockField, mul_one]

private theorem clock_residual_eq_wave {p : ℕ} (rate : E) {h δ : ℝ} (hh : 0 < h)
    {g : ST → ℝ} {V : Extended → ℝ} {z : ST} {s : Set ST} (hs : IsOpen s) (hz : z ∈ s)
    (hg : ContDiffOn ℝ ∞ g s)
    (hw : ∀ y ∈ s, phaseGraphSlope 1 g y ≠ 0)
    (hU : ∀ y ∈ s, ContDiffAt ℝ ∞ (fun r : Extended ↦ graphTrialAmplitude p g h δ r.2 * V r)
      (graphTrialClock rate h δ y)) :
    graphTrialClockResidual p rate h δ g V (graphTrialClock rate h δ z) =
      acousticScale h δ z.1 ^ 2 * graphWaveOperator g
        (fun y ↦ graphTrialAmplitude p g h δ y * V (graphTrialClock rate h δ y)) z /
        (physicalGraphMass g z ^ 2 * graphTrialAmplitude p g h δ z) +
      V (graphTrialClock rate h δ z) ^ p := by
  let q := graphTrialClock rate h δ z
  let A := graphTrialAmplitude p g h δ
  let U := fun r : Extended ↦ A r.2 * V r
  let D := graphTrialScaledDerivative rate δ g
  let H := acousticScale h δ z.1
  have he (v : ST) : D v (D v U) q +
      δ * H * (graphPhysicalVector g v z).1 * D v U q =
      H ^ 2 * graphPhysicalDerivative g v (graphPhysicalDerivative g v (U ∘ graphTrialClock rate h δ)) z :=
    graphTrial_scaled_second_chain rate hh v hs hg hw hU hz
  change graphWaveTrace (fun v ↦ D v (D v U) q +
      δ * H * (graphPhysicalVector g v z).1 * D v U q) /
      (physicalGraphMass g z ^ 2 * A z) + V q ^ p = _
  rw [funext he, trace_mul]
  rfl

private theorem graph_wave_const_mul {g U : ST → ℝ} {z : ST} (c : ℝ) :
    graphWaveOperator g (fun y ↦ c * U y) z = c * graphWaveOperator g U z := by
  have he (v : ST) (U : ST → ℝ) :
      graphPhysicalDerivative g v (fun y ↦ c * U y) =
        fun y ↦ c * graphPhysicalDerivative g v U y := by
    funext y
    change fderiv ℝ (fun y ↦ c * U y) y (graphPhysicalVector g v y) = _
    rw [show (fun y ↦ c * U y) = c • U from rfl, fderiv_const_smul_field]
    rfl
  change graphWaveTrace (fun v ↦ graphPhysicalDerivative g v
    (graphPhysicalDerivative g v (fun y ↦ c * U y)) z) = _
  simp_rw [he]
  rw [trace_mul]
  rfl

private theorem patched_eqOn {h δ : ℝ} (ref : ST → ℝ) (ψ : Point → ℝ) :
    EqOn (graphTrialPatched h δ ref ψ) (ψ ∘ graphTrialClockRestriction h δ)
      (Ici (0 : ℝ) ×ˢ (univ : Set Space)) := by
  intro z hz
  rw [graphTrialPatched, trialGraphPerturbation_eq_self _ hz.1]
  exact add_sub_cancel _ _

/-- On the closed nonnegative-time cylinder, the smoothed independent-scale and
independent-angle residual evaluates to the clock residual for the patched graph.
The slow orbit is inserted before taking the lifted derivatives. -/
theorem graphTrialResidual_eq_clockResidual
    {p : ℕ} (rate : E) {h δ : ℝ} (hh : 0 < h)
    {ref : ST → ℝ} (href : ContDiff ℝ ∞ ref)
    {ψ : Point → ℝ} (hψ : ContDiffOn ℝ ∞ ψ (univ ×ˢ Ioi 0))
    {V : Extended → ℝ} {z : ST} (hz : 0 ≤ z.1)
    (hV : ContDiffOn ℝ ∞ V {q | 0 < q.1.2.1})
    (hw : 0 < phaseGraphSlope 1 (graphTrialPatched h δ ref ψ) z)
    (hr : 0 < physicalGraphRadicand (graphTrialPatched h δ ref ψ) z) :
    graphTrialResidual p δ ψ (fun θ q ↦ V (graphTrialProfileOrbit rate θ q))
      (acousticFastPhase h δ z.1) (graphTrialClockRestriction h δ z) =
    graphTrialClockResidual p rate h δ (graphTrialPatched h δ ref ψ) V
      (graphTrialClock rate h δ z) := by
  let c := graphTrialClockRestriction h δ
  let g₀ := ψ ∘ c
  let g := graphTrialPatched h δ ref ψ
  let K := graphTrialClock rate h δ
  let H := acousticScale h δ z.1
  let A := graphTrialAmplitude p g h δ
  let α := 2 / ((p : ℝ) - 1)
  let R := graphTrialRegularAmplitude α δ ψ
  let U := fun y : Point ↦ R y * V (graphTrialProfileOrbit rate (acousticFastPhase h δ y.1.1) y)
  have hc := contDiff_trialRestriction h δ
  have hp (y : ST) : c y ∈ univ ×ˢ Ioi (0 : ℝ) :=
    ⟨mem_univ _, mul_pos hh (Real.exp_pos _)⟩
  have hopen : IsOpen (univ ×ˢ Ioi (0 : ℝ) : Set Point) := isOpen_univ.prod isOpen_Ioi
  have hψc (y : ST) : ContDiffAt ℝ ∞ ψ (c y) := hψ.contDiffAt (hopen.mem_nhds (hp y))
  have hg₀ : ContDiff ℝ ∞ g₀ :=
    contDiff_iff_contDiffAt.mpr fun y ↦ (hψc y).comp y hc.contDiffAt
  have hg : ContDiff ℝ ∞ g := href.add
    (contDiff_trialGraphPerturbation (n := (⊤ : ℕ∞)) (hg₀.sub href).contDiffOn)
  let s : Set ST := Ici 0 ×ˢ univ
  have hu : UniqueDiffOn ℝ s := (uniqueDiffOn_Ici _).prod uniqueDiffOn_univ
  have hgg : EqOn g g₀ s := patched_eqOn ref ψ
  have hdg (y : ST) (hy : y ∈ s) : fderiv ℝ g y = fderiv ℝ g₀ y :=
    eq_fderiv_of_eqOn hu hgg hy (hg.differentiable (by simp) y) (hg₀.differentiable (by simp) y)
  have hws : EqOn (phaseGraphSlope 1 g) (phaseGraphSlope 1 g₀) s := by
    intro y hy
    rw [phaseGraphSlope, phaseGraphSlope, hdg y hy]
  have hvec (v : ST) : EqOn (graphPhysicalVector g v) (graphPhysicalVector g₀ v) s := by
    intro y hy
    unfold graphPhysicalVector
    rw [hgg hy, hdg y hy, hws hy]
  have hrad : EqOn (physicalGraphRadicand g) (physicalGraphRadicand g₀) s := by
    intro y hy
    have hsp : fderiv ℝ (fun x ↦ g (y.1, x)) y.2 =
        fderiv ℝ (fun x ↦ g₀ (y.1, x)) y.2 := by
      have hf (f : ST → ℝ) (hf : DifferentiableAt ℝ f y) :
          fderiv ℝ (fun x ↦ f (y.1, x)) y.2 =
            (fderiv ℝ f y).comp (ContinuousLinearMap.inr ℝ ℝ Space) := by
        exact (hf.hasFDerivAt.comp y.2 ((hasFDerivAt_const y.1 y.2).prodMk
          (hasFDerivAt_id y.2))).fderiv
      rw [hf _ (hg.differentiable (by simp) y), hf _ (hg₀.differentiable (by simp) y), hdg y hy]
    unfold physicalGraphRadicand gradient
    rw [hsp]
  have hmass : EqOn (physicalGraphMass g) (physicalGraphMass g₀) s := by
    intro y hy
    rw [physicalGraphMass, physicalGraphMass, hgg hy, hrad hy, hws hy]
  let Ω := {y | 0 < phaseGraphSlope 1 g y ∧ 0 < physicalGraphRadicand g y}
  have hΩ : IsOpen Ω :=
    (isOpen_lt continuous_const (continuous_iff_continuousAt.mpr fun y ↦
      (contDiffAt_physical_graph_slope (hg.contDiffAt (x := y))).continuousAt)).inter
    (isOpen_lt continuous_const (continuous_iff_continuousAt.mpr fun y ↦
      (contDiffAt_physicalGraphRadicand (hg.contDiffAt (x := y))).continuousAt))
  have hzΩ : z ∈ Ω := ⟨hw, hr⟩
  have hzs : z ∈ s := ⟨hz, mem_univ _⟩
  have hA (y : ST) (hy : y ∈ Ω) : ContDiffAt ℝ ∞ A y := by
    have hHy : 0 < acousticScale h δ y.1 := mul_pos hh (Real.exp_pos _)
    have hm : 0 < physicalGraphMass g y :=
      mul_pos (Real.exp_pos _) (div_pos (Real.sqrt_pos.2 hy.2) hy.1)
    exact (((contDiffAt_physicalGraphMass_sigma p hg.contDiffAt hy.2 hy.1).1).div
      (contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_fst).exp)) hHy.ne').rpow_const_of_ne
      (div_pos hm hHy).ne'
  have hK : ContDiff ℝ ∞ K :=
    ((contDiff_fst.smul contDiff_const).prodMk
      ((contDiff_const.mul ((contDiff_const.mul contDiff_fst).exp)).prodMk
        ((contDiff_fastPhase h δ).comp contDiff_fst))).prodMk contDiff_id
  have hVAt (y : ST) : ContDiffAt ℝ ∞ V (K y) :=
    hV.contDiffAt ((isOpen_lt continuous_const (continuous_fst.comp
      (continuous_snd.comp continuous_fst))).mem_nhds (mul_pos hh (Real.exp_pos _)))
  have hUreg (y : ST) (hy : y ∈ Ω) :
      ContDiffAt ℝ ∞ (fun r : Extended ↦ A r.2 * V r) (K y) := by
    have hAc : ContDiffAt ℝ ∞ (fun r : Extended ↦ A r.2) (K y) :=
      (hA y hy).comp (f := Prod.snd) (g := A) (K y) contDiffAt_snd
    exact hAc.mul (hVAt y)
  have hw₀ : 0 < phaseGraphSlope 1 g₀ z := hws hzs ▸ hw
  have hr₀ : 0 < physicalGraphRadicand g₀ z := hrad hzs ▸ hr
  have hm₀ : 0 < physicalGraphMass g₀ z :=
    mul_pos (Real.exp_pos _) (div_pos (Real.sqrt_pos.2 hr₀) hw₀)
  have hsl : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0))) ψ (c z) ≠ 0 :=
    (graphTrialSlope_restrict ((hψc z).differentiableAt (by simp))).trans_ne hw₀.ne'
  have hms := graphTrialMassSq_clockRestriction ((hψc z).differentiableAt (by simp)) hr₀.le
  have hm : 0 < graphTrialMassSq δ ψ (c z) := hms ▸ pow_pos hm₀ 2
  have hst : ContDiff ℝ ∞ (fun b : Point × ℝ ↦ b.1.1) := contDiff_fst.comp contDiff_fst
  have hscale : ContDiff ℝ ∞ (fun b : Point × ℝ ↦ b.1.2) := contDiff_snd.comp contDiff_fst
  have hprofile : ContDiff ℝ ∞ (fun b : Point × ℝ ↦ graphTrialProfileOrbit rate b.2 b.1) :=
    ((hst.fst.smul contDiff_const).prodMk (hscale.prodMk contDiff_snd)).prodMk hst
  have hPV : ContDiffAt ℝ ∞ (fun b : Point × ℝ ↦ V (graphTrialProfileOrbit rate b.2 b.1))
      (c z, acousticFastPhase h δ z.1) := (hVAt z).comp (c z, acousticFastPhase h δ z.1) hprofile.contDiffAt
  have hR : ContDiffAt ℝ ∞ R (c z) := by
    have hf (v : ST) : ContDiffAt ℝ ∞ (fun q ↦ (graphTrialVector δ ψ v q).1.1 ^ 2) (c z) :=
      ((contDiffAt_graphTrialVector (hψc z) hsl v).fst.fst).pow 2
    have hm' : ContDiffAt ℝ ∞ (graphTrialMassSq δ ψ) (c z) :=
      (hf (1, 0)).sub (ContDiffAt.sum fun i _ ↦ hf (0, EuclideanSpace.basisFun (Fin 3) ℝ i))
    exact (contDiffAt_const.mul (((hm'.log hm.ne').div_const 2).add
      (contDiffAt_const.mul contDiffAt_fst.fst))).exp
  have hslowfast : ContDiffAt ℝ ∞
      (fun q : Point ↦ (q, acousticFastPhase h δ q.1.1)) (c z) :=
    contDiffAt_id.prodMk ((contDiff_fastPhase h δ).contDiffAt.comp (c z) contDiffAt_fst.fst)
  have hU : ContDiffAt ℝ ∞ U (c z) := by
    have hv : ContDiffAt ℝ ∞
        (fun q : Point ↦ V (graphTrialProfileOrbit rate (acousticFastPhase h δ q.1.1) q)) (c z) :=
      hPV.comp (f := fun q : Point ↦ (q, acousticFastPhase h δ q.1.1))
        (g := fun b : Point × ℝ ↦ V (graphTrialProfileOrbit rate b.2 b.1)) (c z) hslowfast
    exact hR.mul hv
  have hcwave := graphTrialWave_clockRestriction (hψc z) hsl hU
  have hamp (y : ST) (hy : y ∈ s ∩ Ω) : R (c y) = h ^ α * A y := by
    have hwy : 0 < phaseGraphSlope 1 g₀ y := hws hy.1 ▸ hy.2.1
    have hry : 0 < physicalGraphRadicand g₀ y := hrad hy.1 ▸ hy.2.2
    have hmy : 0 < physicalGraphMass g₀ y :=
      mul_pos (Real.exp_pos _) (div_pos (Real.sqrt_pos.2 hry) hwy)
    rw [show R (c y) = _ from graphTrialRegularAmplitude_clockRestriction
      ((hψc y).differentiableAt (by simp)) hry.le hmy, ← hmass hy.1]
    change _ = h ^ α * (physicalGraphMass g y / (h * Real.exp (-δ * y.1))) ^ α
    rw [← Real.mul_rpow hh.le (div_nonneg (hmass hy.1 ▸ hmy.le)
      (mul_pos hh (Real.exp_pos _)).le)]
    congr 1
    field_simp
  have hu' : UniqueDiffOn ℝ (s ∩ Ω) := hu.inter hΩ
  let W := fun y ↦ h ^ α * (A y * V (K y))
  have hUW : EqOn (U ∘ c) W (s ∩ Ω) := by
    intro y hy
    change R (c y) * V (K y) = _
    rw [hamp y hy]
    ring
  have hWV : ContDiffAt ℝ ∞ W z := contDiffAt_const.mul
    ((hA z hzΩ).mul ((hVAt z).comp z hK.contDiffAt))
  have hwave :
      graphWaveOperator g₀ (U ∘ c) z = graphWaveOperator g W z := by
    -- The closed halfspace determines the first derivatives of both fields at its boundary.
    have hinner (v : ST) : graphPhysicalDerivative g₀ v (U ∘ c) =ᶠ[𝓝[s ∩ Ω] z]
        graphPhysicalDerivative g v W := by
      have h₁ := ((hU.comp z hc.contDiffAt).of_le (by simp) :
        ContDiffAt ℝ 1 (U ∘ c) z).eventually (by simp)
      have h₂ := (hWV.of_le (by simp) : ContDiffAt ℝ 1 W z).eventually (by simp)
      filter_upwards [h₁.filter_mono nhdsWithin_le_nhds, h₂.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with y hy₁ hy₂ hy
      unfold graphPhysicalDerivative
      rw [eq_fderiv_of_eqOn hu' hUW hy (hy₁.differentiableAt (by simp))
        (hy₂.differentiableAt (by simp)), hvec v hy.1]
    have he (v : ST) :
        graphPhysicalDerivative g₀ v (graphPhysicalDerivative g₀ v (U ∘ c)) z =
          graphPhysicalDerivative g v (graphPhysicalDerivative g v W) z := by
      have h₁ := (contDiffAt_graphPhysicalDerivative hg₀.contDiffAt (hU.comp z hc.contDiffAt)
        hw₀.ne' v).differentiableAt (by simp)
      have h₂ := (contDiffAt_graphPhysicalDerivative hg.contDiffAt hWV hw.ne' v).differentiableAt (by simp)
      change fderiv ℝ (graphPhysicalDerivative g₀ v (U ∘ c)) z (graphPhysicalVector g₀ v z) =
        fderiv ℝ (graphPhysicalDerivative g v W) z (graphPhysicalVector g v z)
      rw [← h₁.fderivWithin (hu' z ⟨hzs, hzΩ⟩), ← h₂.fderivWithin (hu' z ⟨hzs, hzΩ⟩),
        (hinner v).fderivWithin_eq ((hinner v).eq_of_nhdsWithin ⟨hzs, hzΩ⟩),
        hvec v hzs]
    exact congrArg graphWaveTrace (funext he)
  have heq : graphTrialResidual p δ ψ (fun θ q ↦ V (graphTrialProfileOrbit rate θ q))
      (acousticFastPhase h δ z.1) (c z) =
      H ^ 2 * graphTrialWave δ ψ U (c z) / (graphTrialMassSq δ ψ (c z) * R (c z)) +
        V (K z) ^ p := independent_angle_wave hh (hψc z) hsl hm rfl hPV
  change _ = graphTrialClockResidual p rate h δ g V (K z)
  rw [heq, hcwave, hwave, graph_wave_const_mul, hms, ← hmass hzs, hamp z ⟨hzs, hzΩ⟩,
    clock_residual_eq_wave rate hh hΩ hzΩ hg.contDiffOn (fun y hy ↦ hy.1.ne') hUreg]
  have hhα : h ^ α ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
  rw [show H ^ 2 * (h ^ α * graphWaveOperator g (fun y ↦ A y * V (K y)) z) =
      (H ^ 2 * graphWaveOperator g (fun y ↦ A y * V (K y)) z) * h ^ α by ring,
    show physicalGraphMass g z ^ 2 * (h ^ α * A z) =
      (physicalGraphMass g z ^ 2 * A z) * h ^ α by ring,
    mul_div_mul_right _ _ hhα]

end Pullback

section PatchEstimate

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Evaluation along an affine path in logarithmic scale and a linear slow orbit
preserves the quadratic perturbation bound through any prescribed finite order.
The same bound holds after the earlier-time cutoff. -/
theorem exists_trialGraphPerturbation_logOrbit_bound
    (N : ℕ) (L : ST →L[ℝ] G) {δ : ℝ} (hδ : 0 ≤ δ)
    {F : ℝ × G → ℝ} (hF : ContDiff ℝ N F)
    {B : ℝ} (hB : 0 ≤ B)
    (hjets : ∀ i ≤ N, ∀ q : ℝ × G, q.1 ≤ 0 →
      ‖iteratedFDeriv ℝ i F q‖ ≤ B * Real.exp q.1 ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ Real.exp (-δ) →
      ∀ i ≤ N, ∀ z : ST,
      ‖iteratedFDeriv ℝ i
        (trialGraphPerturbation (fun y ↦ F (Real.log h - δ * y.1, L y))) z‖ ≤ C * h ^ 2 := by
  let A : ST →L[ℝ] ℝ × G := ((-δ) • ContinuousLinearMap.fst ℝ ℝ Space).prod L
  let D := max 1 ‖A‖
  have hD : 1 ≤ D := le_max_left _ _
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  obtain ⟨K, hK, hpatch⟩ := exists_trialGraphPerturbation_derivative_bound N
  let C₀ := (B + 1) * Real.exp δ ^ 2 * D ^ N
  have hC₀ : 0 < C₀ := mul_pos (mul_pos (by linarith) (pow_pos (Real.exp_pos _) 2))
    (pow_pos (zero_lt_one.trans_le hD) N)
  refine ⟨K * C₀, mul_pos hK hC₀, ?_⟩
  intro h hh hsmall i hi z
  let b : ℝ × G := (Real.log h, 0)
  let f := fun y : ST ↦ F (Real.log h - δ * y.1, L y)
  have hform : f = (fun q ↦ F (q + b)) ∘ A := by
    funext y
    change F (Real.log h - δ * y.1, L y) = F ((-δ * y.1, L y) + b)
    simp only [b, Prod.mk_add_mk, add_zero]
    congr 2
    ring
  have hf : ContDiff ℝ N f := by
    rw [hform]
    exact (hF.comp (contDiff_id.add contDiff_const)).comp A.contDiff
  have htail (j : ℕ) (hj : j ≤ N) (y : ST) (hy : y ∈ trialGraphTail Space) :
      ‖iteratedFDerivWithin ℝ j f (trialGraphTail Space) y‖ ≤ C₀ * h ^ 2 := by
    have hj' : (j : ℕ∞ω) ≤ N := by exact_mod_cast hj
    have htime : -1 ≤ y.1 := hy.1
    have htime' : -δ * y.1 ≤ δ := by nlinarith only [mul_le_mul_of_nonneg_left htime hδ]
    have hexp : Real.exp (A y + b).1 = h * Real.exp (-δ * y.1) := by
      change Real.exp (-δ * y.1 + Real.log h) = _
      rw [Real.exp_add, Real.exp_log hh, mul_comm]
    have hle : Real.exp (A y + b).1 ≤ h * Real.exp δ := by
      rw [hexp]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htime') hh.le
    have hle' : (A y + b).1 ≤ 0 := Real.exp_le_exp.mp (by
      rw [Real.exp_zero]
      exact hle.trans ((mul_le_mul_of_nonneg_right hsmall (Real.exp_pos _).le).trans_eq (by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])))
    have hFb : ContDiff ℝ N (fun q ↦ F (q + b)) := hF.comp (contDiff_id.add contDiff_const)
    rw [iteratedFDerivWithin_eq_iteratedFDeriv uniqueDiffOn_trialGraphTail
        (hf.of_le hj').contDiffAt hy, hform,
      A.iteratedFDeriv_comp_right hFb y hj',
      iteratedFDeriv_comp_add_right]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc
      _ ≤ (B * Real.exp (A y + b).1 ^ 2) * D ^ N :=
        mul_le_mul (hjets j hj (A y + b) hle')
          ((pow_le_pow_left₀ (norm_nonneg A) (le_max_right _ _) j).trans
            (pow_le_pow_right₀ hD hj)) (pow_nonneg (norm_nonneg _) _)
          (mul_nonneg hB (sq_nonneg _))
      _ ≤ (B * (h * Real.exp δ) ^ 2) * D ^ N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Real.exp_pos _).le hle 2) hB) (pow_nonneg hD₀ _)
      _ ≤ C₀ * h ^ 2 := by
        dsimp only [C₀]
        rw [mul_pow]
        nlinarith only [mul_nonneg (sq_nonneg h) (mul_nonneg (sq_nonneg (Real.exp δ))
          (pow_nonneg hD₀ N))]
  exact (hpatch hf.contDiffOn htail i hi z).trans_eq (by ring)

private theorem graph_firstJet_margins {g ref : ST → ℝ} {z : ST} {ε w R b : ℝ}
    (hg : DifferentiableAt ℝ g z) (hr : DifferentiableAt ℝ ref z)
    (hR : ‖z.2‖ ≤ R) (hε : 0 < ε)
    (hgap : let v := gradient (fun x ↦ ref (z.1, x)) z.2
      ‖v‖ + ε ≤ 1 - ⟪v, z.2⟫)
    (hslope : w ≤ phaseGraphSlope 1 ref z)
    (hb : ‖fderiv ℝ (g - ref) z‖ ≤ b)
    (hbw : b ≤ w / 2) (hbε : b * (1 + R) ≤ ε / 2) :
    w / 2 ≤ phaseGraphSlope 1 g z ∧ (ε / 2) ^ 2 ≤ physicalGraphRadicand g z := by
  have hd : fderiv ℝ (g - ref) z = fderiv ℝ g z - fderiv ℝ ref z :=
    fderiv_sub hg hr
  have hb₀ := (norm_nonneg _).trans hb
  have hsl := (le_abs_self (phaseGraphSlope 1 ref z - phaseGraphSlope 1 g z)).trans
    (show |phaseGraphSlope 1 ref z - phaseGraphSlope 1 g z| ≤ b from by
      have hn := (le_opNorm (fderiv ℝ (g - ref) z) ((1, 0) : ST))
      rw [hd] at hn
      change ‖fderiv ℝ g z (1, 0) - fderiv ℝ ref z (1, 0)‖ ≤ _ at hn
      simp only [Prod.norm_def, norm_zero, norm_one, max_eq_left zero_le_one, mul_one] at hn
      rw [phaseGraphSlope, phaseGraphSlope]
      simp only [one_mul]
      rw [show 1 + fderiv ℝ ref z (1, 0) - (1 + fderiv ℝ g z (1, 0)) =
        -(fderiv ℝ g z (1, 0) - fderiv ℝ ref z (1, 0)) by ring, abs_neg, ← Real.norm_eq_abs]
      exact hn.trans (hd ▸ hb))
  refine ⟨by linarith only [hsl, hslope, hbw], ?_⟩
  let v := gradient (fun x ↦ ref (z.1, x)) z.2
  let u := gradient (fun x ↦ g (z.1, x)) z.2
  let L := ContinuousLinearMap.inr ℝ ℝ Space
  have hsp (f : ST → ℝ) (hf : DifferentiableAt ℝ f z) :
      fderiv ℝ (fun x ↦ f (z.1, x)) z.2 = (fderiv ℝ f z).comp L :=
    (hf.hasFDerivAt.comp z.2 ((hasFDerivAt_const z.1 z.2).prodMk
      (hasFDerivAt_id z.2))).fderiv
  have huv : ‖u - v‖ ≤ b := by
    rw [← (InnerProductSpace.toDual ℝ Space).norm_map, map_sub]
    change ‖(InnerProductSpace.toDual ℝ Space) (gradient (fun x ↦ g (z.1, x)) z.2) -
      (InnerProductSpace.toDual ℝ Space) (gradient (fun x ↦ ref (z.1, x)) z.2)‖ ≤ b
    rw [toDual_gradient, toDual_gradient, hsp g hg, hsp ref hr, ← sub_comp, ← hd]
    have hL : ‖L‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      change ‖((0 : ℝ), x)‖ ≤ 1 * ‖x‖
      simp
    calc
      _ ≤ ‖fderiv ℝ (g - ref) z‖ * ‖L‖ := opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ (g - ref) z‖ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hL (norm_nonneg (fderiv ℝ (g - ref) z))
      _ ≤ b := hb
  have hnorm : ‖u‖ ≤ ‖v‖ + b := by
    calc
      ‖u‖ = ‖v + (u - v)‖ := by rw [add_comm, sub_add_cancel]
      _ ≤ ‖v‖ + ‖u - v‖ := norm_add_le _ _
      _ ≤ ‖v‖ + b := add_le_add_right huv _
  have hinner : ⟪u, z.2⟫ - ⟪v, z.2⟫ ≤ b * R := by
    rw [← inner_sub_left]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul huv hR (norm_nonneg _) hb₀))
  apply sq_le_physicalGraphRadicand_of_timelike_gap (by positivity : 0 ≤ ε / 2)
  change ‖u‖ + ε / 2 ≤ 1 - ⟪u, z.2⟫
  change ‖v‖ + ε ≤ 1 - ⟪v, z.2⟫ at hgap
  linarith only [hgap, hnorm, hinner, hbε, show b * (1 + R) = b + b * R by ring]

private noncomputable def directionalPartial (d : ℝ × G) (F : ℝ × G → ℝ) :
    ℝ × G → ℝ := fun q ↦ fderiv ℝ F q d

private theorem contDiff_directionalPartial {F : ℝ × G → ℝ}
    (hF : ContDiff ℝ ∞ F) (d : ℝ × G) :
    ContDiff ℝ ∞ (directionalPartial d F) :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem directionalPartial_comm {F : ℝ × G → ℝ}
    (hF : ContDiff ℝ ∞ F) (d e : ℝ × G) :
    directionalPartial d (directionalPartial e F) = directionalPartial e (directionalPartial d F) := by
  funext q
  have hd := (hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) q
  have he (v : ℝ × G) : fderiv ℝ (directionalPartial v F) q =
      (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ F) q) :=
    (ContinuousLinearMap.apply ℝ ℝ v).fderiv_comp_left hd
  change fderiv ℝ (directionalPartial e F) q d = fderiv ℝ (directionalPartial d F) q e
  rw [he e, he d]
  have hq : ContDiffAt ℝ 2 F q := hF.contDiffAt.of_le (by simp)
  exact (hq.isSymmSndFDerivAt (by simp)).eq d e

private theorem contDiff_iterate_directionalPartial {F : ℝ × G → ℝ}
    (hF : ContDiff ℝ ∞ F) (d : ℝ × G) (j : ℕ) :
    ContDiff ℝ ∞ ((directionalPartial d)^[j] F) := by
  induction j with
  | zero => exact hF
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact contDiff_directionalPartial ih _

private theorem directionalPartial_iterate_comm {F : ℝ × G → ℝ}
    (hF : ContDiff ℝ ∞ F) (d e : ℝ × G) (j : ℕ) :
    (directionalPartial d)^[j] (directionalPartial e F) =
      directionalPartial e ((directionalPartial d)^[j] F) := by
  induction j generalizing F with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (f := directionalPartial d) (x := F),
      ih hF]
    exact directionalPartial_comm (contDiff_iterate_directionalPartial hF d j) d e

private theorem iteratedDeriv_scale_directionalPartial {F : ℝ × G → ℝ}
    (hF : ContDiff ℝ ∞ F) (j : ℕ) (t : ℝ) (x : G) :
    iteratedDeriv j (fun s ↦ F (s, x)) t = (directionalPartial (1, 0))^[j] F (t, x) := by
  induction j generalizing F with
  | zero => rfl
  | succ j ih =>
    have he : deriv (fun s ↦ F (s, x)) = fun s ↦ directionalPartial (1, 0) F (s, x) := by
      funext s
      rw [← fderiv_apply_one_eq_deriv]
      have hd := ((hF.differentiable (by simp) (s, x)).hasFDerivAt.comp s
        ((hasFDerivAt_id s).prodMk (hasFDerivAt_const x s))).fderiv
      rw [show fderiv ℝ (fun r ↦ F (r, x)) s = _ from hd]
      rfl
    rw [iteratedDeriv_succ', he, Function.iterate_succ_apply]
    exact ih (contDiff_directionalPartial hF _)

private theorem norm_iteratedFDeriv_spatialPartial_le {F : ℝ × G → ℝ}
    (hF : ContDiff ℝ ∞ F) (m : ℕ) (t : ℝ) (x v : G) :
    ‖iteratedFDeriv ℝ m (fun y ↦ directionalPartial (0, v) F (t, y)) x‖ ≤
      ‖iteratedFDeriv ℝ (m + 1) (fun y ↦ F (t, y)) x‖ * ‖v‖ := by
  let f := fun y ↦ F (t, y)
  have hf : ContDiff ℝ ∞ f := hF.comp (contDiff_const.prodMk contDiff_id)
  have he : (fun y ↦ directionalPartial (0, v) F (t, y)) = fun y ↦ fderiv ℝ f y v := by
    funext y
    have hd := ((hF.differentiable (by simp) (t, y)).hasFDerivAt.comp y
      ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))).fderiv
    rw [show fderiv ℝ f y = _ from hd]
    rfl
  rw [he, ← norm_iteratedFDeriv_fderiv]
  rw [mul_comm]
  exact norm_iteratedFDeriv_clm_apply_const
    ((hf.fderiv_right (m := ∞) (by simp)).contDiffAt (x := x)) (by simp)

/-- Bounds for derivatives with respect to the logarithmic scale and the coefficient
arguments control the full Fréchet derivative on the product. -/
theorem norm_iteratedFDeriv_logScale_prod_le {F : ℝ × G → ℝ}
    (hF : ContDiff ℝ ∞ F) {n : ℕ} {t : ℝ} {x : G} {B : ℝ} (hB : 0 ≤ B)
    (hmix : ∀ j m, j + m = n →
      ‖iteratedFDeriv ℝ m (fun y ↦ iteratedDeriv j (fun s ↦ F (s, y)) t) x‖ ≤ B) :
    ‖iteratedFDeriv ℝ n F (t, x)‖ ≤ 2 ^ n * B := by
  induction n generalizing F B with
  | zero =>
    simpa only [norm_iteratedFDeriv_zero, iteratedDeriv_zero, pow_zero, one_mul] using
      hmix 0 0 rfl
  | succ n ih =>
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro a
    let d := a (Fin.last n)
    let P := iteratedFDeriv ℝ n (fderiv ℝ F) (t, x) (Fin.init a)
    have he (v : ℝ × G) :
        P v = iteratedFDeriv ℝ n (directionalPartial v F) (t, x) (Fin.init a) := by
      let L := ContinuousLinearMap.apply ℝ ℝ v
      rw [show directionalPartial v F = L ∘ fderiv ℝ F from rfl,
        L.iteratedFDeriv_comp_left (hF.fderiv_right (m := ∞) (by simp)).contDiffAt (by simp)]
      rfl
    have h₁ : ‖iteratedFDeriv ℝ n (directionalPartial (1, 0) F) (t, x)‖ ≤ 2 ^ n * B := by
      apply ih (contDiff_directionalPartial hF _) hB
      intro j m hjm
      have eq (y : G) : iteratedDeriv j (fun s ↦ directionalPartial (1, 0) F (s, y)) t =
          iteratedDeriv (j + 1) (fun s ↦ F (s, y)) t := by
        rw [iteratedDeriv_scale_directionalPartial (contDiff_directionalPartial hF _) j,
          iteratedDeriv_scale_directionalPartial hF (j + 1), Function.iterate_succ_apply]
      simp_rw [eq]
      exact hmix (j + 1) m (by omega)
    have h₂ : ‖iteratedFDeriv ℝ n (directionalPartial (0, d.2) F) (t, x)‖ ≤ 2 ^ n * (B * ‖d.2‖) := by
      apply ih (contDiff_directionalPartial hF _) (mul_nonneg hB (norm_nonneg _))
      intro j m hjm
      have hJ := contDiff_iterate_directionalPartial hF (1, 0) j
      simp_rw [iteratedDeriv_scale_directionalPartial (contDiff_directionalPartial hF _) j,
        directionalPartial_iterate_comm hF _ _ j]
      refine (norm_iteratedFDeriv_spatialPartial_le hJ m t x d.2).trans ?_
      simp_rw [← iteratedDeriv_scale_directionalPartial hF j]
      exact mul_le_mul_of_nonneg_right (hmix j (m + 1) (by omega)) (norm_nonneg _)
    have hsplit : d = d.1 • ((1, 0) : ℝ × G) + (0, d.2) := by
      ext <;> simp
    have hP : ‖P d‖ ≤ 2 ^ (n + 1) * B * (∏ k : Fin n, ‖Fin.init a k‖) * ‖d‖ := by
      have hu := ContinuousMultilinearMap.le_of_opNorm_le h₁ (Fin.init a)
      have hv := ContinuousMultilinearMap.le_of_opNorm_le h₂ (Fin.init a)
      rw [← he] at hu hv
      calc
        ‖P d‖ = ‖d.1 • P (1, 0) + P (0, d.2)‖ := by
          conv_lhs => rw [hsplit, map_add, map_smul]
        _ ≤ ‖d.1‖ * ‖P (1, 0)‖ + ‖P (0, d.2)‖ := by
          simpa only [norm_smul] using norm_add_le (d.1 • P (1, 0)) (P (0, d.2))
        _ ≤ ‖d.1‖ * (2 ^ n * B * ∏ k : Fin n, ‖Fin.init a k‖) +
            2 ^ n * (B * ‖d.2‖) * ∏ k : Fin n, ‖Fin.init a k‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hu (norm_nonneg _)) hv
        _ ≤ _ := by
          have hD₁ : ‖d.1‖ ≤ ‖d‖ := le_max_left _ _
          have hD₂ : ‖d.2‖ ≤ ‖d‖ := le_max_right _ _
          calc
            _ ≤ ‖d‖ * (2 ^ n * B * ∏ k : Fin n, ‖Fin.init a k‖) +
                2 ^ n * (B * ‖d‖) * ∏ k : Fin n, ‖Fin.init a k‖ :=
              add_le_add (mul_le_mul_of_nonneg_right hD₁ (by positivity))
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD₂ hB) (by positivity))
                  (by positivity))
            _ = _ := by rw [pow_succ]; ring
    rw [iteratedFDeriv_succ_apply_right, Fin.prod_univ_castSucc]
    change ‖P d‖ ≤ 2 ^ (n + 1) * B * ((∏ k : Fin n, ‖Fin.init a k‖) * ‖d‖)
    simpa only [mul_assoc] using hP

end PatchEstimate


section Smoothed

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ G] [MeasureTheory.MeasureSpace G] [BorelSpace G]
  [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure G)]

/-- The displacement obtained from the smoothed trial series along the lifted slow orbit.
The linear map supplies the coefficient coordinates, including the slow-angle coordinates. -/
@[expose] noncomputable def graphTrialSmoothedOrbit (L : ST →L[ℝ] G)
    (base : G → ℝ) (corr : ℕ → G → ℝ) (q : Point) : ℝ :=
  trialSmoothedGraph base corr q.2 (L q.1)

private theorem contDiffOn_smoothedGraph {base : G → ℝ} {corr : ℕ → G → ℝ}
    (hb : Continuous base) (hc : ∀ i ∈ Finset.Icc 2 199, Continuous (corr i)) :
    ContDiffOn ℝ ∞ (fun r : ℝ × G ↦ trialSmoothedGraph base corr r.1 r.2) (Ioi 0 ×ˢ univ) := by
  apply contDiffOn_trialSmoothedSum
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl | hi
  · simpa only [trialGraphCoefficient, ite_true] using hb
  · have hn : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
    simpa only [trialGraphCoefficient, ite_eq_right hn] using hc i hi

/-- Evaluating the slow orbit in the coefficient arguments preserves smoothness
at every positive independent scale. -/
theorem contDiffOn_graphTrialSmoothedOrbit (L : ST →L[ℝ] G)
    {base : G → ℝ} {corr : ℕ → G → ℝ} (hb : Continuous base)
    (hc : ∀ i ∈ Finset.Icc 2 199, Continuous (corr i)) :
    ContDiffOn ℝ ∞ (graphTrialSmoothedOrbit L base corr) (univ ×ˢ Ioi 0) :=
  (contDiffOn_smoothedGraph hb hc).comp (f := fun q : Point ↦ (q.2, L q.1))
    (contDiff_snd.prodMk (L.contDiff.comp contDiff_fst)).contDiffOn
    (fun _ hq ↦ ⟨hq.2, mem_univ _⟩)

private theorem contDiffOn_trialLogDerivative_iterate {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (j : ℕ) :
    ContDiffOn ℝ ∞ ((trialLogDerivative^[j]) f) (Ioi 0) := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact contDiff_id.contDiffOn.mul (ih.deriv_of_isOpen isOpen_Ioi (by simp))

private theorem iteratedDeriv_exp_eq_trialLogDerivative {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (j : ℕ) (t : ℝ) :
    iteratedDeriv j (fun s ↦ f (Real.exp s)) t = (trialLogDerivative^[j]) f (Real.exp t) := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ, funext ih, Function.iterate_succ_apply', trialLogDerivative]
    have hd := ((contDiffOn_trialLogDerivative_iterate hf j).contDiffAt
      (Ioi_mem_nhds (Real.exp_pos t))).differentiableAt (by simp)
    rw [show deriv (fun s ↦ (trialLogDerivative^[j]) f (Real.exp s)) t = _ from
      (hd.hasDerivAt.comp t (Real.hasDerivAt_exp t)).deriv]
    ring

/-- Quadratic joint logarithmic-scale jet bounds give the global bounded (C^{48})
estimate for the patch and preserve uniform positive slope and timelike gaps
on the prescribed spatial cylinder. -/
theorem exists_graphTrialPatched_c48_bound
    (L : ST →L[ℝ] G) {base : G → ℝ} {corr : ℕ → G → ℝ}
    (hbase : ContDiff ℝ ∞ base)
    (hbaseBd : ∀ m ≤ 48, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ (801 + m) base x‖ ≤ B)
    (hcorr : ∀ i ∈ Finset.Icc 2 199, ContDiff ℝ 48 (corr i))
    (hcorrBd : ∀ i ∈ Finset.Icc 2 199, ∀ m ≤ 48,
      ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ m (corr i) x‖ ≤ B)
    {δ ε w R : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) (hw : 0 < w) (hR : 0 ≤ R)
    (hslope : ∀ z : ST, ‖z.2‖ ≤ R → w ≤ phaseGraphSlope 1 (base ∘ L) z)
    (hgap : ∀ z : ST, ‖z.2‖ ≤ R →
      let v := gradient (fun x ↦ base (L (z.1, x))) z.2
      ‖v‖ + ε ≤ 1 - ⟪v, z.2⟫) :
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ ∀ h ∈ Ioc 0 h₀,
      let g := graphTrialPatched h δ (base ∘ L) (graphTrialSmoothedOrbit L base corr)
      (∀ i ≤ 48, ∀ z : ST, ‖iteratedFDeriv ℝ i (g - base ∘ L) z‖ ≤ C * h ^ 2) ∧
      (∀ z : ST, ‖z.2‖ ≤ R →
        w / 2 ≤ phaseGraphSlope 1 g z ∧ (ε / 2) ^ 2 ≤ physicalGraphRadicand g z) := by
  have hSm := contDiffOn_smoothedGraph hbase.continuous (fun i hi ↦ (hcorr i hi).continuous)
  let F := fun r : ℝ × G ↦ trialSmoothedGraph base corr (Real.exp r.1) r.2 - base r.2
  have hF : ContDiff ℝ ∞ F := by
    have hf : ContDiff ℝ ∞ (fun r : ℝ × G ↦ trialSmoothedGraph base corr (Real.exp r.1) r.2) := by
      rw [contDiff_iff_contDiffAt]
      intro r
      exact ContDiffAt.comp (g := fun r : ℝ × G ↦ trialSmoothedGraph base corr r.1 r.2)
        (f := fun r : ℝ × G ↦ (Real.exp r.1, r.2)) r (hSm.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
        (show (Real.exp r.1, r.2) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set G) from
          ⟨Real.exp_pos _, mem_univ _⟩))) (contDiffAt_fst.exp.prodMk contDiffAt_snd)
    exact hf.sub (hbase.comp contDiff_snd)
  have hmix (j m : ℕ) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ H ∈ Ioc (0 : ℝ) 1, ∀ x,
        m ≤ 48 → ‖iteratedFDeriv ℝ m (fun y ↦
          (trialLogDerivative^[j]) (fun s ↦ trialSmoothedGraph base corr s y - base y) H) x‖ ≤
          C * H ^ 2 := by
    by_cases hm : m ≤ 48
    · obtain ⟨C, hC, hbound⟩ := exists_trialSmoothedGraph_perturbation_bound base corr j m
        (hbase.of_le (by simp)) (hbaseBd m hm)
        (fun i hi ↦ (hcorr i hi).of_le (by exact_mod_cast hm))
        (fun i hi ↦ hcorrBd i hi m hm)
      exact ⟨C, hC, fun H hH x _ ↦ hbound H hH x⟩
    · exact ⟨0, le_rfl, fun _ _ _ h ↦ (hm h).elim⟩
  choose Cj hCj hboundj using hmix
  let B := ∑ j ∈ Finset.range 49, ∑ m ∈ Finset.range 49, Cj j m
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun m _ ↦ hCj j m
  have hBj (j m : ℕ) (hj : j ≤ 48) (hm : m ≤ 48) : Cj j m ≤ B :=
    (Finset.single_le_sum (fun k _ ↦ hCj j k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans
      (Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hCj k l)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  have hjets (i : ℕ) (hi : i ≤ 48) (q : ℝ × G) (hq : q.1 ≤ 0) :
      ‖iteratedFDeriv ℝ i F q‖ ≤ (2 ^ 48 * B) * Real.exp q.1 ^ 2 := by
    have hq' : Real.exp q.1 ∈ Ioc (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr hq⟩
    have he (j : ℕ) (y : G) : iteratedDeriv j (fun s ↦ F (s, y)) q.1 =
        (trialLogDerivative^[j]) (fun s ↦ trialSmoothedGraph base corr s y - base y) (Real.exp q.1) := by
      have hslice : ContDiffOn ℝ ∞ (fun s ↦ trialSmoothedGraph base corr s y) (Ioi 0) :=
        hSm.comp (f := fun s : ℝ ↦ (s, y)) (contDiff_id.prodMk contDiff_const).contDiffOn
          (fun s hs ↦ ⟨hs, mem_univ _⟩)
      exact iteratedDeriv_exp_eq_trialLogDerivative
        (f := fun s ↦ trialSmoothedGraph base corr s y - base y) (hslice.sub contDiffOn_const) j q.1
    have hnorm := norm_iteratedFDeriv_logScale_prod_le hF (n := i) (t := q.1) (x := q.2)
      (mul_nonneg hB (sq_nonneg (Real.exp q.1))) (fun j m hjm ↦ by
        simp_rw [he j]
        have hj : j ≤ 48 := by omega
        have hm : m ≤ 48 := by omega
        exact (hboundj j m _ hq' q.2 hm).trans
          (mul_le_mul_of_nonneg_right (hBj j m hj hm) (sq_nonneg _)))
    exact hnorm.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi)
        (mul_nonneg hB (sq_nonneg _)))
  obtain ⟨C, hC, hbound⟩ := exists_trialGraphPerturbation_logOrbit_bound 48 L hδ
    (hF.of_le (by simp)) (mul_nonneg (by positivity) hB) hjets
  let h₀ := min 1 (min (Real.exp (-δ)) (min (w / (2 * C)) (ε / (2 * C * (1 + R)))))
  have h₀pos : 0 < h₀ := lt_min zero_lt_one (lt_min (Real.exp_pos _)
    (lt_min (by positivity) (by positivity)))
  refine ⟨C, h₀, hC, h₀pos, ?_⟩
  intro h hh
  have hsmall : h ≤ Real.exp (-δ) := hh.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  let g := graphTrialPatched h δ (base ∘ L) (graphTrialSmoothedOrbit L base corr)
  have he : g - base ∘ L =
      trialGraphPerturbation (fun y ↦ F (Real.log h - δ * y.1, L y)) := by
    have hscale (y : ST) : Real.exp (Real.log h - δ * y.1) = acousticScale h δ y.1 := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hh.1, acousticScale, neg_mul]
    funext y
    change (base (L y) + trialGraphPerturbation _ y) - base (L y) = _
    rw [add_sub_cancel_left]
    congr 1
    funext z
    change _ = trialSmoothedGraph base corr (Real.exp (Real.log h - δ * z.1)) (L z) - base (L z)
    rw [hscale]
    rfl
  have hbd : ∀ i ≤ 48, ∀ z : ST, ‖iteratedFDeriv ℝ i (g - base ∘ L) z‖ ≤ C * h ^ 2 := by
    rw [he]
    exact hbound h hh.1 hsmall
  refine ⟨hbd, fun z hz ↦ ?_⟩
  have hpert : ContDiff ℝ ∞ (g - base ∘ L) := by
    rw [he]
    apply contDiff_trialGraphPerturbation (n := (⊤ : ℕ∞))
    exact (hF.comp (((contDiff_const.sub (contDiff_const.mul contDiff_fst))).prodMk
      L.contDiff)).contDiffOn
  have href := hbase.comp L.contDiff
  have hg : ContDiff ℝ ∞ g := by
    convert hpert.add href using 1
    ext y
    exact (sub_add_cancel _ _).symm
  have hb : ‖fderiv ℝ (g - base ∘ L) z‖ ≤ C * h ^ 2 := by
    rw [← norm_iteratedFDeriv_one]
    exact hbd 1 (by decide) z
  have hh₁ : h ≤ 1 := hh.2.trans (min_le_left _ _)
  have hhsq : h ^ 2 ≤ h := by simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hh₁ hh.1.le
  have hhW : h ≤ w / (2 * C) := hh.2.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hhE : h ≤ ε / (2 * C * (1 + R)) := hh.2.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  apply graph_firstJet_margins (hg.differentiable (by simp) z)
    (href.differentiable (by simp) z) hz hε (hgap z hz) (hslope z hz) hb
  · have hw' := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp hhW
    nlinarith only [hw', mul_le_mul_of_nonneg_left hhsq hC.le]
  · have he' := (le_div_iff₀ (by positivity : 0 < 2 * C * (1 + R))).mp hhE
    have hsq' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhsq hC.le)
      (by positivity : 0 ≤ 1 + R)
    linarith only [he', hsq', show h * (2 * C * (1 + R)) = 2 * (C * h * (1 + R)) by ring]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The linear lift of the slow torus orbit and the original spacetime coordinates. -/
@[expose] noncomputable def graphTrialSlowArgument (rate : E) : ST →L[ℝ] E × ST :=
  ((ContinuousLinearMap.fst ℝ ℝ Space).smulRight rate).prod (ContinuousLinearMap.id ℝ ST)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasureTheory.MeasureSpace W] [BorelSpace W]
  [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure W)]

/-- The smoothed wave profile uses the slow angles, fast angle and spacetime as
coefficient arguments, and takes the regularization scale from the clock state. -/
@[expose] noncomputable def graphTrialSmoothedProfile (Q : (E × ℝ) × ST →L[ℝ] W)
    (P : W → ℝ) (wave : ℕ → W → ℝ) (r : (E × ℝ × ℝ) × ST) : ℝ :=
  trialSmoothedWave P wave r.1.2.1 (Q ((r.1.1, r.1.2.2), r.2))

/-- The smoothed graph and wave series satisfy the residual pullback identity at every
nonnegative time with positive slope and radicand. Coefficient charts are linear in
the lifted arguments, and the graph chart uses the same slow orbit as the wave clock. -/
theorem graphTrialSmoothedResidual_eq_clockResidual
    {p : ℕ} (rate : E) {h δ : ℝ} (hh : 0 < h)
    (L : E × ST →L[ℝ] G) (Q : (E × ℝ) × ST →L[ℝ] W)
    {base : G → ℝ} {corr : ℕ → G → ℝ} {P : W → ℝ} {wave : ℕ → W → ℝ}
    (hbase : ContDiff ℝ ∞ base) (hP : ContDiff ℝ ∞ P)
    (hcorr : ∀ i ∈ Finset.Icc 2 199, Continuous (corr i))
    (hwave : ∀ i ∈ Finset.Icc 2 200, Continuous (wave i))
    {z : ST} (hz : 0 ≤ z.1)
    (hs : 0 < phaseGraphSlope 1
      (graphTrialPatched h δ (base ∘ L.comp (graphTrialSlowArgument rate))
        (graphTrialSmoothedOrbit (L.comp (graphTrialSlowArgument rate)) base corr)) z)
    (hr : 0 < physicalGraphRadicand
      (graphTrialPatched h δ (base ∘ L.comp (graphTrialSlowArgument rate))
        (graphTrialSmoothedOrbit (L.comp (graphTrialSlowArgument rate)) base corr)) z) :
    let ψ := graphTrialSmoothedOrbit (L.comp (graphTrialSlowArgument rate)) base corr
    let g := graphTrialPatched h δ (base ∘ L.comp (graphTrialSlowArgument rate)) ψ
    let V := graphTrialSmoothedProfile Q P wave
    graphTrialResidual p δ ψ (fun θ q ↦ V (graphTrialProfileOrbit rate θ q))
      (acousticFastPhase h δ z.1) (graphTrialClockRestriction h δ z) =
      graphTrialClockResidual p rate h δ g V (graphTrialClock rate h δ z) := by
  dsimp only
  have hV : ContDiffOn ℝ ∞ (graphTrialSmoothedProfile Q P wave) {r | 0 < r.1.2.1} := by
    let arg := fun r : (E × ℝ × ℝ) × ST ↦ Q ((r.1.1, r.1.2.2), r.2)
    let D := fun r : (E × ℝ × ℝ) × ST ↦ (r.1.2.1, arg r)
    have ht : ContDiff ℝ ∞ (fun r : (E × ℝ × ℝ) × ST ↦ r.1.2) := contDiff_snd.comp contDiff_fst
    have ha : ContDiff ℝ ∞ arg :=
      Q.contDiff.comp ((contDiff_fst.fst.prodMk ht.snd).prodMk contDiff_snd)
    have hD : ContDiff ℝ ∞ D := ht.fst.prodMk ha
    have hsum : ContDiffOn ℝ ∞
        (fun r : ℝ × W ↦ trialSmoothedSum (Finset.Icc 2 200) id wave r.1 r.2) (Ioi 0 ×ˢ univ) :=
      contDiffOn_trialSmoothedSum _ _ _ hwave
    have hsumD : ContDiffOn ℝ ∞
        (fun r : (E × ℝ × ℝ) × ST ↦ trialSmoothedSum (Finset.Icc 2 200) id wave r.1.2.1 (arg r))
        {r | 0 < r.1.2.1} :=
      hsum.comp (f := D) hD.contDiffOn (fun _ hr ↦ ⟨hr, mem_univ _⟩)
    exact (hP.comp ha).contDiffOn.add hsumD
  exact graphTrialResidual_eq_clockResidual rate hh
    (hbase.comp (L.comp (graphTrialSlowArgument rate)).contDiff)
    (contDiffOn_graphTrialSmoothedOrbit _ hbase.continuous hcorr) hz hV hs hr

end Smoothed

end NLW
