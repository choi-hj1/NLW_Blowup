module

public import NLW.Acoustic.VanishCloseRayGeomOuterField

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The weighted geometry of the low states

Section 7.7: the pointwise estimates behind (7.4) for class (ii), as `ResolvedRayWeightedGeometry`
on a set of low states, for the copy speed `√(1 + 2 α)`, given the lower bound of the rate in the
core (`hcore`), the error budget (`hbudget`) and the other hypotheses of the theorem. The null
coordinate is modified near the center, where it is not differentiable; the coordinates used only
for `κ ≤ K` are set to zero elsewhere.

* `rayGeomOuterStates`: the closed set of states with `κ ≤ K`.
* `RayGeomPhaseData.weightedGeometry`: the geometry.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "RayT" => TorusRayPhase Space
local notation "RayR" => ResolvedRayPhase Space
local notation "Base" => TorusPhase × Space
local notation "Angles" => ℝ × ℝ
local notation "Seed" => Angles × ℝ × Space

/-- The states over the torus and the closed ball with unit direction and `κ ≤ K`. -/
@[expose] def rayGeomOuterStates (R α L K : ℝ) : Set RayR :=
  {x | x.1 ∈ torusPhaseSet ∧ x.2.1 ∈ closedBall (0 : Space) R ∧ x.2.2.2 ∈ sphere (0 : Space) 1 ∧
    rayGeomKappa α L x.2.1 ≤ K}

variable {R₀ : ℝ} {ι : Type*} {S : GraphJoinPlateauLimitSymbols R₀} {f Zt : Base → ℝ}
  {q α L K ε Λ d C c C₁ η L₁ L₂ : ℝ} {rate : Angles}
  {center : ι → Metric.sphere (0 : Space) (nullSphereRadius (α * L))} {Gc Zs : Seed → ℝ}

/-- The outer states form a closed set. -/
theorem isClosed_rayGeomOuterStates (h : RayGeomRange α L K ε Λ C c K) (R : ℝ) :
    IsClosed (rayGeomOuterStates R α L K) :=
  (isCompact_torusPhaseSet.isClosed.preimage continuous_fst).inter
    ((isClosed_closedBall.preimage continuous_snd.fst).inter
      ((isClosed_sphere.preimage continuous_snd.snd.snd).inter
        (isClosed_le (h.continuous_kappa.comp continuous_snd.fst) continuous_const)))

/-- A function which is continuous on a closed set, extended by zero, is measurable. -/
private theorem measurable_indicator_of_continuousOn {T : Set RayR} (hT : IsClosed T) {g : RayR → ℝ}
    (hg : ContinuousOn g T) : Measurable (T.indicator g) := by
  classical
  have h := ContinuousOn.measurable_piecewise hg (continuousOn_const (c := (0 : ℝ)) (s := Tᶜ))
    hT.measurableSet
  rwa [← Set.piecewise_eq_indicator] at *

/-- The outer cosine and the radial coefficient are continuous on the outer states. -/
private theorem continuousOn_outer (hd : RayGeomPhaseData S f q α L K ε Λ d C c rate center Gc)
    (h : RayGeomRange α L K ε Λ C c K)
    (hreg : ∀ x ∈ rayGeomOuterStates R₀ α L K,
      ContinuousAt (S.pathCosine (pathOuterCoordinate f)) (resolvedRayUnit x)) :
    ContinuousOn (fun x : RayR ↦ S.pathCosine (pathOuterCoordinate f) (resolvedRayUnit x))
        (rayGeomOuterStates R₀ α L K) ∧
      ContinuousOn (fun x : RayR ↦ rayGeomRadialRead α L f (x.1, x.2.1))
        (rayGeomOuterStates R₀ α L K) := by
  refine ⟨fun x hx ↦ ((hreg x hx).comp
    (resolvedRayUnit (E := Space)).continuous.continuousAt).continuousWithinAt, fun x hx ↦ ?_⟩
  have h₁ : ContinuousAt (rayGeomRadialRead α L f) (x.1, x.2.1) :=
    continuousAt_rayGeomRadialRead hd.symbols.smooth (h.ne_zero hx.2.2.2)
  exact (ContinuousAt.comp (g := rayGeomRadialRead α L f) (f := fun x : RayR ↦ (x.1, x.2.1)) h₁
    (continuous_fst.prodMk continuous_snd.fst).continuousAt).continuousWithinAt

/-- **The weighted geometry of the low states** (Section 7.7). The hypothesis `hcore` is the lower
bound of the expansion rate in the core, and `hbudget` is the smallness of all errors against `1/2`,
in the order of the paper. -/
theorem RayGeomPhaseData.weightedGeometry
    (hd : RayGeomPhaseData S f q α L K ε Λ d C c rate center Gc)
    (h : RayGeomRange α L K ε Λ C c K) (hBα : 16 * (α * rayOuterConst C K ^ 3) ≤ 1)
    (hCε : C * ε ≤ 1)
    (hZ : RayPhasePrimitive (nullSphereRadius (α * L)) K ε η C C₁ L₁ L₂ rate Gc Zs)
    (hZt : RayGeomPrimitiveData S.Ω rate f Zt R₀ α L K Gc Zs)
    (hcone : ∀ y ∈ closedBall (0 : Space) R₀, -(1 / 4 : ℝ) < rayGeomKappa α L y)
    (hreg : ∀ x ∈ rayGeomOuterStates R₀ α L K,
      ContinuousAt (S.pathCosine (pathOuterCoordinate f)) (resolvedRayUnit x))
    {N δ C₀ coreLoss : ℝ} {states : Set RayR} (hstates : states ⊆ vanishCloseLowStates S N)
    (hC₁ : 0 ≤ C₁) (hη : 0 ≤ η) (hC₀ : 0 ≤ C₀) (hcoreLoss : 0 ≤ coreLoss)
    (hcore : ∀ x ∈ states, K < rayGeomKappa α L x.2.1 →
      -coreLoss ≤ resolvedRayError S.k S.mom S.Ω x)
    (hbudget : let e₀ := raySmallMotionError α (5 * C * K) (rayOuterConst C K) C (C * ε)
      max C₀ 1 * (2 * rayGeomWeightConst C K C₁ * (4 * (2 * (C₁ * ε) + e₀) +
        √(4 * (2 * (C₁ * ε) + e₀))) + (rayGeomRateLoss α ε C K + rayGeomPrimitiveLoss α ε C K C₁ C₀)) +
          C₀ * max coreLoss (η + C / Λ ^ 2) < 1 / 2)
    (g : ResolvedRayOrientation states (resolvedRayVelocity S.k S.mom S.Ω δ) C₀) :
    Nonempty (ResolvedRayWeightedGeometry g (√(1 + 2 * α))) := by
  have hα := h.α_pos
  have hL := h.L_pos
  have hK := h.K_nonneg
  have hC := h.one_le_C
  have hC' : 0 < C := one_pos.trans_le hC
  have hP : 0 < 5 * C * K := by
    have := h.two_le
    positivity
  set T := rayGeomOuterStates R₀ α L K with hT
  have hTc : IsClosed T := isClosed_rayGeomOuterStates h R₀
  let no : RayR → ℝ := fun x ↦ S.pathCosine (pathOuterCoordinate f) (resolvedRayUnit x)
  let Rr : RayR → ℝ := fun x ↦ rayGeomRadialRead α L f (x.1, x.2.1)
  let κf : RayR → ℝ := fun x ↦ rayGeomCapKappa α L K x.2.1
  let Zf : RayR → ℝ := fun x ↦ Zt (x.1, x.2.1)
  let sg : Bool → ℝ := fun d ↦ if d then 1 else -1
  have hsg (d : Bool) : sg d ^ 2 = 1 := by cases d <;> simp [sg]
  obtain ⟨hnoc, hRc⟩ := continuousOn_outer hd h hreg
  have hmem {x : RayR} (hx : x ∈ states) (hκ : κf x ≤ K) : x ∈ T := by
    have hx' := hstates hx
    refine ⟨hx'.1.1, hx'.2.1, mem_sphere_zero_iff_norm.mpr hx'.1.2.2, ?_⟩
    by_contra! hlt
    exact ((lt_rayGeomCapKappa_iff hα hL hK h.core x.2.1).2 hlt).not_ge hκ
  have houter {x : RayR} (hx : x ∈ states) (hκ : κf x ≤ K) :=
    hd.outer_field h hBα hCε hZ hZt hcone (hstates hx) (hmem hx hκ).2.2.2
  -- the lower bound of the radial coefficient on the closed set
  have hTpos : ∀ x ∈ T, 0 < Rr x := by
    intro x hx
    have hx' : ((x.1, x.2.1, 0, x.2.2.2) : RayR) ∈ vanishCloseLowStates S 0 :=
      rayGeomDirections_subset S ⟨hx.1, hx.2.1, rfl, hx.2.2.1⟩
    exact (div_pos one_pos hP).trans_le (hd.outer_field h hBα hCε hZ hZt hcone hx' hx.2.2.2).1
  -- the choice of the phase part
  have hchoice : ∀ x : RayR, ∃ z : ℝ × ℝ × ℝ, x ∈ states → κf x ≤ K →
      z.2.1 - η ≤ z.1 ∧ |z.2.2| ≤ C / Λ ^ 2 ∧ ∀ s : ℝ, s ^ 2 = 1 → ∀ δ v V : ℝ, |v| ≤ V →
        let X := (1 - s * no x) / α / Rr x
        let u := (torusRayVelocity S.k S.mom S.Ω δ (resolvedRayUnit x) v).2.1
        let loss := rayGeomControlConst α C K C₁ * |v - s * √(1 + 2 * α)|
        0 ≤ (1 - s * no x) / α ∧
        X / 4 - (rayGeomKappa α L x.2.1 - 1 / Rr x) -
          (raySmallMotionError α (5 * C * K) (rayOuterConst C K) C (C * ε) + loss) ≤
            s * rayGeomKappaRate α L x.2.1 u ∧
        |resolvedRayError S.k S.mom S.Ω x - (z.1 + z.2.2)| ≤
          rayGeomWeightConst C K C₁ * (X + √X) + rayGeomRateLoss α ε C K + loss ∧
        |v * z.2.1 + fderiv ℝ Zt (x.1, x.2.1) (-v • torusAngularVelocity S.Ω x.1, u)| ≤
          rayGeomWeightConst C K C₁ * (X + |rayGeomKappa α L x.2.1 - 1 / Rr x| + √X) +
            rayGeomPrimitiveLoss α ε C K C₁ V + loss := by
    intro x
    by_cases hx : x ∈ states ∧ κf x ≤ K
    · obtain ⟨-, -, -, ph, pa, ra, h₁, h₂, h₃⟩ := houter hx.1 hx.2
      exact ⟨(ph, pa, ra), fun _ _ ↦ ⟨h₁, h₂, h₃⟩⟩
    · exact ⟨0, fun h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ hx⟩
  choose zf hzf using hchoice
  obtain ⟨Dm, hDm⟩ := exists_resolvedRayError_le S
  obtain ⟨Zm, hZm⟩ : ∃ Zm : ℝ, ∀ x ∈ states, Zf x ≤ Zm := by
    have hcomp := isCompact_torusPhaseSet.prod (isCompact_closedBall (0 : Space) R₀)
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (f := Zt) fun z hz ↦
      (hZt.regular z.1 hz.1 z.2 hz.2).continuousAt.continuousWithinAt
    exact ⟨M, fun x hx ↦ (le_abs_self _).trans
      (hM (x.1, x.2.1) ⟨(hstates hx).1.1, (hstates hx).2.1⟩)⟩
  have hlip : 0 ≤ rayGeomControlConst α C K C₁ := by
    have : 0 ≤ rayOuterConst C K := by
      rw [rayOuterConst]
      positivity
    rw [rayGeomControlConst, raySmallMotionLip]
    positivity
  have hB₀ : 0 ≤ rayOuterConst C K := by rw [rayOuterConst]; positivity
  have he₀ : 0 ≤ raySmallMotionError α (5 * C * K) (rayOuterConst C K) C (C * ε) := by
    rw [raySmallMotionError]
    positivity
  have hεp := h.ε_pos
  have hWc : 0 ≤ rayGeomWeightConst C K C₁ := by
    rw [rayGeomWeightConst, rayGeomRateConst]
    positivity
  -- the derivatives along the resolved field
  have hκd {x : RayR} (hx : x ∈ states) (hκ : κf x ≤ K) (v : ℝ) :
      fderiv ℝ κf x (resolvedRayVelocity S.k S.mom S.Ω δ x v) = rayGeomKappaRate α L x.2.1
        (torusRayVelocity S.k S.mom S.Ω δ (resolvedRayUnit x) v).2.1 := by
    have hκ' := (hmem hx hκ).2.2.2
    have hx₀ : x.2.1 ≠ 0 := h.ne_zero hκ'
    let G : Base → ℝ := fun z ↦ rayGeomCapKappa α L K z.2
    have hd₁ : DifferentiableAt ℝ (rayGeomCapKappa α L K) x.2.1 :=
      (contDiff_rayGeomCapKappa hα hL hK h.core).contDiffAt.differentiableAt (by simp)
    have hG : HasFDerivAt G ((fderiv ℝ (rayGeomCapKappa α L K) x.2.1).comp
        (ContinuousLinearMap.snd ℝ TorusPhase Space)) (x.1, x.2.1) := by
      have h₀ : HasFDerivAt (rayGeomCapKappa α L K) (fderiv ℝ (rayGeomCapKappa α L K) x.2.1)
        ((Prod.snd : Base → Space) (x.1, x.2.1)) := hd₁.hasFDerivAt
      exact h₀.comp (x.1, x.2.1) hasFDerivAt_snd
    have h₁ := fderiv_comp_resolvedRayBase (k := S.k) (m := S.mom) (Ω := S.Ω) (δ := δ) (v := v)
      (q := x) hG.differentiableAt
    change fderiv ℝ (fun x : RayR ↦ G (x.1, x.2.1)) x _ = _
    rw [h₁, hG.fderiv]
    change fderiv ℝ (rayGeomCapKappa α L K) x.2.1 _ = _
    rw [(rayGeomCapKappa_eventuallyEq hα hL hK h.core hκ').fderiv_eq,
      fderiv_rayGeomKappa hα hL hx₀]
    rfl
  have hZd {x : RayR} (hx : x ∈ states) (v : ℝ) :
      fderiv ℝ Zf x (resolvedRayVelocity S.k S.mom S.Ω δ x v) = fderiv ℝ Zt (x.1, x.2.1)
        (-v • torusAngularVelocity S.Ω x.1,
          (torusRayVelocity S.k S.mom S.Ω δ (resolvedRayUnit x) v).2.1) :=
    fderiv_comp_resolvedRayBase ((hZt.regular x.1 (hstates hx).1.1 x.2.1
      (hstates hx).2.1).differentiableAt (by simp))
  have hP₀ : ContinuousOn (fun x : RayR ↦ rayGeomKappa α L x.2.1 - 1 / Rr x) T :=
    (h.continuous_kappa.comp continuous_snd.fst).continuousOn.sub
      (continuousOn_const.div hRc fun x hx ↦ (hTpos x hx).ne')
  -- the signed quantities
  have hloss (d : Bool) (v : ℝ) : |v - (if d then √(1 + 2 * α) else -√(1 + 2 * α))| =
      |v - sg d * √(1 + 2 * α)| := by
    cases d <;> simp [sg]
  exact ⟨
    { κ := κf
      gap := fun d ↦ T.indicator fun x ↦ (1 - sg d * no x) / α
      R := T.indicator Rr
      P := T.indicator fun x ↦ rayGeomKappa α L x.2.1 - 1 / Rr x
      Z := Zf
      phase := fun x ↦ (zf x).1
      phaseA := fun x ↦ (zf x).2.1
      radial := fun x ↦ (zf x).2.2
      K := K
      κMin := -(1 / 4)
      ZMax := Zm
      G := 2 / α * (5 * C * K) + (K + 1 + 5 * C * K)
      D := Dm
      ε := C₁ * ε
      radialError := raySmallMotionError α (5 * C * K) (rayOuterConst C K) C (C * ε)
      A := rayGeomWeightConst C K C₁
      rateLoss := rayGeomRateLoss α ε C K
      motionLoss := rayGeomPrimitiveLoss α ε C K C₁ C₀
      coreLoss := coreLoss
      phaseLoss := η
      radialLoss := C / Λ ^ 2
      controlLoss := rayGeomControlConst α C K C₁
      κ_smooth := fun x _ ↦ ((contDiff_rayGeomCapKappa hα hL hK h.core).contDiffAt).comp x
        contDiffAt_snd.fst
      Z_smooth := fun x hx ↦ ContDiffAt.comp (g := Zt) (f := fun x : RayR ↦ (x.1, x.2.1)) x
        (hZt.regular x.1 (hstates hx).1.1 x.2.1 (hstates hx).2.1)
        (contDiffAt_fst.prodMk contDiffAt_snd.fst)
      κ_measurable := ((contDiff_rayGeomCapKappa hα hL hK h.core).continuous.comp
        continuous_snd.fst).measurable
      gap_measurable := fun d ↦ measurable_indicator_of_continuousOn hTc
        ((continuousOn_const.sub (continuousOn_const.mul hnoc)).div_const α)
      R_measurable := measurable_indicator_of_continuousOn hTc hRc
      P_measurable := measurable_indicator_of_continuousOn hTc hP₀
      κ_lower := fun x hx ↦ by
        rcases le_or_gt (κf x) K with hκ | hκ
        · have h₁ : κf x = rayGeomKappa α L x.2.1 :=
            (rayGeomCapKappa_eventuallyEq hα hL hK h.core (hmem hx hκ).2.2.2).eq_of_nhds
          rw [h₁]
          exact (hcone _ (hstates hx).2.1).le
        · linarith only [hκ, hK]
      Z_upper := hZm
      gap_bound := fun d x hx hκ ↦ by
        have hxT := hmem hx hκ
        obtain ⟨r₁, -, r₂, -⟩ := houter hx hκ
        obtain ⟨g₁, -⟩ := (hzf x hx hκ).2.2 (sg d) (hsg d) 0 0 0 (by rw [abs_zero])
        rw [indicator_of_mem hxT, indicator_of_mem hxT, indicator_of_mem hxT]
        have hR := hTpos x hxT
        have hRi : 1 / Rr x ≤ 5 * C * K := by
          rw [div_le_iff₀ hR]
          rw [div_le_iff₀ hP] at r₁
          change 1 ≤ Rr x * _ at r₁
          linarith only [r₁]
        have hRi₀ : 0 ≤ 1 / Rr x := by positivity
        refine ⟨div_nonneg g₁ hR.le, add_le_add ?_ ?_⟩
        · have h₁ : (1 - sg d * no x) / α ≤ 2 / α := by
            gcongr
            obtain ⟨n₁, n₂⟩ := abs_le.mp r₂
            change -1 ≤ no x at n₁
            change no x ≤ 1 at n₂
            cases d
            · change 1 - -1 * no x ≤ 2
              linarith only [n₂]
            · change 1 - 1 * no x ≤ 2
              linarith only [n₁]
          rw [div_eq_mul_one_div]
          exact mul_le_mul h₁ hRi hRi₀ (by positivity)
        · have h₁ := hcone _ (hstates hx).2.1
          have h₂ := hxT.2.2.2
          exact abs_le.mpr ⟨by linarith only [h₁, hRi, hK], by linarith only [h₂, hRi₀, hP]⟩
      error_bound := fun x hx ↦ hDm N x (hstates hx)
      G_nonneg := by positivity
      ε_nonneg := by positivity
      radialError_nonneg := he₀
      A_nonneg := hWc
      rateLoss_nonneg := by
        rw [rayGeomRateLoss]
        have := h.two_le
        positivity
      motionLoss_nonneg := by
        rw [rayGeomPrimitiveLoss]
        have := h.two_le
        positivity
      coreLoss_nonneg := hcoreLoss
      phaseLoss_nonneg := hη
      radialLoss_nonneg := by positivity
      controlLoss_nonneg := hlip
      budget := hbudget
      core := fun x hx hκ v _ ↦ by
        have hκ' := (lt_rayGeomCapKappa_iff hα hL hK h.core x.2.1).1 hκ
        refine ⟨hcore x hx hκ', ?_⟩
        rw [hZd hx v]
        obtain ⟨θ, -, horb⟩ := hZt.angle x.1 (hstates hx).1.1
        exact rayGeomPrimitive_core hα hL horb ((hZt.regular x.1 (hstates hx).1.1 x.2.1
          (hstates hx).2.1).differentiableAt (by simp)) hκ' _ _
      outer := fun d x hx _ _ _ hκ v hv ↦ by
        have hxT := hmem hx hκ
        obtain ⟨z₁, z₂, z₃⟩ := hzf x hx hκ
        obtain ⟨g₁, g₂, g₃, g₄⟩ := z₃ (sg d) (hsg d) δ v C₀ hv
        have hdef := (houter hx hκ).2.1
        rw [indicator_of_mem hxT, indicator_of_mem hxT, indicator_of_mem hxT, hloss d v]
        dsimp only
        rw [hκd hx hκ v, hZd hx v]
        refine ⟨g₁, hTpos x hxT, hdef, ?_, z₁, z₂, g₃, g₄⟩
        refine g₂.trans (le_of_eq ?_)
        cases d <;> simp [sg] }⟩

end NLW
