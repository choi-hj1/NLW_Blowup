module

public import NLW.Acoustic.VanishCloseRayGeomPhase
public import NLW.Acoustic.OuterPhaseJet

import Mathlib.Tactic.Linarith

/-! # The phase bounds depend only on the profile for `κ ≥ -1/4`

The inequalities of Theorem 2 are stated on `-1/4 ≤ κ ≤ K` with full derivatives, also at the
endpoint. Two profiles which agree for `κ > -1/4` and are twice differentiable at the endpoint have
the same derivatives of order at most two there, by continuity. Hence they satisfy the same
inequalities.

* `jet_eq_of_mem_closure`: equality of the derivatives on the closure of the set of agreement.
* `RayPhaseBounds.congr_profile`, `RayPhasePrimitive.congr_profile`: change of the profile.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Seed" => Angles × ℝ × Space

/-- Two functions which are twice continuously differentiable at a point in the closure of the set
near whose points they agree have the same derivatives of order at most two at this point. -/
theorem jet_eq_of_mem_closure {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) (hx : x ∈ closure {y | f =ᶠ[𝓝 y] g}) :
    fderiv ℝ f x = fderiv ℝ g x ∧ fderiv ℝ (fderiv ℝ f) x = fderiv ℝ (fderiv ℝ g) x := by
  have hne := mem_closure_iff_nhdsWithin_neBot.mp hx
  have h₁ {h : E → F} (hh : ContDiffAt ℝ 2 h x) : ContDiffAt ℝ 1 (fderiv ℝ h) x :=
    hh.fderiv_right (by norm_num)
  have h₂ {h : E → F} (hh : ContDiffAt ℝ 2 h x) : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ h)) x :=
    (h₁ hh).fderiv_right (by norm_num)
  have hle : 𝓝[{y | f =ᶠ[𝓝 y] g}] x ≤ 𝓝 x := nhdsWithin_le_nhds
  constructor
  · refine tendsto_nhds_unique_of_eventuallyEq ((h₁ hf).continuousAt.tendsto.mono_left hle)
      ((h₁ hg).continuousAt.tendsto.mono_left hle) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact Filter.EventuallyEq.fderiv_eq hy
  · refine tendsto_nhds_unique_of_eventuallyEq ((h₂ hf).continuousAt.tendsto.mono_left hle)
      ((h₂ hg).continuousAt.tendsto.mono_left hle) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (Filter.EventuallyEq.fderiv hy).fderiv_eq

variable {J κ : ℝ} {n : UnitSphere}

/-- The angular gradient depends only on the derivative at the point. -/
theorem angularGradient_congr {F F' : Profile → ℝ} (hF : DifferentiableAt ℝ F (0, κ, (n : Space)))
    (hF' : DifferentiableAt ℝ F' (0, κ, (n : Space)))
    (h : fderiv ℝ F' (0, κ, (n : Space)) = fderiv ℝ F (0, κ, (n : Space))) :
    phaseGraphAngularGradient J F' 0 κ n = phaseGraphAngularGradient J F 0 κ n := by
  have hi : HasFDerivAt (fun y : Space ↦ ((0, κ, y) : Profile))
      ((0 : Space →L[ℝ] ℝ).prod ((0 : Space →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space)))
      (n : Space) :=
    (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
  have h₁ : fderiv ℝ (fun y : Space ↦ F' (0, κ, y)) (n : Space) =
      fderiv ℝ (fun y : Space ↦ F (0, κ, y)) (n : Space) :=
    (HasFDerivAt.comp (n : Space) hF'.hasFDerivAt hi).fderiv.trans
      ((congrArg (fun A : Profile →L[ℝ] ℝ ↦ A.comp _) h).trans
        (HasFDerivAt.comp (n : Space) hF.hasFDerivAt hi).fderiv.symm)
  simp only [phaseGraphAngularGradient, sphericalGradientAtRadius, sphericalGradientAt, gradient, h₁]

/-- The quantities of (2.7), (2.8) and (2.9) for two profiles with the same derivatives of order at
most two at a point. -/
private theorem quantities_congr {G G' : Profile → ℝ} (hG : ContDiffAt ℝ 2 G (0, κ, (n : Space)))
    (hG' : ContDiffAt ℝ 2 G' (0, κ, (n : Space)))
    (h₁ : fderiv ℝ G' (0, κ, (n : Space)) = fderiv ℝ G (0, κ, (n : Space)))
    (h₂ : fderiv ℝ (fderiv ℝ G') (0, κ, (n : Space)) =
      fderiv ℝ (fderiv ℝ G) (0, κ, (n : Space))) :
    let q : Profile := (0, κ, (n : Space))
    let Ga := fun (F : Profile → ℝ) q ↦ fderiv ℝ F q (1, 0, 0)
    (phaseGraphRadial G' q = phaseGraphRadial G q ∧
      fderiv ℝ (phaseGraphRadial G') q = fderiv ℝ (phaseGraphRadial G) q ∧
      phaseGraphAngularGradient J (phaseGraphRadial G') 0 κ n =
        phaseGraphAngularGradient J (phaseGraphRadial G) 0 κ n) ∧
    phaseGraphAngularGradient J G' 0 κ n = phaseGraphAngularGradient J G 0 κ n ∧
    fderiv ℝ (Ga G') q = fderiv ℝ (Ga G) q ∧
    phaseGraphAngularGradient J (Ga G') 0 κ n = phaseGraphAngularGradient J (Ga G) 0 κ n ∧
    ∀ Y e : Space, ⟪(n : Space), Y⟫_ℝ = 0 → ⟪(n : Space), e⟫_ℝ = 0 →
      ⟪rayGeomHess J G' 0 κ n Y, e⟫_ℝ = ⟪rayGeomHess J G 0 κ n Y, e⟫_ℝ := by
  intro q Ga
  have hd {F : Profile → ℝ} (hF : ContDiffAt ℝ 2 F q) (v : Profile) :
      DifferentiableAt ℝ (fun q ↦ fderiv ℝ F q v) q :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const v)
  have hR {F : Profile → ℝ} (hF : ContDiffAt ℝ 2 F q) : DifferentiableAt ℝ (phaseGraphRadial F) q :=
    (hd hF (0, 1, 0)).const_mul 2
  have e₁ : fderiv ℝ (phaseGraphRadial G') q = fderiv ℝ (phaseGraphRadial G) q := by
    refine ContinuousLinearMap.ext fun w ↦ ?_
    rw [fderiv_outerPhase_radial hG', fderiv_outerPhase_radial hG, outerPhaseSecond,
      outerPhaseSecond, h₂]
  have e₂ : fderiv ℝ (Ga G') q = fderiv ℝ (Ga G) q := by
    refine ContinuousLinearMap.ext fun w ↦ ?_
    change fderiv ℝ (fun q ↦ fderiv ℝ G' q (1, 0, 0)) q w =
      fderiv ℝ (fun q ↦ fderiv ℝ G q (1, 0, 0)) q w
    rw [fderiv_outerPhase_first hG', fderiv_outerPhase_first hG, outerPhaseSecond, outerPhaseSecond,
      h₂]
  refine ⟨⟨?_, e₁, angularGradient_congr (hR hG) (hR hG') e₁⟩,
    angularGradient_congr (hG.differentiableAt (by simp)) (hG'.differentiableAt (by simp)) h₁, e₂,
    angularGradient_congr (hd hG _) (hd hG' _) e₂, fun Y e hY he ↦ ?_⟩
  · rw [phaseGraphRadial, phaseGraphRadial, h₁]
  · rw [inner_outerPhase_hessian hG' hY he, inner_outerPhase_hessian hG hY he, outerPhaseSecond,
      outerPhaseSecond, h₁, h₂]

/-- The slices of two profiles which agree for `κ > -1/4` have the same derivatives of order at most
two on `κ ≥ -1/4`. -/
private theorem slice_jet_eq {rate : Angles} {Gc Gc' : Seed → ℝ}
    (hag : ∀ x : Seed, -(1 / 4 : ℝ) < x.2.1 → Gc' x = Gc x) (θ : Angles) (hκ : -(1 / 4 : ℝ) ≤ κ)
    (h : ContDiffAt ℝ 2 Gc (θ, κ, (n : Space))) (h' : ContDiffAt ℝ 2 Gc' (θ, κ, (n : Space))) :
    let q : Profile := (0, κ, (n : Space))
    ContDiffAt ℝ 2 (rayGeomSlice rate θ Gc) q ∧ ContDiffAt ℝ 2 (rayGeomSlice rate θ Gc') q ∧
      fderiv ℝ (rayGeomSlice rate θ Gc') q = fderiv ℝ (rayGeomSlice rate θ Gc) q ∧
      fderiv ℝ (fderiv ℝ (rayGeomSlice rate θ Gc')) q =
        fderiv ℝ (fderiv ℝ (rayGeomSlice rate θ Gc)) q := by
  intro q
  have hs {F : Seed → ℝ} (hF : ContDiffAt ℝ 2 F (θ, κ, (n : Space))) :
      ContDiffAt ℝ 2 (rayGeomSlice rate θ F) q := by
    have hi : ContDiffAt ℝ 2 (fun q : Profile ↦ ((q.1 • rate + θ, q.2) : Seed)) q :=
      ((contDiffAt_fst.smul contDiffAt_const).add contDiffAt_const).prodMk contDiffAt_snd
    refine ContDiffAt.comp (g := F) q ?_ hi
    simpa only [q, zero_smul, zero_add] using hF
  refine ⟨hs h, hs h', jet_eq_of_mem_closure (hs h') (hs h) ?_⟩
  have hopen : ∀ z : Profile, -(1 / 4 : ℝ) < z.2.1 →
      rayGeomSlice rate θ Gc' =ᶠ[𝓝 z] rayGeomSlice rate θ Gc := by
    intro z hz
    filter_upwards [continuous_snd.fst.continuousAt.eventually (lt_mem_nhds hz)] with w hw
    exact hag _ hw
  have ht : Tendsto (fun t : ℝ ↦ ((0, κ + t, (n : Space)) : Profile)) (𝓝[>] 0) (𝓝 q) := by
    have hc : Continuous fun t : ℝ ↦ ((0, κ + t, (n : Space)) : Profile) := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [add_zero] using this
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have ht₀ : (0 : ℝ) < t := ht'
  exact hopen _ (show -(1 / 4 : ℝ) < κ + t by linarith only [ht₀, hκ])

variable {ι : Type*} {K ε Λ d C c η C₁ L₁ L₂ : ℝ} {rate : Angles}
  {center : ι → Metric.sphere (0 : Space) J} {Gc Gc' Zs : Seed → ℝ}

/-- **The phase bounds for another profile** with the same values for `κ > -1/4`. -/
theorem RayPhaseBounds.congr_profile (h : RayPhaseBounds J K ε Λ d C c rate center Gc) (hK : 2 ≤ K)
    (hag : ∀ x : Seed, -(1 / 4 : ℝ) < x.2.1 → Gc' x = Gc x)
    (hreg : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ n : UnitSphere,
      ContDiffAt ℝ 2 Gc' (θ, κ, (n : Space))) :
    RayPhaseBounds J K ε Λ d C c rate center Gc' := by
  have key (θ : Angles) {κ : ℝ} (hκ : κ ∈ Icc (-(1 / 4 : ℝ)) K) (n : UnitSphere) := by
    have hj := slice_jet_eq (rate := rate) hag θ hκ.1 (h.regular θ κ hκ n) (hreg θ κ hκ n)
    exact And.intro hj (quantities_congr (J := J) hj.1 hj.2.1 hj.2.2.1 hj.2.2.2)
  have h₂ {κ : ℝ} (hκ : κ ∈ Icc (-(1 / 4 : ℝ)) 2) : κ ∈ Icc (-(1 / 4 : ℝ)) K :=
    ⟨hκ.1, hκ.2.trans hK⟩
  refine ⟨hreg, fun θ κ hκ n ↦ ?_, fun θ κ hκ n y hy hO ↦ ?_, fun θ κ hκ n ↦ ?_, fun θ κ hκ n ↦ ?_⟩
  · obtain ⟨-, ⟨r₁, r₂, r₃⟩, -⟩ := key θ (h₂ hκ) n
    dsimp only at r₁ r₂ r₃ ⊢
    rw [r₁, r₂, r₃]
    exact h.near θ κ hκ n
  · obtain ⟨-, ⟨-, r₂, -⟩, -⟩ := key θ (h₂ hκ) n
    rw [r₂]
    exact h.near_sign θ κ hκ n y hy hO
  · obtain ⟨-, ⟨r₁, r₂, r₃⟩, -⟩ := key θ ⟨by linarith only [hκ.1], hκ.2⟩ n
    dsimp only at r₁ r₂ r₃ ⊢
    rw [r₁, r₂, r₃]
    exact h.far θ κ hκ n
  · obtain ⟨⟨-, -, j₁, -⟩, ⟨r₁, r₂, -⟩, g₁, g₂, g₃, g₄⟩ := key θ hκ n
    obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆⟩ := h.slow θ κ hκ n
    dsimp only at j₁ r₁ r₂ g₁ g₂ g₃ s₁ s₂ s₃ s₄ s₅ s₆ ⊢
    refine ⟨by rwa [j₁], by rwa [g₁], by rwa [g₂], by rwa [g₃], fun Y e hY he ↦ ?_, by rwa [r₁, r₂]⟩
    rw [g₄ Y e hY he]
    exact s₅ Y e hY he

/-- **The bounds of `Z_*` for another profile** with the same values for `κ > -1/4`. -/
theorem RayPhasePrimitive.congr_profile (h : RayPhasePrimitive J K ε η C C₁ L₁ L₂ rate Gc Zs)
    (hag : ∀ x : Seed, -(1 / 4 : ℝ) < x.2.1 → Gc' x = Gc x)
    (hreg₀ : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ n : UnitSphere,
      ContDiffAt ℝ 2 Gc (θ, κ, (n : Space)))
    (hreg : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ n : UnitSphere,
      ContDiffAt ℝ 2 Gc' (θ, κ, (n : Space))) :
    RayPhasePrimitive J K ε η C C₁ L₁ L₂ rate Gc' Zs := by
  have key (θ : Angles) {κ : ℝ} (hκ : κ ∈ Icc (-(1 / 4 : ℝ)) K) (n : UnitSphere) := by
    have hj := slice_jet_eq (rate := rate) hag θ hκ.1 (hreg₀ θ κ hκ n) (hreg θ κ hκ n)
    exact (quantities_congr (J := J) hj.1 hj.2.1 hj.2.2.1 hj.2.2.2).1
  refine ⟨h.regular, h.periodic_fst, h.periodic_snd, h.vanish, fun θ κ hκ n ↦ ?_,
    fun θ κ hκ n ↦ ?_, h.size, h.gradient⟩
  · obtain ⟨r₁, -, -⟩ := key θ hκ n
    rw [r₁]
    exact h.defect θ κ hκ n
  · obtain ⟨r₁, r₂, -⟩ := key θ hκ n
    dsimp only at r₁ r₂ ⊢
    rw [r₁, r₂]
    exact h.expansion θ κ hκ n

end NLW
