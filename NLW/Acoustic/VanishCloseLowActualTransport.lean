module

public import NLW.Acoustic.VanishCloseLowActualBasic

import all NLW.Acoustic.GraphCarrierUniformFamily
import all NLW.Acoustic.VanishCloseLowActualQuantize
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The saturated transport of a displacement

Lemma 8.2. The saturated weighted transport of a displacement is bounded by the bracket norm and the
residual. The constant is uniform in the metric, the drift and the potential, which change with the
scale.

* `vanishCloseLowActualSaturated`: the saturated transport.
* `exists_lowActual_saturated_le`: the bound of the saturated transport.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space
local notation "Mat" => (Space →L[ℝ] Space)
local notation "chart" => graphTrialProductChart

/-- The saturated weighted transport of a displacement on the Fourier side. -/
@[expose] def vanishCloseLowActualSaturated (H : ℝ → ℝ) (B : Fin 3 → CT → ℝ) (w : CT → ℂ) (x : FT) : ℂ :=
  carrierQ (H x.1) (adjointAngularFrequency x.2) •
    scalarSpatialFourier (fun y ↦ H y.1 • scalarTransport B w y) x

variable {K : Set Space} {y₀ : Space} {D δ : ℝ} {p : ℕ} {P : ℝ → ℝ}

private theorem field_coordinate {b : ℝ → Space → Space}
    (hb : VanishCloseLowActualField K y₀ D b)
    (i : Fin 3) : VanishCloseLowActualField K y₀ D fun t y ↦ b t y i :=
  field_component hb (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [one_mul]
      exact PiLp.norm_apply_le v i)

/-- The time derivative of a drift coordinate is the coordinate of the drift rate. -/
private theorem timeJet_coordinate {b b' : ℝ → Space → Space} {f : FT → ℝ} {i : Fin 3}
    (hf : ContDiff ℝ ∞ f) (hfb : ∀ z : FT, f z = b z.1 z.2 i)
    (hb : ∀ t y, HasDerivAt (fun s ↦ b s y) (b' t y) t) (z : FT) :
    graphAdjointTimeJet 1 f z = b' z.1 z.2 i := by
  have h₁ : HasFDerivAt f (fderiv ℝ f z) (z.1, z.2) := (hf.differentiable (by simp) z).hasFDerivAt
  have h₂ : HasDerivAt (fun s : ℝ ↦ ((s, z.2) : FT)) ((1 : ℝ), (0 : Space)) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
  have h₃ : HasDerivAt (fun s ↦ f (s, z.2)) (fderiv ℝ f z (1, 0)) z.1 := h₁.comp_hasDerivAt z.1 h₂
  have h₄ : HasDerivAt (fun s ↦ b s z.2 i) (b' z.1 z.2 i) z.1 :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt z.1 (hb z.1 z.2)
  exact h₃.unique (h₄.congr_of_eventuallyEq (.of_forall fun s ↦ hfb (s, z.2)))

/-- Lemma 8.2. The saturated transport is bounded by the bracket norm and the residual, uniformly in
the geometry. The metric is the identity and the drift and the potential vanish outside `K`. -/
theorem exists_lowActual_saturated_le (hK : IsCompact K) (y₀ : Space) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (c κ : ℝ) (hP : ContDiff ℝ ∞ P) {N : ℝ} (hN : ∀ a, |(p : ℝ) * P a ^ (p - 1)| ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A A' : ℝ → Space → Mat} {b b' : ℝ → Space → Space} {h : ℝ} {θ : ℝ → ℝ}
      {B : Fin 3 → CT → ℝ} {G : Fin 3 → Fin 3 → CT → ℝ} {W : CT → ℝ} {w : CT → ℂ},
      VanishCloseLowActualGeometry K y₀ κ D δ A A' b (carrierScale h δ) θ →
      VanishCloseLowActualField K y₀ D b' → (∀ t y, HasDerivAt (fun s ↦ b s y) (b' t y) t) →
      (∀ t, b t y₀ = 0) → (∀ t, A t y₀ = ContinuousLinearMap.id ℝ Space) →
      (∀ i, ContDiff ℝ ∞ (B i)) → (∀ i (y : CT), B i y = b y.1 (WithLp.toLp 2 y.2) i) →
      (∀ i j (y : CT), G i j y = A y.1 (WithLp.toLp 2 y.2) (EuclideanSpace.single j 1) i) →
      ContDiff ℝ ∞ W → (∀ y, |W y| ≤ D) → (∀ y : CT, WithLp.toLp 2 y.2 ∉ K → W y = 0) →
      0 < h → h ≤ 1 → ContDiff ℝ ∞ w → HasCompactSupport w → (∀ x ∈ tsupport w, 0 ≤ x.1) →
      MemLp (vanishCloseLowActualSaturated (carrierScale h δ) B w) 2 volume ∧
        lpNorm (vanishCloseLowActualSaturated (carrierScale h δ) B w) 2 volume ≤
          C * (adjointBracketNorm w +
            scalarL2Norm (vanishCloseLowActualResidual p P (carrierScale h δ) θ B G W c w)) := by
  have hN₀ : 0 ≤ N := (abs_nonneg _).trans (hN 0)
  let M := 1 + D + N
  have hM : 1 ≤ M := by dsimp only [M]; linarith only [hD, hN₀]
  have hDM : D ≤ M := by dsimp only [M]; linarith only [hN₀]
  have hNM : N ≤ M := by dsimp only [M]; linarith only [hD]
  obtain ⟨J₁, hJ₁, hslab⟩ := exists_temperate_carrier_fields_on_slab hK hD
  obtain ⟨C, hC, hest⟩ := exists_uniform_saturated_carrier_transport_le hK hJ₁ hM hδ c
  refine ⟨C, hC, ?_⟩
  intro A A' b b' h θ B G W w hgeo hb' hbb hb₀ hA₀ hB hBb hGA hW hWD hWK hh hh₁ hw hwc hstart
  have hG := contDiff_vanishCloseLowActual_metric hgeo hGA
  have hH := contDiff_vanishCloseLowActual_scale hgeo.hasDerivAt_scale
  have hθ := contDiff_vanishCloseLowActual_angle hH hgeo.scale_pos hgeo.hasDerivAt_angle
  let B₁ (i : Fin 3) (z : FT) : ℝ := B i (chart z)
  let G₁ (i j : Fin 3) (z : FT) : ℝ := G i j (chart z)
  let W₁ (z : FT) : ℝ := W (chart z)
  have hB₁ (i : Fin 3) : ContDiff ℝ ∞ (B₁ i) := (hB i).comp graphTrialProductChart.contDiff
  have hG₁ (i j : Fin 3) : ContDiff ℝ ∞ (G₁ i j) := (hG i j).comp graphTrialProductChart.contDiff
  have hW₁ : ContDiff ℝ ∞ W₁ := hW.comp graphTrialProductChart.contDiff
  have hBz (i : Fin 3) (z : FT) : B₁ i z = b z.1 z.2 i := hBb i (chart z)
  have hGz (i j : Fin 3) (z : FT) : G₁ i j z = A z.1 z.2 (EuclideanSpace.single j 1) i :=
    hGA i j (chart z)
  have hBt (i : Fin 3) (z : FT) : graphAdjointTimeJet 1 (B₁ i) z = b' z.1 z.2 i :=
    timeJet_coordinate (hB₁ i) (hBz i) hbb z
  have hout (z : FT) (hz : z.2 ∉ K) : (∀ i, B₁ i z = 0) ∧
      (∀ i j, G₁ i j z = if i = j then 1 else 0) ∧ W₁ z = 0 := by
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_, hWK _ hz⟩
    · rw [hBz, hgeo.drift.exterior _ _ hz, hb₀]
      rfl
    · rw [hGz, hgeo.metric.exterior _ _ hz, hA₀]
      simp
  have hGle (i j : Fin 3) (z : FT) : |G₁ i j z| ≤ M := by
    have h₁ := (field_entry hgeo.metric i j).jets z.1 0 (by norm_num) z.2
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h₁
    rw [hGz]
    exact h₁.trans hDM
  obtain ⟨right, hright⟩ := (hwc.image continuous_fst).bddAbove
  obtain ⟨B₂, G₂, W₂, hB₂, hG₂, hW₂, hBj, hBtj, hBs, hBts, hGj, hGo, hGM, hWM, hBe, hGe, hWe⟩ :=
    hslab hB₁ hG₁ hW₁
      (fun i a n hn y ↦ by
        simp only [hBz]
        exact (field_coordinate hgeo.drift i).jets a n (hn.trans (by norm_num)) y)
      (fun i a n hn y ↦ by
        simp only [hBt]
        exact (field_coordinate hb' i).jets a n (hn.trans (by norm_num)) y)
      (fun i j a n hn y ↦ by
        simp only [hGz]
        exact (field_entry hgeo.metric i j).jets a n (hn.trans (by norm_num)) y)
      hout hM hGle (fun z ↦ (hWD _).trans hDM) (-1) (right + 1)
  let S : Set CT := Ioo (-1) (right + 1) ×ˢ univ
  have hwS : tsupport w ⊆ S := fun x hx ↦
    ⟨⟨neg_one_lt_zero.trans_le (hstart x hx), (hright ⟨x, hx, rfl⟩).trans_lt (lt_add_one _)⟩, mem_univ _⟩
  let e := graphTrialProductChart.symm
  have hchart (x : CT) (hx : x ∈ S) : e x ∈ Ioo (-1) (right + 1) ×ˢ (univ : Set Space) :=
    ⟨hx.1, mem_univ _⟩
  have he (x : CT) : chart (e x) = x := graphTrialProductChart.apply_symm_apply x
  let V₀ (a : ℝ) : ℝ := (p : ℝ) * P (θ a) ^ (p - 1)
  have hV₀ : ContDiff ℝ ∞ V₀ := contDiff_const.mul ((hP.comp hθ).pow _)
  have heq := scalar_adjoint_images_eq_of_eqOn_tsupport (isOpen_Ioo.prod isOpen_univ) hwS c
    (B := fun i ↦ B₂ i ∘ e) (B' := B) (b := fun i j ↦ G₂ i j ∘ e) (b' := G)
    (V := fun x ↦ (carrierScale h δ x.1)⁻¹ ^ 2 * V₀ x.1 + W₂ (e x))
    (V' := fun x ↦ (carrierScale h δ x.1)⁻¹ ^ 2 * V₀ x.1 + W x)
    (fun i x hx ↦ (hBe i (hchart x hx)).trans (congrArg (B i) (he x)))
    (fun i j x hx ↦ (hGe i j (hchart x hx)).trans (congrArg (G i j) (he x)))
    (fun x hx ↦ congrArg (fun a ↦ (carrierScale h δ x.1)⁻¹ ^ 2 * V₀ x.1 + a)
      ((hWe (hchart x hx)).trans (congrArg W (he x))))
  have hfin := hest hB₂ hG₂ hBj hBtj hBs hBts hGj hGo hGM hh hh₁ hV₀ hW₂
    (fun a ↦ (hN _).trans hNM) (fun x ↦ hWM _) hw hwc hstart
  dsimp only at hfin
  rw [heq.1] at hfin
  have hres : vanishCloseLowActualResidual p P (carrierScale h δ) θ B G W c w =
      scalarShiftedOperator B G (fun x ↦ (carrierScale h δ x.1)⁻¹ ^ 2 * V₀ x.1 + W x) c w := rfl
  rw [hres, ← heq.2]
  exact hfin

end NLW
