module

public import NLW.Scalar.LevelGapPhysicalFactors
public import NLW.Scalar.LevelGapSymbolCurves
public import NLW.Scalar.LevelScheduleBadOutput

import all NLW.Scalar.LevelGapPhysicalFactors
import all NLW.Scalar.LevelScheduleBadOutput
import all NLW.Scalar.LevelCutoffSymbol
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Ring

/-! # Shift estimates for time jets and lower displacement coefficients -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "KS" => ST × Space
local notation "dₓ" => physicalLevelSpatialDerivative
local notation "dₜ" => physicalLevelTimeDerivative

/-- The first-order coefficient in the physical displacement row. -/
@[expose] def levelDisplacementLinear (B : Fin 3 → ST → ℝ)
    (g : Fin 3 → Fin 3 → ST → ℝ) (b : ℝ) (i : Fin 3) (z : ST) : ℝ :=
  dₜ (B i) z + (∑ j, B j z * dₓ j (B i) z) +
    2 * physicalLevelTransportCorrection B b z * B i z - ∑ j, dₓ j (g j i) z

/-- The zeroth-order coefficient in the physical displacement row with the
spatially constant potential and the constant transport square removed. -/
@[expose] def levelDisplacementPotentialRemainder (B : Fin 3 → ST → ℝ)
    (W : ST → ℝ) (b : ℝ) (z : ST) : ℝ :=
  let c := physicalLevelTransportCorrection B b
  dₜ c z + (∑ i, B i z * dₓ i c z) + (c z) ^ 2 - b ^ 2 + W z

/-- The two lower coefficients give the exact physical displacement operator.
A time-only exterior potential enters solely by multiplication on each slice. -/
theorem physicalLevelDisplacementCoefficient_eq_lower_rows
    (B : Fin 3 → ST → ℝ) (g : Fin 3 → Fin 3 → ST → ℝ)
    (W u : ST → ℝ) (V₀ : ℝ → ℝ) (b : ℝ) (z : ST) :
    physicalLevelDisplacementCoefficient B g (fun q ↦ W q + V₀ q.1) b u z =
      (∑ i, ∑ j, (B i z * B j z - g i j z) * dₓ i (dₓ j u) z) +
      (∑ i, levelDisplacementLinear B g b i z * dₓ i u z) +
      (levelDisplacementPotentialRemainder B W b z + (b ^ 2 + V₀ z.1)) * u z := by
  simp only [physicalLevelDisplacementCoefficient, levelDisplacementLinear,
    levelDisplacementPotentialRemainder]
  ring

private theorem slice_spatial_deriv {f : ST → ℝ} (hf : ContDiff ℝ ∞ f)
    (a : ℝ) (i : Fin 3) (x : Space) :
    dₓ i f (a, x) = fderiv ℝ (fun y ↦ f (a, y)) x (levelGapSpatialDirection i) := by
  let L : Space →L[ℝ] ST := (0 : Space →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space)
  have hl : HasFDerivAt (fun y : Space ↦ (a, y)) L x := by
    simpa [L] using (hasFDerivAt_const (𝕜 := ℝ) a x).prodMk (hasFDerivAt_id x)
  have hh := ((hf.differentiable (by simp) (a, x)).hasFDerivAt.comp x hl).fderiv
  change _ = fderiv ℝ (f ∘ Prod.mk a) x _
  rw [hh]
  rfl

private theorem norm_slice_spatial_deriv_le {f : ST → ℝ} (hf : ContDiff ℝ ∞ f)
    (a : ℝ) (i : Fin 3) (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n (fun y ↦ dₓ i f (a, y)) x‖ ≤
      ‖levelGapSpatialDirection i‖ * ‖iteratedFDeriv ℝ (n + 1) (fun y ↦ f (a, y)) x‖ := by
  let F := fun y ↦ fderiv ℝ (fun y ↦ f (a, y)) y
  let L : (Space →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (levelGapSpatialDirection i)
  have hF : ContDiff ℝ ∞ F := (hf.comp (contDiff_const.prodMk contDiff_id)).fderiv_right (by simp)
  rw [show (fun y ↦ dₓ i f (a, y)) = L ∘ F from funext (slice_spatial_deriv hf a i)]
  refine (L.norm_iteratedFDeriv_comp_left hF.contDiffAt (by simp)).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun M ↦
      (M.le_opNorm _).trans_eq (mul_comm _ _))) (norm_nonneg _)

private theorem directional_zero_off {f : ST → ℝ} {K : Set Space} (hK : IsClosed K)
    {c : ℝ} (hout : ∀ a x, x ∉ K → f (a, x) = c)
    {a : ℝ} {x : Space} (hx : x ∉ K) (v : ST) :
    fderiv ℝ f (a, x) v = 0 := by
  have he : f =ᶠ[𝓝 (a, x)] (fun _ ↦ c) := by
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hx)]
      with z hz
    exact hout z.1 z.2 hz
  rw [he.fderiv_eq]
  rw [fderiv_const_apply]
  rfl

private abbrev RescaledJets (s₀ : ℝ) (ρ : ℝ → ℝ) (N : WithTop ℕ)
    (l : ℕ) (f : ST → ℝ) :=
  GraphAdjointGlobalJets s₀ ρ N (fun z ↦ (ρ z.1 ^ l)⁻¹ * f z)

private theorem jets_lower {s₀ : ℝ} {ρ : ℝ → ℝ} {N M : WithTop ℕ} {f : ST → ℝ}
    (hf : GraphAdjointGlobalJets s₀ ρ M f) (h : N ≤ M) : GraphAdjointGlobalJets s₀ ρ N f := by
  obtain ⟨C, hC, hb⟩ := hf.bounds
  exact ⟨hf.smooth, ⟨C, hC, fun n hn ↦ hb n (hn.trans h)⟩⟩

private theorem jets_zero_loss {s₀ : ℝ} {ρ : ℝ → ℝ} {N : WithTop ℕ} {f : ST → ℝ}
    (h : GraphAdjointGlobalJets s₀ ρ N f) : RescaledJets s₀ ρ N 0 f := by
  simpa only [RescaledJets, pow_zero, inv_one, one_mul] using h

private theorem jets_promote_loss {s₀ : ℝ} {ρ : ℝ → ℝ} {N : WithTop ℕ} {l k : ℕ}
    {f : ST → ℝ} (hρ : ∀ a > s₀, 1 ≤ ρ a)
    (hf : RescaledJets s₀ ρ N l f) (hl : l ≤ k) : RescaledJets s₀ ρ N k f := by
  obtain ⟨C, hC, hb⟩ := hf.bounds
  have he (a : ℝ) (ha : a > s₀) : (fun x ↦ (ρ a ^ k)⁻¹ * f (a, x)) =
      (ρ a ^ (k - l))⁻¹ • (fun x ↦ (ρ a ^ l)⁻¹ * f (a, x)) := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← mul_inv, ← pow_add,
      Nat.sub_add_cancel hl]
  refine ⟨fun a ha ↦ by rw [he a ha]; exact (hf.smooth a ha).const_smul ((ρ a ^ (k - l))⁻¹),
    ⟨C, hC, ?_⟩⟩
  intro n hn a ha x
  change ‖iteratedFDeriv ℝ n (fun x ↦ (ρ a ^ k)⁻¹ * f (a, x)) x‖ ≤ _
  rw [he a ha, iteratedFDeriv_const_smul_apply ((hf.smooth a ha).contDiffAt.of_le (by simp)), norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (zero_le_one.trans (hρ a ha)) _))]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (hρ a ha)))).trans (hb n hn a ha x)

private theorem jets_scale {s₀ c : ℝ} {ρ : ℝ → ℝ} {N : WithTop ℕ} {l : ℕ}
    {f : ST → ℝ} (hf : RescaledJets s₀ ρ N l f) :
    RescaledJets s₀ ρ N l (fun z ↦ c * f z) := by
  obtain ⟨C, hC, hb⟩ := hf.bounds
  have he (a : ℝ) : (fun x ↦ (ρ a ^ l)⁻¹ * (c * f (a, x))) =
      c • (fun x ↦ (ρ a ^ l)⁻¹ * f (a, x)) := by
    funext x
    exact mul_left_comm _ _ _
  refine ⟨fun a ha ↦ by rw [he]; exact (hf.smooth a ha).const_smul c,
    ⟨fun n ↦ ‖c‖ * C n, fun n ↦ mul_nonneg (norm_nonneg _) (hC n), ?_⟩⟩
  intro n hn a ha x
  change ‖iteratedFDeriv ℝ n (fun x ↦ (ρ a ^ l)⁻¹ * (c * f (a, x))) x‖ ≤ _
  rw [he, iteratedFDeriv_const_smul_apply ((hf.smooth a ha).contDiffAt.of_le (by simp)), norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb n hn a ha x) (norm_nonneg _)

private theorem jets_sub {s₀ : ℝ} {ρ : ℝ → ℝ} {N : WithTop ℕ} {l : ℕ}
    {f g : ST → ℝ} (hf : RescaledJets s₀ ρ N l f) (hg : RescaledJets s₀ ρ N l g) :
    RescaledJets s₀ ρ N l (fun z ↦ f z - g z) := by
  simpa only [RescaledJets, mul_sub] using level_global_jets_sub hf hg

private theorem jets_add {s₀ : ℝ} {ρ : ℝ → ℝ} {N : WithTop ℕ} {l : ℕ}
    {f g : ST → ℝ} (hf : RescaledJets s₀ ρ N l f) (hg : RescaledJets s₀ ρ N l g) :
    RescaledJets s₀ ρ N l (fun z ↦ f z + g z) := by
  simpa only [neg_one_mul, sub_neg_eq_add] using jets_sub hf (jets_scale (c := -1) hg)

private theorem jets_mul {s₀ : ℝ} {ρ : ℝ → ℝ} {N : WithTop ℕ} {l k : ℕ}
    {f g : ST → ℝ} (hf : RescaledJets s₀ ρ N l f) (hg : RescaledJets s₀ ρ N k g) :
    RescaledJets s₀ ρ N (l + k) (fun z ↦ f z * g z) := by
  have he : (fun z : ST ↦ (ρ z.1 ^ (l + k))⁻¹ * (f z * g z)) =
      fun z ↦ ((ρ z.1 ^ l)⁻¹ * f z) * ((ρ z.1 ^ k)⁻¹ * g z) := by
    funext z
    rw [pow_add, mul_inv]
    ring
  unfold RescaledJets
  rw [he]
  exact level_global_jets_mul hf hg

private theorem jets_sum {s₀ : ℝ} {ρ : ℝ → ℝ} {N : WithTop ℕ} {l : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → ST → ℝ) (hf : ∀ i ∈ s, RescaledJets s₀ ρ N l (f i)) :
    RescaledJets s₀ ρ N l (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, RescaledJets, mul_zero]
    exact ⟨fun _ _ ↦ contDiff_const, ⟨fun _ ↦ 0, fun _ ↦ le_rfl, by simp⟩⟩
  | insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact jets_add (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem jets_spatial {s₀ : ℝ} {ρ : ℝ → ℝ} {N M : WithTop ℕ} {l : ℕ}
    {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) (hj : RescaledJets s₀ ρ M l f)
    (hρ : ∀ a > s₀, 1 ≤ ρ a) (hNM : N + 1 ≤ M) (i : Fin 3) :
    RescaledJets s₀ ρ N (l + 1) (dₓ i f) := by
  obtain ⟨C, hC, hb⟩ := hj.bounds
  have hsm (a : ℝ) : ContDiff ℝ ∞ (fun x ↦ dₓ i f (a, x)) :=
    ((hf.fderiv_right (by simp)).clm_apply contDiff_const).comp
      (contDiff_const.prodMk contDiff_id)
  refine ⟨fun a _ ↦ (hsm a).const_smul ((ρ a ^ (l + 1))⁻¹), ⟨fun n ↦ ‖levelGapSpatialDirection i‖ * C (n + 1),
    fun n ↦ mul_nonneg (norm_nonneg _) (hC (n + 1)), ?_⟩⟩
  intro n hn a ha x
  let F : ST → ℝ := fun z ↦ (ρ a ^ l)⁻¹ • f z
  have hF : ContDiff ℝ ∞ F := hf.const_smul _
  have he : (fun x ↦ (ρ a ^ (l + 1))⁻¹ * dₓ i f (a, x)) =
      (ρ a)⁻¹ • (fun x ↦ dₓ i F (a, x)) := by
    funext y
    change (ρ a ^ (l + 1))⁻¹ * dₓ i f (a, y) =
      (ρ a)⁻¹ * dₓ i F (a, y)
    unfold physicalLevelSpatialDerivative F
    rw [show (fun z : ST ↦ (ρ a ^ l)⁻¹ • f z) = (ρ a ^ l)⁻¹ • f from rfl,
      fderiv_const_smul (hf.differentiable (by simp) (a, y)), pow_succ, mul_inv]
    change (ρ a ^ l)⁻¹ * (ρ a)⁻¹ * (fderiv ℝ f (a, y)) (0, levelGapSpatialDirection i) =
      (ρ a)⁻¹ * ((ρ a ^ l)⁻¹ * (fderiv ℝ f (a, y)) (0, levelGapSpatialDirection i))
    rw [mul_left_comm (ρ a)⁻¹, ← mul_assoc]
  have hFs : ContDiff ℝ ∞ (fun y ↦ dₓ i F (a, y)) :=
    ((hF.fderiv_right (by simp)).clm_apply contDiff_const).comp
      (contDiff_const.prodMk contDiff_id)
  have hle : (↑(n + 1 : ℕ) : WithTop ℕ) ≤ M := by
    simpa only [Nat.cast_add, Nat.cast_one] using (add_le_add_left hn 1).trans hNM
  change ‖iteratedFDeriv ℝ n (fun x ↦ (ρ a ^ (l + 1))⁻¹ * dₓ i f (a, x)) x‖ ≤ _
  rw [he, iteratedFDeriv_const_smul_apply (hFs.contDiffAt.of_le (by simp)), norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans (hρ a ha)))]
  calc
    _ ≤ (ρ a)⁻¹ * (‖levelGapSpatialDirection i‖ *
        ‖iteratedFDeriv ℝ (n + 1) (fun y ↦ F (a, y)) x‖) :=
      mul_le_mul_of_nonneg_left (norm_slice_spatial_deriv_le hF a i n x)
        (inv_nonneg.mpr (zero_le_one.trans (hρ a ha)))
    _ ≤ (ρ a)⁻¹ * (‖levelGapSpatialDirection i‖ * (C (n + 1) * ρ a ^ (n + 1))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hb _ hle a ha x) (norm_nonneg _))
        (inv_nonneg.mpr (zero_le_one.trans (hρ a ha)))
    _ = _ := by
      rw [pow_succ]
      have hp : (ρ a)⁻¹ * ρ a = 1 := inv_mul_cancel₀ (zero_lt_one.trans_le (hρ a ha)).ne'
      calc
        _ = ((ρ a)⁻¹ * ρ a) * (‖levelGapSpatialDirection i‖ * C (n + 1) * ρ a ^ n) := by ring
        _ = _ := by rw [hp, one_mul]

private theorem smooth_spatial {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (dₓ i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem time_deriv_commute_spatial {f : ST → ℝ} (hf : ContDiff ℝ ∞ f)
    (i : Fin 3) (z : ST) : dₜ (dₓ i f) z = dₓ i (dₜ f) z := by
  have he (v w : ST) :
      fderiv ℝ (fun q ↦ fderiv ℝ f q w) z v =
        fderiv ℝ (fderiv ℝ f) z v w := by
    rw [fderiv_clm_apply ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z)
      (differentiableAt_const (c := w))]
    simp
  change fderiv ℝ (fun q ↦ fderiv ℝ f q (0, levelGapSpatialDirection i)) z (1, 0) =
    fderiv ℝ (fun q ↦ fderiv ℝ f q (1, 0)) z (0, levelGapSpatialDirection i)
  rw [he, he]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

private abbrev correction (B : Fin 3 → ST → ℝ) : ST → ℝ :=
  physicalLevelTransportCorrection B 0

private theorem correction_eq (B : Fin 3 → ST → ℝ) (b : ℝ) (z : ST) :
    physicalLevelTransportCorrection B b z = correction B z + b := by
  simp only [physicalLevelTransportCorrection, add_zero]

private theorem time_correction_eq {B : Fin 3 → ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (b : ℝ) :
    dₜ (physicalLevelTransportCorrection B b) =
      fun z ↦ (1 / 2 : ℝ) * ∑ i, dₓ i (dₜ (B i)) z := by
  funext z
  have hs : DifferentiableAt ℝ (fun q : ST ↦ ∑ i, dₓ i (B i) q) z :=
    (ContDiff.sum (fun i _ ↦ smooth_spatial (hB i) i)).differentiable (by simp) z
  change fderiv ℝ (fun q : ST ↦ (∑ i, dₓ i (B i) q) / 2 + b) z (1, 0) = _
  simp only [div_eq_mul_inv]
  rw [fderiv_add_const, fderiv_mul_const hs,
    show (fderiv ℝ (fun q : ST ↦ ∑ i, dₓ i (B i) q) z) =
      ∑ i, fderiv ℝ (dₓ i (B i)) z from
        fderiv_fun_sum (fun i _ ↦ (smooth_spatial (hB i) i).differentiable (by simp) z)]
  have hsum : (∑ i, fderiv ℝ (dₓ i (B i)) z) (1, 0) =
      ∑ i, dₜ (dₓ i (B i)) z := by
    simp [physicalLevelTimeDerivative]
  change (2 : ℝ)⁻¹ * ((∑ i, fderiv ℝ (dₓ i (B i)) z) (1, 0)) = _
  rw [hsum, one_mul]
  simp only [time_deriv_commute_spatial (hB _)]

private theorem spatial_correction_eq {B : Fin 3 → ST → ℝ}
    (b : ℝ) (i : Fin 3) :
    dₓ i (physicalLevelTransportCorrection B b) = dₓ i (correction B) := by
  funext z
  simp only [show physicalLevelTransportCorrection B b = fun q ↦ correction B q + b
      from funext (correction_eq B b), physicalLevelSpatialDerivative, fderiv_add_const]

/-- Both lower displacement coefficients retain a uniform spatial reserve
after two derivatives are spent. In the all-order estimate, normalizing
the linear coefficient by one inverse derivative scale and the potential
by two gives the original spatial jet budget. -/
theorem level_displacement_lower_jets
    {s₀ b : ℝ} {ρ : ℝ → ℝ} {N : WithTop ℕ}
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {W : ST → ℝ}
    (hρ : ∀ a > s₀, 1 ≤ ρ a) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hBj : ∀ i, GraphAdjointGlobalJets s₀ ρ (N + 2) (B i))
    (hBt : ∀ i, GraphAdjointGlobalJets s₀ ρ (N + 2) (graphAdjointTimeJet 1 (B i)))
    (hgj : ∀ i j, GraphAdjointGlobalJets s₀ ρ (N + 2) (g i j))
    (hW : GraphAdjointGlobalJets s₀ ρ N W) :
    (∀ i, GraphAdjointGlobalJets s₀ ρ N
      (fun z ↦ (ρ z.1)⁻¹ * levelDisplacementLinear B g b i z)) ∧
    GraphAdjointGlobalJets s₀ ρ N
      (fun z ↦ (ρ z.1 ^ 2)⁻¹ * levelDisplacementPotentialRemainder B W b z) := by
  have hadd : N + 1 + 1 = N + 2 := by rw [add_assoc]; rfl
  have hle : N ≤ N + 1 := le_add_of_nonneg_right (by simp)
  have hle' : N ≤ N + 2 := le_add_of_nonneg_right (by simp)
  have hBt' (i : Fin 3) : GraphAdjointGlobalJets s₀ ρ (N + 2) (dₜ (B i)) := by
    have he : graphAdjointTimeJet 1 (B i) = dₜ (B i) := by
      funext z
      change spacetimeBasisPartial 0 (B i) z = _
      simp only [spacetimeBasisPartial, spacetimeBasisDirection_zero, physicalLevelTimeDerivative]
    exact he ▸ hBt i
  have hBs (i : Fin 3) : RescaledJets s₀ ρ N 0 (B i) :=
    jets_zero_loss (jets_lower (hBj i) hle')
  have hDx (i j : Fin 3) : RescaledJets s₀ ρ (N + 1) 1 (dₓ j (B i)) :=
    jets_spatial (hB i) (jets_zero_loss (hBj i)) hρ hadd.le j
  have hc : RescaledJets s₀ ρ (N + 1) 1 (correction B) := by
    have he : correction B = fun z ↦ (2 : ℝ)⁻¹ * ∑ i, dₓ i (B i) z := by
      funext z
      change (∑ i, dₓ i (B i) z) / 2 + 0 = _
      rw [add_zero, div_eq_inv_mul]
    rw [he]
    exact jets_scale (jets_sum Finset.univ (fun i ↦ dₓ i (B i)) (fun i _ ↦ hDx i i))
  have hc₁ : RescaledJets s₀ ρ N 1 (correction B) := jets_lower hc hle
  have hcs : ContDiff ℝ ∞ (correction B) :=
    ((ContDiff.sum fun i _ ↦ smooth_spatial (hB i) i).div_const 2).add contDiff_const
  have htransport (i : Fin 3) : RescaledJets s₀ ρ N 1
      (fun z ↦ ∑ j, B j z * dₓ j (B i) z) :=
    jets_sum Finset.univ _ fun j _ ↦ jets_mul (hBs j) (jets_lower (hDx i j) hle)
  have hdiv (i : Fin 3) : RescaledJets s₀ ρ N 1 (fun z ↦ ∑ j, dₓ j (g j i) z) :=
    jets_sum Finset.univ _ fun j _ ↦ jets_lower
      (jets_spatial (hg j i) (jets_zero_loss (hgj j i)) hρ hadd.le j) hle
  constructor
  · intro i
    have ht : RescaledJets s₀ ρ N 1 (dₜ (B i)) :=
      jets_promote_loss hρ (jets_zero_loss (jets_lower (hBt' i) hle')) (by decide)
    have hmix := jets_scale (c := 2) (jets_mul hc₁ (hBs i))
    have hb := jets_promote_loss hρ (jets_scale (c := 2 * b) (hBs i)) (show 0 ≤ 1 by decide)
    have he : levelDisplacementLinear B g b i = fun z ↦
        ((dₜ (B i) z + (∑ j, B j z * dₓ j (B i) z)) +
          (2 * (correction B z * B i z) + (2 * b) * B i z)) - ∑ j, dₓ j (g j i) z := by
      funext z
      unfold levelDisplacementLinear
      rw [correction_eq]
      ring
    have h := jets_sub (jets_add (jets_add ht (htransport i)) (jets_add hmix hb)) (hdiv i)
    rw [he]
    simpa only [RescaledJets, pow_one] using h
  · have hdt : RescaledJets s₀ ρ N 1 (dₜ (physicalLevelTransportCorrection B b)) := by
      rw [time_correction_eq hB]
      exact jets_scale (jets_sum Finset.univ _ fun i _ ↦ jets_lower
        (jets_spatial ((hB i).fderiv_right (by simp) |>.clm_apply contDiff_const)
          (jets_zero_loss (hBt' i)) hρ hadd.le i) hle)
    have hconvection : RescaledJets s₀ ρ N 2
        (fun z ↦ ∑ i, B i z * dₓ i (correction B) z) :=
      jets_sum Finset.univ _ fun i _ ↦ jets_mul (hBs i) (jets_spatial hcs hc hρ le_rfl i)
    have hsq := jets_mul hc₁ hc₁
    have hcross := jets_promote_loss hρ (jets_scale (c := 2 * b) hc₁) (show 1 ≤ 2 by decide)
    have he : levelDisplacementPotentialRemainder B W b = fun z ↦
        (dₜ (physicalLevelTransportCorrection B b) z + (∑ i, B i z * dₓ i (correction B) z)) +
        (correction B z * correction B z + (2 * b) * correction B z) + W z := by
      funext z
      unfold levelDisplacementPotentialRemainder
      simp only [spatial_correction_eq]
      rw [correction_eq]
      ring
    rw [he]
    exact jets_add
      (jets_add (jets_add (jets_promote_loss hρ hdt (by decide)) hconvection) (jets_add hsq hcross))
      (jets_promote_loss hρ (jets_zero_loss hW) (by decide))

/-- The removed exterior values leave both lower coefficients supported in
the same fixed spatial set as the variable graph coefficients. -/
theorem level_displacement_lower_eq_zero_off
    {K : Set Space} (hK : IsClosed K) {B : Fin 3 → ST → ℝ}
    {g : Fin 3 → Fin 3 → ST → ℝ} {W : ST → ℝ} (g₀ : Fin 3 → Fin 3 → ℝ)
    (hBo : ∀ a x, x ∉ K → ∀ i, B i (a, x) = 0)
    (hgo : ∀ a x, x ∉ K → ∀ i j, g i j (a, x) = g₀ i j)
    (hWo : ∀ a x, x ∉ K → W (a, x) = 0)
    (b a : ℝ) (x : Space) (hx : x ∉ K) :
    (∀ i, levelDisplacementLinear B g b i (a, x) = 0) ∧
    levelDisplacementPotentialRemainder B W b (a, x) = 0 := by
  have hD (i : Fin 3) (a : ℝ) (x : Space) (hx : x ∉ K) (v : ST) :
      fderiv ℝ (B i) (a, x) v = 0 :=
    directional_zero_off hK (fun a x hx ↦ hBo a x hx i) hx v
  have hC (a : ℝ) (x : Space) (hx : x ∉ K) : physicalLevelTransportCorrection B b (a, x) = b := by
    simp only [physicalLevelTransportCorrection, physicalLevelSpatialDerivative, hD _ _ _ hx,
      Finset.sum_const_zero, zero_div, zero_add]
  constructor
  · intro i
    have hg (j : Fin 3) : dₓ j (g j i) (a, x) = 0 :=
      directional_zero_off hK (fun a x hx ↦ hgo a x hx j i) hx _
    simp only [levelDisplacementLinear, physicalLevelTimeDerivative, hD _ _ _ hx,
      hBo _ _ hx, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, sub_zero, hg]
  · have hCₜ : dₜ (physicalLevelTransportCorrection B b) (a, x) = 0 :=
      directional_zero_off hK hC hx _
    simp only [levelDisplacementPotentialRemainder, hCₜ, hBo _ _ hx, hWo _ _ hx,
      zero_mul, Finset.sum_const_zero, zero_add, hC _ _ hx, sub_self, add_zero]

/-- Orders zero, one and two at fixed physical output, input or covector. -/
@[expose] def levelPhysicalTimeJet (j : Fin 3) (p : KS → ℝ) : KS → ℝ :=
  ![p, levelMidpointTimeDerivative p,
    levelMidpointTimeDerivative (levelMidpointTimeDerivative p)] j

/-- The cutoff kernel time jets are the kernels of the differentiated
symbols, including the second time derivative used in the displacement row. -/
theorem levelPhysicalTimeJet_midpointLowKernel {r h δ lo hi c : ℝ}
    {g : Fin 3 → Fin 3 → ST → ℝ} (hh : 0 < h)
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hc : 0 < c)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (j : Fin 3) :
    levelPhysicalTimeJet j (levelMidpointLowKernel r (sourceScheduleScale h δ) g lo hi) =
      physicalLevelWeylKernel (levelMidpointDiagonal r)
        (levelPhysicalTimeJet j (physicalLevelMetricComplement (sourceScheduleScale h δ) g lo hi)) := by
  let H := sourceScheduleScale h δ
  let p := physicalLevelMetricComplement H g lo hi
  have hH : ContDiff ℝ ∞ H := schedule_scale_smooth h δ
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have h₁ := levelMidpointTimeDerivative_levelMidpointLowKernel (r := r)
    hH hHp hg hc hell hlo hhi
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl | rfl
  · rfl
  · exact h₁
  · change levelMidpointTimeDerivative (levelMidpointTimeDerivative
        (levelMidpointLowKernel r H g lo hi)) =
      physicalLevelWeylKernel (levelMidpointDiagonal r)
        (levelMidpointTimeDerivative (levelMidpointTimeDerivative p))
    rw [h₁]
    funext q
    rcases q with ⟨⟨a, x⟩, y⟩
    exact (hasDerivAt_physicalLevelWeylKernel_time
      (contDiff_levelMidpointTimeDerivative (contDiff_physicalLevelMetricComplement hH hg lo hi))
      (by
        obtain ⟨F, hF, hFa⟩ := physicalLevelMetricComplement_local_support
          hH.continuous hHp hc hell hlo hhi a
        exact ⟨F, hF, levelMidpointTimeDerivative_local_support hFa⟩) x y).deriv

/-- The three kernel and symbol jets agree with iterated time differentiation on a fixed slice. -/
theorem levelPhysicalTimeJet_eq_iteratedDeriv (p : KS → ℝ) (j : Fin 3) (a : ℝ) (x ξ : Space) :
    levelPhysicalTimeJet j p ((a, x), ξ) =
      iteratedDeriv (j : ℕ) (fun t ↦ p ((t, x), ξ)) a := by
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl | rfl
  · rfl
  · exact (congrFun iteratedDeriv_one a).symm
  · change deriv (deriv (fun t ↦ p ((t, x), ξ))) a =
      iteratedDeriv (1 + 1) (fun t ↦ p ((t, x), ξ)) a
    rw [iteratedDeriv_succ, iteratedDeriv_one]

private theorem contDiff_levelPhysicalTimeJet {p : KS → ℝ} (hp : ContDiff ℝ ∞ p) (j : Fin 3) :
    ContDiff ℝ ∞ (levelPhysicalTimeJet j p) := by
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl | rfl
  · exact hp
  · exact contDiff_levelMidpointTimeDerivative hp
  · exact contDiff_levelMidpointTimeDerivative (contDiff_levelMidpointTimeDerivative hp)

/-- At the frozen scale, the actual multiplier jet is the smooth
effective-metric profile. The differentiation precedes scaling. -/
theorem levelPhysicalTimeJet_metricComplement_scaled
    (g : Fin 3 → Fin 3 → ST → ℝ) (lo hi h δ a : ℝ) (hh : 0 < h)
    (hB : ∀ x, ContDiff ℝ 2 (fun t ↦ levelScheduleMetric g t x))
    (j : Fin 3) (x ξ : Space) :
    levelPhysicalTimeJet j (physicalLevelMetricComplement (sourceScheduleScale h δ) g lo hi)
      ((a, x), (sourceScheduleScale h δ a)⁻¹ • ξ) =
      levelLowSymbolTimeJet (lo ^ 2) (hi ^ 2)
        (fun i ↦ levelMetricTimeJet δ (fun t ↦ levelScheduleMetric g t x) i a) j ξ := by
  rw [levelPhysicalTimeJet_eq_iteratedDeriv]
  simp_rw [physicalLevelMetricComplement_eq_levelLowPhysicalSymbol]
  rw [iteratedDeriv_levelLowPhysicalSymbol _ _ _ _ _ _ _ (hB x)]
  have hH : 0 < sourceScheduleScale h δ a := mul_pos hh (Real.exp_pos _)
  change levelLowSymbolTimeJet _ _ _ _ (sourceScheduleScale h δ a •
      ((sourceScheduleScale h δ a)⁻¹ • ξ)) = _
  rw [smul_smul, mul_inv_cancel₀ hH.ne', one_smul]

/-- The exterior symbol of every time jet is the jet formed with the
constant exterior metric. Removing it gives fixed spatial support and
the common compact support in the scaled covector. -/
theorem tsupport_levelPhysicalTimeJet_metricComplement_sub_exterior
    {K : Set Space} (hK : IsClosed K)
    {g : Fin 3 → Fin 3 → ST → ℝ} (g₀ : Fin 3 → Fin 3 → ℝ)
    (hExt : ∀ t x, x ∉ K → ∀ i j, g i j (t, x) = g₀ i j)
    {lo hi h δ a c R : ℝ} (hh : 0 < h) (hlo : 0 ≤ lo) (hhi : lo < hi)
    (hc : 0 < c) (hR : 0 ≤ R) (hrad : hi ^ 2 ≤ c * R ^ 2)
    (hB : ∀ x, ContDiff ℝ 2 (fun t ↦ levelScheduleMetric g t x))
    (hell : ∀ x ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ)
    (hell₀ : ∀ ξ, c * ‖ξ‖ ^ 2 ≤
      levelMetricSq (levelScheduleMetric (fun i j _ ↦ g₀ i j) a 0) ξ) (j : Fin 3) :
    let H := sourceScheduleScale h δ a
    let p := levelPhysicalTimeJet j
      (physicalLevelMetricComplement (sourceScheduleScale h δ) g lo hi)
    let e := levelPhysicalTimeJet j
      (physicalLevelMetricComplement (sourceScheduleScale h δ) (fun i j _ ↦ g₀ i j) lo hi)
    tsupport (fun q : Space × Space ↦ p ((a, q.1), H⁻¹ • q.2) -
      e ((a, 0), H⁻¹ • q.2)) ⊆ K ×ˢ Metric.closedBall 0 R := by
  intro H p e
  let B := fun x i ↦ levelMetricTimeJet δ (fun t ↦ levelScheduleMetric g t x) i a
  let B₀ := fun i ↦ levelMetricTimeJet δ
    (fun t ↦ levelScheduleMetric (fun i j _ ↦ g₀ i j) t 0) i a
  have hB₀ (x : Space) : ContDiff ℝ 2
      (fun t ↦ levelScheduleMetric (fun i j _ ↦ g₀ i j) t x) := contDiff_const
  have he : (fun q : Space × Space ↦ p ((a, q.1), H⁻¹ • q.2) -
      e ((a, 0), H⁻¹ • q.2)) =
      fun q ↦ levelLowSymbolTimeJet (lo ^ 2) (hi ^ 2) (B q.1) j q.2 -
        levelLowSymbolTimeJet (lo ^ 2) (hi ^ 2) B₀ j q.2 := by
    funext q
    exact congrArg₂ Sub.sub
      (levelPhysicalTimeJet_metricComplement_scaled g lo hi h δ a hh hB j q.1 q.2)
      (levelPhysicalTimeJet_metricComplement_scaled _ lo hi h δ a hh hB₀ j 0 q.2)
  have hout (x : Space) (hx : x ∉ K) : B x = B₀ := by
    have hm : (fun t ↦ levelScheduleMetric g t x) =
        fun t ↦ levelScheduleMetric (fun i j _ ↦ g₀ i j) t 0 := by
      funext t
      unfold levelScheduleMetric
      congr 1
      exact Matrix.ext (fun i j ↦ hExt t x hx i j)
    simp only [B, B₀, hm]
  rw [he]
  exact tsupport_levelLowSymbolTimeJet_sub_exterior_subset
    (pow_lt_pow_left₀ hhi hlo (by decide)) hc hR hrad B B₀
    (fun x ξ ↦ by simpa only [B, levelMetricTimeJet, ite_true] using hell x ξ)
    (fun ξ ↦ by simpa only [B₀, levelMetricTimeJet, ite_true] using hell₀ ξ) hK hout j

/-- At any fixed stage, all three actual cutoff time jets have uniformly
bounded joint derivatives when space is stretched by the metric jet scale.
Using stretch one gives the bounded low-order estimates. Using stretch
square root of the physical scale gives the all-order budgets. -/
theorem exists_levelPhysicalTimeJet_stretched_bounds
    {lo hi c R D : ℝ} (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c)
    (hR : 0 ≤ R) (hrad : hi ^ 2 ≤ c * R ^ 2) (hD : 1 ≤ D)
    (δ : ℝ) (n : ℕ) (j : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Fin 3 → Fin 3 → ST → ℝ) (h a r : ℝ), 0 < h → 0 < r →
      (∀ x, ContDiff ℝ 2 (fun t ↦ levelScheduleMetric g t x)) →
      (∀ x ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ) →
      let B := fun (x : Space) (i : Fin 3) ↦ iteratedDeriv (i : ℕ)
        (fun t ↦ levelScheduleMetric g t x) a
      ContDiff ℝ ∞ B →
      (∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i B x‖ ≤ D ^ i * D / r ^ i) →
      let p := levelPhysicalTimeJet j
        (physicalLevelMetricComplement (sourceScheduleScale h δ) g lo hi)
      let H := sourceScheduleScale h δ a
      ∀ q : Space × Space,
        ‖iteratedFDeriv ℝ n
          ((fun z ↦ p ((a, z.1), H⁻¹ • z.2)) ∘ levelJetStretch r) q‖ ≤ C := by
  let T := levelMetricTimeJetMap δ
  let E := max D (‖T‖ * D)
  have hDE : D ≤ E := le_max_left _ _
  obtain ⟨C, hC, hb⟩ := exists_norm_iteratedFDeriv_levelLowSymbolTimeJet_stretched_le
    (pow_lt_pow_left₀ hhi hlo (by decide)) hc hR hrad (hD.trans hDE) n j
  refine ⟨C, hC, ?_⟩
  intro g h a r hh hr htime hell B hB hBj p H q
  have hTb (x : Space) : T (B x) = fun i ↦ levelMetricTimeJet δ
      (fun t ↦ levelScheduleMetric g t x) i a :=
    levelMetricTimeJetMap_apply δ (fun t ↦ levelScheduleMetric g t x) a
  have he : (fun z : Space × Space ↦ p ((a, z.1), H⁻¹ • z.2)) =
      fun z ↦ levelLowSymbolTimeJet (lo ^ 2) (hi ^ 2) ((T ∘ B) z.1) j z.2 := by
    funext z
    rw [Function.comp_apply, hTb]
    exact levelPhysicalTimeJet_metricComplement_scaled g lo hi h δ a hh htime j z.1 z.2
  rw [he]
  refine hb (T ∘ B) r hr (T.contDiff.comp hB) (fun x ξ ↦ ?_) (fun i hi x ↦ ?_) q
  · simpa only [Function.comp_apply, hTb, levelMetricTimeJet, ite_true] using hell x ξ
  · calc
      _ ≤ ‖T‖ * ‖iteratedFDeriv ℝ i B x‖ :=
        T.norm_iteratedFDeriv_comp_left hB.contDiffAt (by simp)
      _ ≤ ‖T‖ * (D ^ i * D / r ^ i) :=
        mul_le_mul_of_nonneg_left (hBj i hi x) T.opNorm_nonneg
      _ = D ^ i * (‖T‖ * D) / r ^ i := by ring
      _ ≤ E ^ i * E / r ^ i := div_le_div_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans hD) hDE i)
          (le_max_right _ _) (mul_nonneg T.opNorm_nonneg (zero_le_one.trans hD))
          (by positivity)) (pow_nonneg hr.le i)

private theorem norm_cutoff_slice_from_stretch {f : Space × Space → ℝ} {r C : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C) (hf : ContDiff ℝ ∞ f) (n : ℕ)
    (hb : ∀ q, ‖iteratedFDeriv ℝ n (f ∘ levelJetStretch r) q‖ ≤ C) (x ξ : Space) :
    ‖iteratedFDeriv ℝ n (fun y ↦ (f (y, ξ) : ℂ)) x‖ ≤ C / r ^ n := by
  let L : Space →L[ℝ] Space × Space := (r⁻¹ • ContinuousLinearMap.id ℝ Space).prod 0
  let F := fun q : Space × Space ↦ (f ∘ levelJetStretch r) ((0, ξ) + q)
  have hF : ContDiff ℝ ∞ F :=
    (hf.comp (levelJetStretch r).contDiff).comp (contDiff_const.add contDiff_id)
  have he : (fun y ↦ f (y, ξ)) = F ∘ L := by
    funext y
    simp [F, L, levelJetStretch, smul_smul, mul_inv_cancel₀ hr.ne']
  have hL : ‖L‖ ≤ r⁻¹ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hr.le)
    intro y
    simp [L, Prod.norm_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      mul_nonneg (inv_nonneg.mpr hr.le) (norm_nonneg y)]
  have hs : ContDiff ℝ ∞ (fun y ↦ f (y, ξ)) := hf.comp (contDiff_id.prodMk contDiff_const)
  change ‖iteratedFDeriv ℝ n (Complex.ofRealLI ∘ fun y ↦ f (y, ξ)) x‖ ≤ _
  rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left hs.contDiffAt (by simp), he,
    L.iteratedFDeriv_comp_right hF x (by simp)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ n F (L x)‖ * ‖L‖ ^ n := by
      simpa using ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (iteratedFDeriv ℝ n F (L x)) (fun _ ↦ L)
    _ ≤ C * (r⁻¹) ^ n := by
      apply mul_le_mul _ (pow_le_pow_left₀ (norm_nonneg _) hL _) (by positivity) hC
      dsimp only [F]
      rw [iteratedFDeriv_comp_add_left]
      exact hb _
    _ = _ := by rw [inv_pow, div_eq_mul_inv]

/-- Low and high estimates for the non-atomic part of the actual cutoff.
The stage constant depends on the finite spatial jet budgets and the
fixed frequency band. It is chosen before the physical time and scale. -/
theorem exists_levelPhysicalTimeJet_spatial_bounds
    {lo hi c R D : ℝ} (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c)
    (hR : 0 ≤ R) (hrad : hi ^ 2 ≤ c * R ^ 2) (hD : 1 ≤ D)
    (δ : ℝ) (n : ℕ) (j : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Fin 3 → Fin 3 → ST → ℝ) (h a r : ℝ), 0 < h → 0 < r →
      (∀ i k, ContDiff ℝ ∞ (g i k)) →
      (∀ x, ContDiff ℝ 2 (fun t ↦ levelScheduleMetric g t x)) →
      (∀ x ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ) →
      let B := fun (x : Space) (i : Fin 3) ↦ iteratedDeriv (i : ℕ)
        (fun t ↦ levelScheduleMetric g t x) a
      ContDiff ℝ ∞ B →
      (∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i B x‖ ≤ D ^ i * D / r ^ i) →
      let p := levelPhysicalTimeJet j
        (physicalLevelMetricComplement (sourceScheduleScale h δ) g lo hi)
      let H := sourceScheduleScale h δ a
      ∀ x ξ, ‖iteratedFDeriv ℝ n (fun y ↦ (p ((a, y), H⁻¹ • ξ) : ℂ)) x‖ ≤ C / r ^ n := by
  obtain ⟨C, hC, hbound⟩ := exists_levelPhysicalTimeJet_stretched_bounds
    hlo hhi hc hR hrad hD δ n j
  refine ⟨C, hC, ?_⟩
  intro g h a r hh hr hg htime hell B hB hb p H x ξ
  have hp : ContDiff ℝ ∞ p := contDiff_levelPhysicalTimeJet
    (contDiff_physicalLevelMetricComplement (schedule_scale_smooth h δ) hg lo hi) j
  have hf : ContDiff ℝ ∞ (fun z : Space × Space ↦ p ((a, z.1), H⁻¹ • z.2)) :=
    hp.comp ((contDiff_const.prodMk contDiff_fst).prodMk (contDiff_snd.const_smul _))
  exact norm_cutoff_slice_from_stretch hr hC hf n (hbound g h a r hh hr htime hell hB hb) x ξ

/-- Uniform low moments for the actual lower coefficients and every
prescribed separated power for their rescaled shift densities. The linear
coefficient is rescaled by one inverse spatial derivative cost, and the
potential remainder by two. Their spatial support is the original fixed
extension set. -/
theorem exists_level_displacement_lower_shift_moments
    {s₀ b : ℝ} {H : ℝ → ℝ} {N : WithTop ℕ} {K : Set Space}
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {W : ST → ℝ}
    (hK : IsCompact K) (g₀ : Fin 3 → Fin 3 → ℝ)
    (hBo : ∀ a x, x ∉ K → ∀ i, B i (a, x) = 0)
    (hgo : ∀ a x, x ∉ K → ∀ i j, g i j (a, x) = g₀ i j)
    (hWo : ∀ a x, x ∉ K → W (a, x) = 0)
    (hH : ∀ a > s₀, H a ∈ Ioc (0 : ℝ) 1)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hB₀ : ∀ i, GraphAdjointGlobalJets s₀ (fun _ ↦ 1) (N + 2) (B i))
    (hBt₀ : ∀ i, GraphAdjointGlobalJets s₀ (fun _ ↦ 1) (N + 2) (graphAdjointTimeJet 1 (B i)))
    (hg₀ : ∀ i j, GraphAdjointGlobalJets s₀ (fun _ ↦ 1) (N + 2) (g i j))
    (hW₀ : GraphAdjointGlobalJets s₀ (fun _ ↦ 1) N W)
    (hBj : ∀ i, GraphAdjointGlobalJets s₀ (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤ (B i))
    (hBt : ∀ i, GraphAdjointGlobalJets s₀ (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤
      (graphAdjointTimeJet 1 (B i)))
    (hgj : ∀ i j, GraphAdjointGlobalJets s₀ (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤ (g i j))
    (hW : GraphAdjointGlobalJets s₀ (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤ W)
    (i : Fin 3 ⊕ Unit) :
    let f := i.elim (levelDisplacementLinear B g b) (fun _ ↦ levelDisplacementPotentialRemainder B W b)
    let l := i.elim (fun _ ↦ 1 : Fin 3 → ℕ) (fun _ ↦ 2)
    let v := fun a q ↦ 𝓕 (fun x : Space ↦ (f (a, x) : ℂ)) q
    let v' := fun a q ↦ 𝓕 (fun x : Space ↦ ((((H a ^ (-(1 / 2) : ℝ)) ^ l)⁻¹ * f (a, x) : ℝ) : ℂ)) q
    (∀ a, tsupport (fun x ↦ f (a, x)) ⊆ K) ∧
    (∃ C₀ : ℕ → ℝ, (∀ n, 0 ≤ C₀ n) ∧ ∀ n : ℕ, (↑(n + 2 : ℕ) : WithTop ℕ) ≤ N →
      ∀ a > s₀, Integrable (fun q ↦ japaneseBracket q ^ n * ‖v a q‖) ∧
        (∫ q, japaneseBracket q ^ n * ‖v a q‖) ≤ C₀ n) ∧
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      (∀ a > s₀, ∀ n : ℕ, Integrable (fun q ↦ japaneseBracket q ^ n * ‖v' a q‖) ∧
        (∫ q, japaneseBracket q ^ n * ‖v' a q‖) ≤
          C n * H a ^ (-(((n + 2 : ℕ) : ℝ) / 2))) ∧
      (∀ a > s₀, ∀ k m : ℕ, ∀ r > 0,
        (∫ q in {q : Space | r / H a ≤ ‖q‖}, japaneseBracket q ^ k * ‖v' a q‖) ≤
          C (k + (2 * m + k + 2)) / r ^ (2 * m + k + 2) * H a ^ m) := by
  intro f l v v'
  have hρ (a : ℝ) (ha : a > s₀) : 1 ≤ H a ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_zero (H a)]
    exact Real.rpow_le_rpow_of_exponent_ge (hH a ha).1 (hH a ha).2 (by norm_num)
  have hlo := level_displacement_lower_jets (b := b) (fun _ _ ↦ le_rfl) hB hg hB₀ hBt₀ hg₀ hW₀
  have hhi := level_displacement_lower_jets (b := b) (N := ⊤) hρ hB hg
    (by simpa using hBj) (by simpa using hBt) (by simpa using hgj) hW
  have ho (a : ℝ) (x : Space) (hx : x ∉ K) : f (a, x) = 0 := by
    obtain ⟨hl, hp⟩ := level_displacement_lower_eq_zero_off hK.isClosed g₀ hBo hgo hWo b a x hx
    cases i with
    | inl i => exact hl i
    | inr _ => exact hp
  have hj₀ : GraphAdjointGlobalJets s₀ (fun _ ↦ 1) N f := by
    cases i with
    | inl i => simpa only [f, Sum.elim_inl, inv_one, one_mul] using hlo.1 i
    | inr _ => simpa only [f, Sum.elim_inr, one_pow, inv_one, one_mul] using hlo.2
  have hj : GraphAdjointGlobalJets s₀ (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤
      (fun z ↦ ((H z.1 ^ (-(1 / 2) : ℝ)) ^ l)⁻¹ * f z) := by
    cases i with
    | inl i => simpa only [f, l, Sum.elim_inl, pow_one] using hhi.1 i
    | inr _ => exact hhi.2
  have hvo (a : ℝ) (x : Space) (hx : x ∉ K) :
      ((H a ^ (-(1 / 2) : ℝ)) ^ l)⁻¹ * f (a, x) = 0 := by rw [ho a x hx, mul_zero]
  obtain ⟨_, C, _, hC, hb⟩ := hj.exists_fourier_shift_bounds hK hvo hH
  refine ⟨fun a ↦ closure_minimal (fun x hx ↦ by
    by_contra h; exact hx (ho a x h)) hK.isClosed,
    hj₀.exists_uniform_fourier_shift_moments hK ho, C, hC, fun a ha n ↦ (hb a ha n).2, ?_⟩
  intro a ha k m r hr
  exact graph_level_fourier_tail_le_power (hH a ha).1 hr k m (hb a ha k).2.1
    (hb a ha _).2.1 (hb a ha _).2.2

/-- Directional derivatives in the scaled covector of a cutoff slice. -/
@[expose] def levelCutoffCovectorJet : List Space → (Space × Space → ℝ) → Space × Space → ℝ
  | [], f => f
  | v :: vs, f => fun q ↦ fderiv ℝ (levelCutoffCovectorJet vs f) q (0, v)

private theorem smooth_levelCutoffCovectorJet {f : Space × Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (vs : List Space) : ContDiff ℝ ∞ (levelCutoffCovectorJet vs f) := by
  induction vs with
  | nil => exact hf
  | cons v vs ih => exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

private theorem levelCutoffCovectorJet_comp_stretch {f : Space × Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (r : ℝ) (vs : List Space) :
    levelCutoffCovectorJet vs (f ∘ levelJetStretch r) =
      levelCutoffCovectorJet vs f ∘ levelJetStretch r := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    funext q
    change fderiv ℝ (levelCutoffCovectorJet vs (f ∘ levelJetStretch r)) q (0, v) =
      fderiv ℝ (levelCutoffCovectorJet vs f) (levelJetStretch r q) (0, v)
    rw [ih]
    have hd := ((smooth_levelCutoffCovectorJet hf vs).differentiable (by simp)
      (levelJetStretch r q)).hasFDerivAt.comp q (levelJetStretch r).hasFDerivAt
    rw [hd.fderiv]
    change fderiv ℝ (levelCutoffCovectorJet vs f) (levelJetStretch r q)
      (levelJetStretch r (0, v)) = _
    rw [show levelJetStretch r (0, v) = (0, v) by simp [levelJetStretch]]

private theorem norm_iteratedFDeriv_levelCutoffCovectorJet_le {f : Space × Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (vs : List Space) (hv : ∀ v ∈ vs, ‖v‖ ≤ 1)
    (n : ℕ) (q : Space × Space) :
    ‖iteratedFDeriv ℝ n (levelCutoffCovectorJet vs f) q‖ ≤
      ‖iteratedFDeriv ℝ (n + vs.length) f q‖ := by
  induction vs generalizing n with
  | nil => exact le_rfl
  | cons v vs ih =>
    let F := fderiv ℝ (levelCutoffCovectorJet vs f)
    let L : ((Space × Space) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (0, v)
    have hF : ContDiff ℝ ∞ F :=
      (smooth_levelCutoffCovectorJet hf vs).fderiv_right (by simp)
    have hL : ‖L‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro M
      change ‖M (0, v)‖ ≤ _
      exact (M.le_opNorm _).trans (by
        rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), one_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hv v List.mem_cons_self))
    change ‖iteratedFDeriv ℝ n (L ∘ F) q‖ ≤ _
    refine (L.norm_iteratedFDeriv_comp_left hF.contDiffAt (by simp)).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) hL).trans ?_
    rw [show F = fderiv ℝ (levelCutoffCovectorJet vs f) from rfl, norm_iteratedFDeriv_fderiv]
    rw [show n + (v :: vs).length = (n + 1) + vs.length by
      simp only [List.length_cons]
      omega]
    exact ih (fun w hw ↦ hv w (List.mem_cons_of_mem _ hw)) (n + 1)

/-- The cutoff time jets retain the same spatial loss after any fixed
number of unit scaled-covector derivatives. The covector derivatives only
increase the finite metric jet order used to choose the stage constant. -/
theorem exists_levelPhysicalTimeJet_covector_spatial_bounds
    {lo hi c R D : ℝ} (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c)
    (hR : 0 ≤ R) (hrad : hi ^ 2 ≤ c * R ^ 2) (hD : 1 ≤ D)
    (δ : ℝ) (n k : ℕ) (j : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Fin 3 → Fin 3 → ST → ℝ) (h a r : ℝ), 0 < h → 0 < r →
      (∀ i l, ContDiff ℝ ∞ (g i l)) →
      (∀ x, ContDiff ℝ 2 (fun t ↦ levelScheduleMetric g t x)) →
      (∀ x ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ) →
      let B := fun (x : Space) (i : Fin 3) ↦ iteratedDeriv (i : ℕ)
        (fun t ↦ levelScheduleMetric g t x) a
      ContDiff ℝ ∞ B →
      (∀ i ≤ n + k, ∀ x, ‖iteratedFDeriv ℝ i B x‖ ≤ D ^ i * D / r ^ i) →
      let p := levelPhysicalTimeJet j
        (physicalLevelMetricComplement (sourceScheduleScale h δ) g lo hi)
      let H := sourceScheduleScale h δ a
      ∀ (vs : List Space), vs.length = k → (∀ v ∈ vs, ‖v‖ ≤ 1) →
      ∀ x ξ, ‖iteratedFDeriv ℝ n (fun y ↦ (levelCutoffCovectorJet vs
        (fun z ↦ p ((a, z.1), H⁻¹ • z.2)) (y, ξ) : ℂ)) x‖ ≤ C / r ^ n := by
  obtain ⟨C, hC, hbound⟩ := exists_levelPhysicalTimeJet_stretched_bounds
    hlo hhi hc hR hrad hD δ (n + k) j
  refine ⟨C, hC, ?_⟩
  intro g h a r hh hr hg htime hell B hB hb p H vs hvs hv x ξ
  let f := fun z : Space × Space ↦ p ((a, z.1), H⁻¹ • z.2)
  have hp : ContDiff ℝ ∞ p := contDiff_levelPhysicalTimeJet
    (contDiff_physicalLevelMetricComplement (schedule_scale_smooth h δ) hg lo hi) j
  have hf : ContDiff ℝ ∞ f :=
    hp.comp ((contDiff_const.prodMk contDiff_fst).prodMk (contDiff_snd.const_smul _))
  refine norm_cutoff_slice_from_stretch hr hC (smooth_levelCutoffCovectorJet hf vs) n
    (fun q ↦ ?_) x ξ
  rw [← levelCutoffCovectorJet_comp_stretch hf r vs]
  exact (norm_iteratedFDeriv_levelCutoffCovectorJet_le
    (hf.comp (levelJetStretch r).contDiff) vs hv n q).trans
    (by rw [hvs]; exact hbound g h a r hh hr htime hell hB hb q)

/-- Fixed spatial support persists under all directional derivatives in the
scaled covector. This also identifies the exterior derivative at the atom. -/
theorem levelCutoffCovectorJet_eq_off {K : Set Space} (hK : IsClosed K)
    {f e : Space × Space → ℝ} (he : ∀ q, q.1 ∉ K → f q = e q)
    (vs : List Space) (q : Space × Space) (hq : q.1 ∉ K) :
    levelCutoffCovectorJet vs f q = levelCutoffCovectorJet vs e q := by
  induction vs generalizing q with
  | nil => exact he q hq
  | cons v vs ih =>
    have h : levelCutoffCovectorJet vs f =ᶠ[𝓝 q] levelCutoffCovectorJet vs e := by
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hq)]
        with u hu
      exact ih u hu
    change fderiv ℝ (levelCutoffCovectorJet vs f) q (0, v) =
      fderiv ℝ (levelCutoffCovectorJet vs e) q (0, v)
    rw [h.fderiv_eq]


/-- One envelope controls the shift density and the exterior atom of an
actual cutoff time jet. It has a uniform fifth moment and any prescribed
inverse-scale tail power. The estimates also apply after a list of unit scaled-covector derivatives.
The higher jet reserve is finite for each
prescribed power and depends on the cutoff stage. -/
theorem exists_levelPhysicalTimeJet_covector_shift_envelope
    {K : Set Space} (hK : IsCompact K) {x₀ : Space} (hx₀ : x₀ ∉ K)
    {lo hi c R D₀ D ρ : ℝ} (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c)
    (hR : 0 ≤ R) (hrad : hi ^ 2 ≤ c * R ^ 2) (hD₀ : 1 ≤ D₀) (hD : 1 ≤ D)
    (hρ : 0 < ρ) (δ : ℝ) (m k : ℕ) (j : Fin 3) :
    ∃ C₀ C : ℝ, ∀ (g : Fin 3 → Fin 3 → ST → ℝ) (g₀ : Fin 3 → Fin 3 → ℝ) (h a : ℝ),
      0 < h → sourceScheduleScale h δ a ≤ 1 →
      (∀ i k, ContDiff ℝ ∞ (g i k)) →
      (∀ t x, x ∉ K → ∀ i k, g i k (t, x) = g₀ i k) →
      (∀ x, ContDiff ℝ 2 (fun t ↦ levelScheduleMetric g t x)) →
      (∀ x ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ) →
      let H := sourceScheduleScale h δ a
      let B := fun (x : Space) (i : Fin 3) ↦ iteratedDeriv (i : ℕ)
        (fun t ↦ levelScheduleMetric g t x) a
      ContDiff ℝ ∞ B →
      (∀ i ≤ 10 + k, ∀ x, ‖iteratedFDeriv ℝ i B x‖ ≤ D₀ ^ i * D₀) →
      (∀ i ≤ 2 * (m + 9) + k, ∀ x,
        ‖iteratedFDeriv ℝ i B x‖ ≤ D ^ i * D / Real.sqrt H ^ i) →
      ∀ (vs : List Space), vs.length = k → (∀ v ∈ vs, ‖v‖ ≤ 1) →
      let p := levelPhysicalTimeJet j (physicalLevelMetricComplement (sourceScheduleScale h δ) g lo hi)
      let p₀ := levelPhysicalTimeJet j (physicalLevelMetricComplement
        (sourceScheduleScale h δ) (fun i l _ ↦ g₀ i l) lo hi)
      let f := fun x ξ ↦ (levelCutoffCovectorJet vs
        (fun q ↦ p ((a, q.1), H⁻¹ • q.2)) (x, ξ) : ℂ)
      let e := fun ξ ↦ (levelCutoffCovectorJet vs
        (fun q ↦ p₀ ((a, 0), H⁻¹ • q.2)) (0, ξ) : ℂ)
      ∃ A : Space → ℝ, Measurable A ∧ (∀ q, 0 ≤ A q) ∧
        (∀ q ξ, ‖levelGapShiftAmplitude f e q ξ‖ ≤ A q) ∧
        Integrable (fun q ↦ A q * (1 + ‖q‖) ^ 5) (volume + Measure.dirac 0) ∧
        (∫ q, A q * (1 + ‖q‖) ^ 5 ∂(volume + Measure.dirac 0)) ≤ C₀ ∧
        (∫ q in {q : Space | ρ / H ≤ ‖q‖}, A q * (1 + ‖q‖) ^ 5
          ∂(volume + Measure.dirac 0)) ≤ C * H ^ m := by
  choose L₀ hL₀ hl using fun n ↦ exists_levelPhysicalTimeJet_covector_spatial_bounds
    hlo hhi hc hR hrad hD₀ δ n k j
  choose L₁ hL₁ hh' using fun n ↦ exists_levelPhysicalTimeJet_covector_spatial_bounds
    hlo hhi hc hR hrad hD δ n k j
  let L : ℕ → (ℕ → ℝ) → ℝ := fun k f ↦ 2 * ∑ n ∈ Finset.range (k + 1), f n
  have hL (k : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) : 0 ≤ L k f :=
    mul_nonneg two_pos.le (Finset.sum_nonneg fun n _ ↦ hf n)
  have hle (k : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) {n : ℕ} (hn : n ≤ k) :
      f n + f 0 ≤ L k f := by
    have hterm (i : ℕ) (hi : i ≤ k) : f i ≤ ∑ q ∈ Finset.range (k + 1), f q :=
      Finset.single_le_sum (fun q _ ↦ hf q) (Finset.mem_range.mpr (by omega))
    dsimp only [L]
    rw [two_mul]
    exact add_le_add (hterm n hn) (hterm 0 (Nat.zero_le _))
  let N := 2 * (m + 9)
  let B₀ := L 10 L₀
  let B₁ := L N L₁
  refine ⟨(2 ^ 5 * compactFourierDecayConstant 5 K * B₀) *
      (∫ q : Space, japaneseBracket q ^ (-4 : ℤ)) + B₀,
    ((2 : ℝ) ^ (m + (m + 9) + 5) * compactFourierDecayConstant (m + 9) K *
      (∫ q : Space, japaneseBracket q ^ (-4 : ℤ)) + 1) * B₁ * ρ⁻¹ ^ (m + (m + 9)),
    ?_⟩
  intro g g₀ h a hh hsmall hg hout htime hell H B hB hlow hhigh vs hvs hv p p₀ f e
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  let f₀ := fun q : Space × Space ↦ p ((a, q.1), H⁻¹ • q.2)
  let e₀ := fun q : Space × Space ↦ p₀ ((a, 0), H⁻¹ • q.2)
  have hext : ∀ ξ, c * ‖ξ‖ ^ 2 ≤
      levelMetricSq (levelScheduleMetric (fun i k _ ↦ g₀ i k) a 0) ξ := by
    intro ξ
    simpa only [levelScheduleMetric_sq, hout a x₀ hx₀] using hell x₀ ξ
  have hsup := tsupport_levelPhysicalTimeJet_metricComplement_sub_exterior (δ := δ) hK.isClosed
    g₀ hout hh hlo hhi hc hR hrad htime hell hext j
  have h₀ (q : Space × Space) (hq : q.1 ∉ K) : f₀ q = e₀ q := by
    apply sub_eq_zero.mp
    exact image_eq_zero_of_notMem_tsupport (f := fun q ↦ f₀ q - e₀ q)
      (fun hmem ↦ hq (hsup hmem).1)
  have hextJet (ξ : Space) (x x' : Space) :
      levelCutoffCovectorJet vs e₀ (x, ξ) = levelCutoffCovectorJet vs e₀ (x', ξ) := by
    let G := fun q : Space × Space ↦ q + ((x' - x), 0)
    have hG (q : Space × Space) : HasFDerivAt G (ContinuousLinearMap.id ℝ _) q :=
      (hasFDerivAt_id q).add_const _
    have he₀ : ContDiff ℝ ∞ e₀ := (contDiff_levelPhysicalTimeJet
      (contDiff_physicalLevelMetricComplement (schedule_scale_smooth h δ)
        (fun _ _ ↦ contDiff_const) lo hi) j).comp
          (contDiff_const.prodMk (contDiff_snd.const_smul H⁻¹))
    have hshift (us : List Space) : levelCutoffCovectorJet us e₀ ∘ G =
        levelCutoffCovectorJet us e₀ := by
      induction us with
      | nil =>
        funext q
        simp [G, e₀, levelCutoffCovectorJet]
      | cons v us ih =>
        funext q
        have hD := (smooth_levelCutoffCovectorJet he₀ us).differentiable (by simp) (G q)
        have hd := (hD.hasFDerivAt.comp q (hG q)).fderiv
        rw [ih] at hd
        exact congrArg (fun D : (Space × Space) →L[ℝ] ℝ ↦ D (0, v)) hd.symm
    have hq := congrFun (hshift vs) (x, ξ)
    have heq : G (x, ξ) = (x', ξ) := by simp [G]
    have hq' : levelCutoffCovectorJet vs e₀ (x', ξ) =
        levelCutoffCovectorJet vs e₀ (x, ξ) := by
      simpa only [Function.comp_apply, heq] using hq
    exact hq'.symm
  have heq (x : Space) (hx : x ∉ K) (ξ : Space) : f x ξ = e ξ := by
    exact congrArg Complex.ofReal
      ((levelCutoffCovectorJet_eq_off hK.isClosed h₀ vs (x, ξ) hx).trans (hextJet ξ x 0))
  have hs (ξ : Space) : tsupport (fun y ↦ f y ξ - e ξ) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hx'
    exact hx (sub_eq_zero.mpr (heq x hx' ξ))
  have hp := contDiff_levelPhysicalTimeJet
    (contDiff_physicalLevelMetricComplement (schedule_scale_smooth h δ) hg lo hi) j
  have hf₀ : ContDiff ℝ ∞ f₀ :=
    hp.comp ((contDiff_const.prodMk contDiff_fst).prodMk (contDiff_snd.const_smul _))
  have hfs (ξ : Space) : ContDiff ℝ ∞ (fun x ↦ f x ξ) :=
    Complex.ofRealCLM.contDiff.comp ((smooth_levelCutoffCovectorJet hf₀ vs).comp
      (contDiff_id.prodMk contDiff_const))
  have hLlow (n : ℕ) (hn : n ≤ 10) (x ξ : Space) :
      ‖iteratedFDeriv ℝ n (fun y ↦ f y ξ) x‖ ≤ L₀ n := by
    simpa only [one_pow, div_one] using hl n g h a 1 hh one_pos hg htime hell hB
      (fun i hi y ↦ by simpa only [one_pow, div_one] using hlow i (hi.trans (Nat.add_le_add_right hn k)) y) vs hvs hv x ξ
  have hLhi (n : ℕ) (hn : n ≤ N) (x ξ : Space) :
      ‖iteratedFDeriv ℝ n (fun y ↦ f y ξ) x‖ ≤ L₁ n / Real.sqrt H ^ n :=
    hh' n g h a _ hh (Real.sqrt_pos.mpr hH) hg htime hell hB
      (fun i hi ↦ hhigh i (hi.trans (Nat.add_le_add_right hn k))) vs hvs hv x ξ
  have he₀ (ξ : Space) : ‖e ξ‖ ≤ L₀ 0 := by
    rw [← heq x₀ hx₀]
    simpa only [norm_iteratedFDeriv_zero] using hLlow 0 (by decide) x₀ ξ
  have he₁ (ξ : Space) : ‖e ξ‖ ≤ L₁ 0 := by
    rw [← heq x₀ hx₀]
    simpa only [norm_iteratedFDeriv_zero, pow_zero, div_one] using hLhi 0 (Nat.zero_le _) x₀ ξ
  have hsqrt (n : ℕ) (hn : n ≤ N) : 1 / Real.sqrt H ^ n ≤ H⁻¹ ^ (m + 9) := by
    simpa only [zpow_neg, zpow_natCast, inv_pow] using sqrt_pow_le_inv_zpow hH hsmall hn
  have hInv : 1 ≤ H⁻¹ ^ (m + 9) := by
    simpa only [pow_zero, div_one] using hsqrt 0 (Nat.zero_le _)
  have hdiff (ξ : Space) (n : ℕ) (x : Space) :
      ‖iteratedFDeriv ℝ n (fun y ↦ f y ξ - e ξ) x‖ ≤
        ‖iteratedFDeriv ℝ n (fun y ↦ f y ξ) x‖ + ‖e ξ‖ := by
    cases n with
    | zero => simpa only [norm_iteratedFDeriv_zero] using norm_sub_le (f x ξ) (e ξ)
    | succ n =>
      rw [iteratedFDeriv_sub_const_apply (Nat.succ_le_succ (Nat.zero_le n))]
      exact le_add_of_nonneg_right (norm_nonneg _)
  obtain ⟨A, hA, hAn, hAf, hAi, hAm, hAt⟩ :=
    exists_levelGapShiftEnvelope_moment_tail (ι := Unit) hK hH hρ
      (hL 10 L₀ hL₀) (hL N L₁ hL₁) m
      (f := fun _ ↦ f) (e := fun _ ↦ e) (fun _ ξ ↦ (hfs ξ).sub contDiff_const)
      (fun _ ↦ hs)
      (fun _ n hn x ξ ↦ (hdiff ξ n x).trans
        ((add_le_add (hLlow n hn x ξ) (he₀ ξ)).trans (hle 10 L₀ hL₀ hn)))
      (fun _ n hn x ξ ↦ (hdiff ξ n x).trans (by
        calc
          _ ≤ L₁ n * H⁻¹ ^ (m + 9) + L₁ 0 * H⁻¹ ^ (m + 9) := by
            apply add_le_add ((hLhi n hn x ξ).trans ?_)
              ((he₁ ξ).trans (le_mul_of_one_le_right (hL₁ 0) hInv))
            rw [div_eq_mul_one_div]
            exact mul_le_mul_of_nonneg_left (hsqrt n hn) (hL₁ n)
          _ ≤ B₁ * H⁻¹ ^ (m + 9) := by
            rw [← add_mul]
            exact mul_le_mul_of_nonneg_right (hle N L₁ hL₁ hn) (by positivity)))
      (fun _ ξ ↦ (he₀ ξ).trans ((le_add_of_nonneg_right (hL₀ 0)).trans (hle 10 L₀ hL₀ (by decide))))
      (fun _ ξ ↦ (he₁ ξ).trans
        ((le_mul_of_one_le_right (hL₁ 0) hInv).trans
          (mul_le_mul_of_nonneg_right
            ((le_add_of_nonneg_right (hL₁ 0)).trans (hle N L₁ hL₁ (Nat.zero_le _))) (by positivity))))
  exact ⟨A, hA, hAn, hAf (), hAi, hAm, hAt⟩

/-- One envelope controls the shift density and the exterior atom of an
actual cutoff time jet. It has a uniform fifth moment and any prescribed
inverse-scale tail power. The higher jet reserve is finite for each
prescribed power and depends on the cutoff stage. -/
theorem exists_levelPhysicalTimeJet_shift_envelope
    {K : Set Space} (hK : IsCompact K) {x₀ : Space} (hx₀ : x₀ ∉ K)
    {lo hi c R D₀ D ρ : ℝ} (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c)
    (hR : 0 ≤ R) (hrad : hi ^ 2 ≤ c * R ^ 2) (hD₀ : 1 ≤ D₀) (hD : 1 ≤ D)
    (hρ : 0 < ρ) (δ : ℝ) (m : ℕ) (j : Fin 3) :
    ∃ C₀ C : ℝ, ∀ (g : Fin 3 → Fin 3 → ST → ℝ) (g₀ : Fin 3 → Fin 3 → ℝ) (h a : ℝ),
      0 < h → sourceScheduleScale h δ a ≤ 1 →
      (∀ i k, ContDiff ℝ ∞ (g i k)) →
      (∀ t x, x ∉ K → ∀ i k, g i k (t, x) = g₀ i k) →
      (∀ x, ContDiff ℝ 2 (fun t ↦ levelScheduleMetric g t x)) →
      (∀ x ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ) →
      let H := sourceScheduleScale h δ a
      let B := fun (x : Space) (i : Fin 3) ↦ iteratedDeriv (i : ℕ)
        (fun t ↦ levelScheduleMetric g t x) a
      ContDiff ℝ ∞ B →
      (∀ i ≤ 10, ∀ x, ‖iteratedFDeriv ℝ i B x‖ ≤ D₀ ^ i * D₀) →
      (∀ i ≤ 2 * (m + 9), ∀ x,
        ‖iteratedFDeriv ℝ i B x‖ ≤ D ^ i * D / Real.sqrt H ^ i) →
      let f := fun x ξ ↦ (levelPhysicalTimeJet j
        (physicalLevelMetricComplement (sourceScheduleScale h δ) g lo hi) ((a, x), H⁻¹ • ξ) : ℂ)
      let e := fun ξ ↦ (levelPhysicalTimeJet j (physicalLevelMetricComplement
        (sourceScheduleScale h δ) (fun i k _ ↦ g₀ i k) lo hi) ((a, 0), H⁻¹ • ξ) : ℂ)
      ∃ A : Space → ℝ, Measurable A ∧ (∀ q, 0 ≤ A q) ∧
        (∀ q ξ, ‖levelGapShiftAmplitude f e q ξ‖ ≤ A q) ∧
        Integrable (fun q ↦ A q * (1 + ‖q‖) ^ 5) (volume + Measure.dirac 0) ∧
        (∫ q, A q * (1 + ‖q‖) ^ 5 ∂(volume + Measure.dirac 0)) ≤ C₀ ∧
        (∫ q in {q : Space | ρ / H ≤ ‖q‖}, A q * (1 + ‖q‖) ^ 5
          ∂(volume + Measure.dirac 0)) ≤ C * H ^ m := by
  obtain ⟨C₀, C, hC⟩ := exists_levelPhysicalTimeJet_covector_shift_envelope
    hK hx₀ hlo hhi hc hR hrad hD₀ hD hρ δ m 0 j
  refine ⟨C₀, C, ?_⟩
  intro g g₀ h a hh hsmall hg hout htime hell H B hB hlow hhigh f e
  exact hC g g₀ h a hh hsmall hg hout htime hell hB
    (fun i hi ↦ hlow i (by simpa only [Nat.add_zero] using hi))
    (fun i hi ↦ hhigh i (by simpa only [Nat.add_zero] using hi))
    [] rfl (by simp)


/-- The metric cutoff has no loss in the joint variables with positions
rescaled by the physical scale and frequency expressed as a scaled covector.
This is the input for amplitude derivatives with one inverse power of
the scale factored out per position derivative. -/
theorem exists_levelPhysicalTimeJet_truncation_bounds
    {lo hi c R D : ℝ} (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c)
    (hR : 0 ≤ R) (hrad : hi ^ 2 ≤ c * R ^ 2) (hD : 1 ≤ D)
    (δ : ℝ) (n : ℕ) (j : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Fin 3 → Fin 3 → ST → ℝ) (h a : ℝ), 0 < h →
      sourceScheduleScale h δ a ≤ 1 →
      (∀ x, ContDiff ℝ 2 (fun t ↦ levelScheduleMetric g t x)) →
      (∀ x ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ) →
      let B := fun (x : Space) (i : Fin 3) ↦ iteratedDeriv (i : ℕ)
        (fun t ↦ levelScheduleMetric g t x) a
      let H := sourceScheduleScale h δ a
      ContDiff ℝ ∞ B →
      (∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i B x‖ ≤ D ^ i * D / Real.sqrt H ^ i) →
      let p := levelPhysicalTimeJet j
        (physicalLevelMetricComplement (sourceScheduleScale h δ) g lo hi)
      (∀ x ξ, ξ ∉ Metric.closedBall 0 R → p ((a, x), H⁻¹ • ξ) = 0) ∧
      ∀ q : Space × Space,
        ‖iteratedFDeriv ℝ n
          ((fun z ↦ p ((a, z.1), H⁻¹ • z.2)) ∘ levelJetStretch H) q‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ :=
    exists_levelPhysicalTimeJet_stretched_bounds hlo hhi hc hR hrad hD δ n j
  refine ⟨C, hC, ?_⟩
  intro g h a hh hsmall htime hell B H hB hBj p
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  refine ⟨?_, hb g h a H hh hH htime hell hB (fun i hi x ↦ (hBj i hi x).trans ?_)⟩
  · intro x ξ hx
    change levelPhysicalTimeJet j _ ((a, x), H⁻¹ • ξ) = 0
    rw [levelPhysicalTimeJet_metricComplement_scaled g lo hi h δ a hh htime]
    exact image_eq_zero_of_notMem_tsupport (fun hmem ↦ hx
      (tsupport_levelLowSymbolTimeJet_subset (pow_lt_pow_left₀ hhi hlo (by decide))
        hc hR hrad (fun i ↦ levelMetricTimeJet δ (fun t ↦ levelScheduleMetric g t x) i a)
        (fun z ↦ by simpa only [levelMetricTimeJet, ite_true] using hell x z) j hmem))
  · have hroot : H ≤ Real.sqrt H := by
      rw [Real.le_sqrt (by positivity) hH.le]
      simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right hsmall hH.le
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hH i)
      (pow_le_pow_left₀ hH.le hroot i)

/-- The oscillator exterior and any other time-only potential contribute
zero to the commutator with a slice kernel. This removes the large
inverse-square oscillator coefficient before estimating truncation. -/
theorem physicalLevelKernelTest_time_mul (k : KS → ℝ) (c : ℝ → ℝ) (w : ST → ℝ) (z : ST) :
    physicalLevelKernelTest k (fun y ↦ c y.1 * w y) z =
      c z.1 * physicalLevelKernelTest k w z := by
  simp only [physicalLevelKernelTest, ← integral_const_mul]
  congr 1
  funext y
  ring

/-- Undoing the coefficient normalization in Fourier variables multiplies
the shift density by precisely the derivative cost that was factored out. -/
theorem fourier_levelDisplacement_undo_normalization (F : Space → ℝ) {H : ℝ}
    (hH : 0 < H) (l : ℕ) (q : Space) :
    𝓕 (fun x ↦ (F x : ℂ)) q =
      (H ^ (-(1 / 2) : ℝ)) ^ l •
        𝓕 (fun x ↦ ((((H ^ (-(1 / 2) : ℝ)) ^ l)⁻¹ * F x : ℝ) : ℂ)) q := by
  let c := (H ^ (-(1 / 2) : ℝ)) ^ l
  have hc : c ≠ 0 := (pow_pos (Real.rpow_pos_of_pos hH _) _).ne'
  change _ = c • 𝓕 (fun x ↦ ((c⁻¹ * F x : ℝ) : ℂ)) q
  simp only [Real.fourier_eq, Complex.ofReal_mul, ← Complex.real_smul, smul_comm
    (Real.fourierChar _), integral_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]

local notation "XY" => Space × Space

/-- Rescale both kernel positions and leave the scaled covector fixed. -/
@[expose] def levelKernelPositionStretch (H : ℝ) : XY × Space →L[ℝ] XY × Space :=
  (H • ContinuousLinearMap.fst ℝ XY Space).prod (ContinuousLinearMap.snd ℝ XY Space)

private theorem contDiff_levelGapAmplitudeJet {b : XY × Space → ℂ}
    (hb : ContDiff ℝ ∞ b) (H : ℝ) (L : XY →L[ℝ] Space) (vs : List XY) :
    ContDiff ℝ ∞ (levelGapAmplitudeJet H L b vs) := by
  induction vs with
  | nil => exact hb
  | cons v vs ih => exact contDiff_levelGapAmplitudeDeriv ih H L v

/-- Position dilation turns each scale-normalized truncation derivative
into an ordinary position derivative plus the same Fourier phase term. -/
theorem levelGapAmplitudeJet_comp_positionStretch {b : XY × Space → ℂ}
    (hb : ContDiff ℝ ∞ b) (H : ℝ) (L : XY →L[ℝ] Space) (vs : List XY) :
    levelGapAmplitudeJet H L b vs ∘ levelKernelPositionStretch H =
      levelGapAmplitudeJet 1 L (b ∘ levelKernelPositionStretch H) vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    let T := levelKernelPositionStretch H
    let F := levelGapAmplitudeJet H L b vs
    have hF : ContDiff ℝ ∞ F := contDiff_levelGapAmplitudeJet hb H L vs
    funext q
    change levelGapAmplitudeDeriv H L F v (T q) =
      levelGapAmplitudeDeriv 1 L (levelGapAmplitudeJet 1 L (b ∘ T) vs) v q
    rw [← ih]
    have hd := ((hF.differentiable (by simp) (T q)).hasFDerivAt.comp q T.hasFDerivAt).fderiv
    change levelGapAmplitudeDeriv H L F v (T q) = levelGapAmplitudeDeriv 1 L (F ∘ T) v q
    simp only [levelGapAmplitudeDeriv, hd, ContinuousLinearMap.comp_apply, one_smul]
    have hT : T (v, 0) = H • (v, (0 : Space)) := by
      simp [T, levelKernelPositionStretch]
    rw [hT, map_smul]
    rfl

private theorem norm_iterated_comp_clm_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : F → G} (hf : ContDiff ℝ ∞ f)
    (L : E →L[ℝ] F) (n : ℕ) (q : E) :
    ‖iteratedFDeriv ℝ n (f ∘ L) q‖ ≤ ‖iteratedFDeriv ℝ n f (L q)‖ * ‖L‖ ^ n := by
  rw [L.iteratedFDeriv_comp_right hf q (by simp)]
  simpa using ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ n f (L q)) (fun _ ↦ L)

private theorem exists_diagonal_difference_derivative_bound {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space,
      ‖iteratedFDeriv ℝ n (fun y ↦ ((levelMidpointDiagonal r y - 1 : ℝ) : ℂ)) x‖ ≤ C := by
  have hK : HasCompactSupport (levelMidpointDiagonal r) :=
    (isCompact_closedBall 0 r).of_isClosed_subset (isClosed_tsupport _)
      (tsupport_levelMidpointDiagonal_subset hr)
  have hs := contDiff_levelMidpointDiagonal r
  obtain ⟨C, hC⟩ := (hK.iteratedFDeriv (𝕜 := ℝ) n).exists_bound_of_continuous
    (hs.continuous_iteratedFDeriv (show (n : ℕ∞ω) ≤ ∞ by simp))
  refine ⟨max 0 C + 1, by positivity, fun x ↦ ?_⟩
  have hsm : ContDiff ℝ ∞ (fun y ↦ levelMidpointDiagonal r y - 1) := hs.sub contDiff_const
  change ‖iteratedFDeriv ℝ n (Complex.ofRealLI ∘ fun y ↦ levelMidpointDiagonal r y - 1) x‖ ≤ _
  rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left hsm.contDiffAt (by simp)]
  cases n with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    have hCx : ‖levelMidpointDiagonal r x‖ ≤ C := by
      simpa only [norm_iteratedFDeriv_zero] using hC x
    exact (norm_sub_le _ _).trans (add_le_add (hCx.trans (le_max_right _ _)) (by norm_num))
  | succ n =>
    rw [iteratedFDeriv_sub_const_apply (Nat.succ_le_succ (Nat.zero_le n))]
    exact ((hC x).trans (le_max_right _ _)).trans (le_add_of_nonneg_right zero_le_one)

/-- The actual diagonal-truncation difference amplitude has uniformly
bounded derivatives in rescaled kernel positions and scaled covectors.
The derivative order and fixed diagonal radius enter only the stage constant. -/
theorem exists_levelPhysicalTimeJet_truncation_amplitude_bounds
    {lo hi c R D r : ℝ} (hr : 0 < r) (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c)
    (hR : 0 ≤ R) (hrad : hi ^ 2 ≤ c * R ^ 2) (hD : 1 ≤ D)
    (δ : ℝ) (n : ℕ) (j : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Fin 3 → Fin 3 → ST → ℝ) (h a : ℝ), 0 < h →
      sourceScheduleScale h δ a ≤ 1 →
      (∀ i k, ContDiff ℝ ∞ (g i k)) →
      (∀ x, ContDiff ℝ 2 (fun t ↦ levelScheduleMetric g t x)) →
      (∀ x ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ) →
      let B := fun (x : Space) (i : Fin 3) ↦ iteratedDeriv (i : ℕ)
        (fun t ↦ levelScheduleMetric g t x) a
      let H := sourceScheduleScale h δ a
      ContDiff ℝ ∞ B →
      (∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i B x‖ ≤ D ^ i * D / Real.sqrt H ^ i) →
      let p := levelPhysicalTimeJet j
        (physicalLevelMetricComplement (sourceScheduleScale h δ) g lo hi)
      ∀ q : XY × Space, ‖iteratedFDeriv ℝ n
        (levelGapDifferenceAmplitude H r a p ∘ levelKernelPositionStretch H) q‖ ≤ C := by
  choose A hA hAd using fun k ↦ exists_diagonal_difference_derivative_bound hr k
  choose E hE hEd using fun k ↦ exists_levelPhysicalTimeJet_truncation_bounds
    hlo hhi hc hR hrad hD δ k j
  let L : XY × Space →L[ℝ] Space :=
    levelGapRelativePosition.comp (ContinuousLinearMap.fst ℝ XY Space)
  let M : XY × Space →L[ℝ] Space × Space :=
    ((1 / 2 : ℝ) • ((ContinuousLinearMap.fst ℝ Space Space +
      ContinuousLinearMap.snd ℝ Space Space).comp (ContinuousLinearMap.fst ℝ XY Space))).prod
      (ContinuousLinearMap.snd ℝ XY Space)
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
    (A i * ‖L‖ ^ i) * (E (n - i) * ‖M‖ ^ (n - i)), ?_, ?_⟩
  · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hA i) (pow_nonneg (norm_nonneg _) _)))
      (mul_nonneg (hE (n - i)) (pow_nonneg (norm_nonneg _) _))
  intro g h a hh hsmall hg htime hell B H hB hBj p q
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  let F := fun y : Space ↦ ((levelMidpointDiagonal r y - 1 : ℝ) : ℂ)
  let P := fun z : Space × Space ↦ p ((a, z.1), H⁻¹ • z.2)
  let G := Complex.ofRealLI ∘ P ∘ levelJetStretch H
  have hF : ContDiff ℝ ∞ F :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_levelMidpointDiagonal r).sub contDiff_const)
  have hp := contDiff_levelPhysicalTimeJet
    (contDiff_physicalLevelMetricComplement (schedule_scale_smooth h δ) hg lo hi) j
  have hP : ContDiff ℝ ∞ P :=
    hp.comp ((contDiff_const.prodMk contDiff_fst).prodMk (contDiff_snd.const_smul _))
  have hG : ContDiff ℝ ∞ G :=
    Complex.ofRealCLM.contDiff.comp (hP.comp (levelJetStretch H).contDiff)
  have he : levelGapDifferenceAmplitude H r a p ∘ levelKernelPositionStretch H =
      fun q ↦ (F ∘ (H • L)) q * (G ∘ M) q := by
    funext q
    change (levelMidpointDiagonal r (H • q.1.1 - H • q.1.2) - 1) •
      (p ((a, (1 / 2 : ℝ) • (H • q.1.1 + H • q.1.2)), H⁻¹ • q.2) : ℂ) =
      (levelMidpointDiagonal r (H • (q.1.1 - q.1.2)) - 1 : ℝ) *
        (p ((a, H • ((1 / 2 : ℝ) • (q.1.1 + q.1.2))), H⁻¹ • q.2) : ℂ)
    rw [smul_sub, ← smul_add, smul_comm (1 / 2 : ℝ) H, Complex.real_smul]
  have hL : ‖H • L‖ ≤ ‖L‖ := by
    rw [norm_smul, Real.norm_of_nonneg hH.le]
    exact mul_le_of_le_one_left (norm_nonneg _) hsmall
  rw [he]
  refine (norm_iteratedFDeriv_mul_le (hF.comp (H • L).contDiff) (hG.comp M.contDiff) q
    (by simp)).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hj : n - i ≤ n := Nat.sub_le n i
  have hGd : ‖iteratedFDeriv ℝ (n - i) G (M q)‖ ≤ E (n - i) := by
    change ‖iteratedFDeriv ℝ (n - i) (Complex.ofRealLI ∘ (P ∘ levelJetStretch H)) (M q)‖ ≤ _
    rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left
      (hP.comp (levelJetStretch H).contDiff).contDiffAt (by simp)]
    exact (hEd (n - i) g h a hh hsmall htime hell hB (fun i hi ↦ hBj i (hi.trans hj))).2 _
  have hFd : ‖iteratedFDeriv ℝ i (F ∘ (H • L)) q‖ ≤ A i * ‖L‖ ^ i :=
    (norm_iterated_comp_clm_le hF (H • L) i q).trans
      (mul_le_mul (hAd i _) (pow_le_pow_left₀ (norm_nonneg _) hL i) (by positivity) (hA i))
  have hGd' : ‖iteratedFDeriv ℝ (n - i) (G ∘ M) q‖ ≤ E (n - i) * ‖M‖ ^ (n - i) :=
    (norm_iterated_comp_clm_le hG M _ q).trans
      (mul_le_mul_of_nonneg_right hGd (by positivity))
  exact mul_le_mul (mul_le_mul_of_nonneg_left hFd (Nat.cast_nonneg _)) hGd'
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hA i) (pow_nonneg (norm_nonneg _) _)))

private theorem norm_iterated_positionDerivative_le {f : XY × Space → ℂ}
    (hf : ContDiff ℝ ∞ f) (v : XY) (n : ℕ) (q : XY × Space) :
    ‖iteratedFDeriv ℝ n (fun u ↦ fderiv ℝ f u (v, 0)) q‖ ≤
      ‖v‖ * ‖iteratedFDeriv ℝ (n + 1) f q‖ := by
  let D := fderiv ℝ f
  let L : ((XY × Space) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (v, 0)
  have hD : ContDiff ℝ ∞ D := hf.fderiv_right (by simp)
  change ‖iteratedFDeriv ℝ n (L ∘ D) q‖ ≤ _
  refine (L.norm_iteratedFDeriv_comp_left hD.contDiffAt (by simp)).trans ?_
  rw [show D = fderiv ℝ f from rfl, norm_iteratedFDeriv_fderiv]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro M
  change ‖M (v, (0 : Space))‖ ≤ _
  exact (M.le_opNorm _).trans_eq (by
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), mul_comm])

private abbrev phaseMultiplier (v : XY) (q : XY × Space) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I * (inner ℝ q.2 (levelGapRelativePosition v) : ℂ))

private theorem smooth_phaseMultiplier (v : XY) : ContDiff ℝ ∞ (phaseMultiplier v) :=
  contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_snd.inner ℝ contDiff_const))

private theorem exists_phaseMultiplier_bound (R : ℝ) (N : ℕ) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ v ∈ levelGapKernelDirections, ∀ k ≤ N, ∀ q : XY × Space,
      q.2 ∈ Metric.closedBall 0 R → ‖iteratedFDeriv ℝ k (phaseMultiplier v) q‖ ≤ P := by
  let V := ∑ i : Fin 3, ‖levelGapSpatialDirection i‖
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hv (v : XY) (hv : v ∈ levelGapKernelDirections) : ‖v‖ ≤ V := by
    rcases hv with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simpa only [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)] using
        (Finset.single_le_sum (fun i _ ↦ norm_nonneg (levelGapSpatialDirection i))
          (Finset.mem_univ i))
    · simpa only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)] using
        (Finset.single_le_sum (fun i _ ↦ norm_nonneg (levelGapSpatialDirection i))
          (Finset.mem_univ i))
  let F := fun q : XY × Space ↦ inner ℝ q.2 (levelGapRelativePosition q.1)
  have hF : ContDiff ℝ ∞ F := contDiff_snd.inner ℝ (levelGapRelativePosition.contDiff.comp contDiff_fst)
  obtain ⟨C, hC, hCb⟩ := exists_iteratedFDeriv_bound_on_closedBall hF N (max V R)
  let S := (0 : XY × Space →L[ℝ] XY).prod (ContinuousLinearMap.snd ℝ XY Space)
  have hS : ‖S‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro q
    change ‖((0 : XY), q.2)‖ ≤ _
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), one_mul, Prod.norm_def]
    exact le_max_right _ _
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg _) hC, ?_⟩
  intro v hv' k hk q hq
  let G := fun z : XY × Space ↦ (F ((v, 0) + z) : ℂ)
  have hG : ContDiff ℝ ∞ G :=
    Complex.ofRealCLM.contDiff.comp (hF.comp (contDiff_const.add contDiff_id))
  have he : phaseMultiplier v = c • (G ∘ S) := by
    funext x
    simp [phaseMultiplier, c, F, G, S, smul_eq_mul]
  rw [he, iteratedFDeriv_const_smul_apply (((hG.comp S.contDiff).contDiffAt).of_le (by simp)),
    norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_iterated_comp_clm_le hG S k q).trans ?_
  have hs : (v, (0 : Space)) + S q ∈ Metric.closedBall (0 : XY × Space) (max V R) := by
    rw [show (v, (0 : Space)) + S q = (v, q.2) by simp [S]]
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    exact ⟨(hv v hv').trans (le_max_left _ _),
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hq : ‖q.2‖ ≤ R).trans
        (le_max_right _ _)⟩
  have hGC : ‖iteratedFDeriv ℝ k G (S q)‖ ≤ C := by
    let F' := fun z : XY × Space ↦ F ((v, 0) + z)
    have hF' : ContDiff ℝ ∞ F' := hF.comp (contDiff_const.add contDiff_id)
    change ‖iteratedFDeriv ℝ k (Complex.ofRealLI ∘ F') (S q)‖ ≤ _
    rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left hF'.contDiffAt (by simp)]
    dsimp only [F']
    rw [iteratedFDeriv_comp_add_left]
    exact hCb k hk _ hs
  calc
    _ ≤ C * 1 ^ k :=
      mul_le_mul hGC (pow_le_pow_left₀ (norm_nonneg _) hS k) (by positivity) hC
    _ = _ := by rw [one_pow, mul_one]

private theorem norm_ampJet_bound {f : XY × Space → ℂ} (hf : ContDiff ℝ ∞ f)
    {R C : ℝ} (hC : 0 ≤ C) (N : ℕ)
    (hbase : ∀ k ≤ N, ∀ q : XY × Space, q.2 ∈ Metric.closedBall 0 R →
      ‖iteratedFDeriv ℝ k f q‖ ≤ C)
    {V P : ℝ} (hV : 0 ≤ V) (hP : 0 ≤ P)
    (hv : ∀ v ∈ levelGapKernelDirections, ‖v‖ ≤ V)
    (hphase : ∀ v ∈ levelGapKernelDirections, ∀ k ≤ N, ∀ q : XY × Space,
      q.2 ∈ Metric.closedBall 0 R → ‖iteratedFDeriv ℝ k (phaseMultiplier v) q‖ ≤ P)
    (vs : List XY) (hvs : ∀ v ∈ vs, v ∈ levelGapKernelDirections)
    (k : ℕ) (hk : k + vs.length ≤ N) (q : XY × Space) (hq : q.2 ∈ Metric.closedBall 0 R) :
    ‖iteratedFDeriv ℝ k (levelGapAmplitudeJet 1 levelGapRelativePosition f vs) q‖ ≤
      (V + P * ∑ d ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ))
        ^ vs.length * C := by
  let S (d : ℕ) : ℝ := ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ)
  let T := V + P * ∑ d ∈ Finset.range (N + 1), S d
  have hS (d : ℕ) : 0 ≤ S d := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hT : 0 ≤ T := add_nonneg hV (mul_nonneg hP (Finset.sum_nonneg fun _ _ ↦ hS _))
  change _ ≤ T ^ vs.length * C
  induction vs generalizing k with
  | nil => simpa only [levelGapAmplitudeJet, List.length_nil, pow_zero, one_mul] using hbase k (by simpa using hk) q hq
  | cons v vs ih =>
    let F := levelGapAmplitudeJet 1 levelGapRelativePosition f vs
    let U := T ^ vs.length * C
    have hU : 0 ≤ U := mul_nonneg (pow_nonneg hT _) hC
    have hv' := hvs v List.mem_cons_self
    have hF : ContDiff ℝ ∞ F := contDiff_levelGapAmplitudeJet hf 1 levelGapRelativePosition vs
    let J := fun u : XY × Space ↦ fderiv ℝ F u (v, 0)
    have hJ : ContDiff ℝ ∞ J := (hF.fderiv_right (by simp)).clm_apply contDiff_const
    have hb (i : ℕ) (hi : i + vs.length ≤ N) :
        ‖iteratedFDeriv ℝ i F q‖ ≤ U :=
      ih (fun w hw ↦ hvs w (List.mem_cons_of_mem _ hw)) i hi
    have hD : ‖iteratedFDeriv ℝ k J q‖ ≤ V * U :=
      (norm_iterated_positionDerivative_le hF v k q).trans
        (mul_le_mul (hv v hv') (hb (k + 1) (by simp only [List.length_cons] at hk; omega))
          (norm_nonneg _) hV)
    have hprod : ‖iteratedFDeriv ℝ k (fun u ↦ phaseMultiplier v u * F u) q‖ ≤
        S k * (P * U) := by
      refine (norm_iteratedFDeriv_mul_le (smooth_phaseMultiplier v) hF q (by simp)).trans ?_
      simp only [S, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ k := by have := Finset.mem_range.mp hi; omega
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hphase v hv' i (by omega) q hq)
          (hb (k - i) (by simp only [List.length_cons] at hk; omega)) (norm_nonneg _) hP) (Nat.cast_nonneg _)
    have he : levelGapAmplitudeJet 1 levelGapRelativePosition f (v :: vs) =
        fun u ↦ J u + phaseMultiplier v u * F u := by
      funext u
      change (1 : ℝ) • _ + _ = _
      rw [one_smul]
    rw [he]
    change ‖iteratedFDeriv ℝ k
      (J + fun u ↦ phaseMultiplier v u * F u) q‖ ≤ _
    rw [iteratedFDeriv_add_apply (hJ.contDiffAt.of_le (by simp))
      (((smooth_phaseMultiplier v).mul hF).contDiffAt.of_le (by simp))]
    calc
      _ ≤ V * U + S k * (P * U) := (norm_add_le _ _).trans (add_le_add hD hprod)
      _ = (V + P * S k) * U := by ring
      _ ≤ T * U := by
        exact mul_le_mul_of_nonneg_right (add_le_add (show V ≤ V from le_rfl)
          (mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun d _ ↦ hS d) (Finset.mem_range.mpr (by omega))) hP)) hU
      _ = T ^ (v :: vs).length * C := by simp only [U, List.length_cons, pow_succ]; ring

/-- The concrete kernel-amplitude seminorms required by the full truncation
theorem. For cutoff time order j and position order l with j + l ≤ 2,
the scaled symbol needs only the prescribed frequency reserve plus l
derivatives. The scale factors for positions are already in the amplitude jets. -/
theorem exists_levelPhysicalTimeJet_full_truncation_jets
    {lo hi c R D r : ℝ} (hr : 0 < r) (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c)
    (hR : 0 ≤ R) (hrad : hi ^ 2 ≤ c * R ^ 2) (hD : 1 ≤ D)
    (δ : ℝ) (d : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (g : Fin 3 → Fin 3 → ST → ℝ) (h a : ℝ), 0 < h →
      sourceScheduleScale h δ a ≤ 1 →
      (∀ i k, ContDiff ℝ ∞ (g i k)) →
      (∀ x, ContDiff ℝ 2 (fun t ↦ levelScheduleMetric g t x)) →
      (∀ x ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ) →
      let B := fun (x : Space) (i : Fin 3) ↦ iteratedDeriv (i : ℕ)
        (fun t ↦ levelScheduleMetric g t x) a
      let H := sourceScheduleScale h δ a
      ContDiff ℝ ∞ B →
      (∀ i ≤ 2 * d + 2, ∀ x, ‖iteratedFDeriv ℝ i B x‖ ≤ D ^ i * D / Real.sqrt H ^ i) →
      let p := physicalLevelMetricComplement (sourceScheduleScale h δ) g lo hi
      (∀ j z ξ, ξ ∉ Metric.closedBall 0 R →
        levelPhysicalTimeJet j p ((a, z), H⁻¹ • ξ) = 0) ∧
      ∀ (j : Fin 3) (vs : List XY), vs.length + (j : ℕ) ≤ 2 →
        (∀ v ∈ vs, v ∈ levelGapKernelDirections) →
        ∀ k ≤ 2 * d, ∀ z ξ, ‖iteratedFDeriv ℝ k
          (fun η ↦ levelGapAmplitudeJet H levelGapRelativePosition
            (levelGapDifferenceAmplitude H r a (levelPhysicalTimeJet j p)) vs (z, η)) ξ‖ ≤ A := by
  let N := 2 * d + 2
  choose C hC hCb using fun (k : ℕ) (j : Fin 3) ↦
    exists_levelPhysicalTimeJet_truncation_amplitude_bounds hr hlo hhi hc hR hrad hD δ k j
  let C₀ : ℝ := ∑ k ∈ Finset.range (N + 1), ∑ j : Fin 3, C k j
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hC _ _
  have hCC (k : ℕ) (hk : k ≤ N) (j : Fin 3) : C k j ≤ C₀ :=
    (Finset.single_le_sum (fun i _ ↦ hC k i) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hC i j)
        (Finset.mem_range.mpr (by omega)))
  obtain ⟨P, hP, hphase⟩ := exists_phaseMultiplier_bound R N
  let V := ∑ i : Fin 3, ‖levelGapSpatialDirection i‖
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hv (v : XY) (hv : v ∈ levelGapKernelDirections) : ‖v‖ ≤ V := by
    rcases hv with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simpa only [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)] using
        (Finset.single_le_sum (fun i _ ↦ norm_nonneg (levelGapSpatialDirection i))
          (Finset.mem_univ i))
    · simpa only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)] using
        (Finset.single_le_sum (fun i _ ↦ norm_nonneg (levelGapSpatialDirection i))
          (Finset.mem_univ i))
  let T := V + P * ∑ k ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)
  have hT : 0 ≤ T := add_nonneg hV
    (mul_nonneg hP (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))
  let A := max 1 T ^ 2 * C₀
  have hA : 0 ≤ A := mul_nonneg (sq_nonneg _) hC₀
  refine ⟨A, hA, ?_⟩
  intro g h a hh hsmall hg htime hell B H hB hBj p
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  have hs (j : Fin 3) : ∀ z ξ, ξ ∉ Metric.closedBall 0 R →
      levelPhysicalTimeJet j p ((a, z), H⁻¹ • ξ) = 0 := by
    obtain ⟨_, _, hb⟩ := exists_levelPhysicalTimeJet_truncation_bounds
      hlo hhi hc hR hrad hD δ 0 j
    exact (hb g h a hh hsmall htime hell hB (fun i hi ↦ hBj i (by omega))).1
  refine ⟨hs, ?_⟩
  intro j vs hvlen hvs k hk z ξ
  let b := levelGapDifferenceAmplitude H r a (levelPhysicalTimeJet j p)
  let F := b ∘ levelKernelPositionStretch H
  let J := levelGapAmplitudeJet 1 levelGapRelativePosition F vs
  have hb : ContDiff ℝ ∞ b := by
    let p' := levelPhysicalTimeJet j p
    have hp' : ContDiff ℝ ∞ p' := contDiff_levelPhysicalTimeJet
      (contDiff_physicalLevelMetricComplement (schedule_scale_smooth h δ) hg lo hi) j
    have h₁ : ContDiff ℝ ∞ (fun q : XY × Space ↦
        levelMidpointDiagonal r (q.1.1 - q.1.2) - 1) :=
      ((contDiff_levelMidpointDiagonal r).comp
        ((contDiff_fst.comp contDiff_fst).sub (contDiff_snd.comp contDiff_fst))).sub contDiff_const
    exact h₁.smul (Complex.ofRealCLM.contDiff.comp (hp'.comp
      ((contDiff_const.prodMk (((contDiff_fst.comp contDiff_fst).add
        (contDiff_snd.comp contDiff_fst)).const_smul (1 / 2 : ℝ))).prodMk
          (contDiff_snd.const_smul H⁻¹))))
  have hF : ContDiff ℝ ∞ F := hb.comp (levelKernelPositionStretch H).contDiff
  have hJ : ContDiff ℝ ∞ J := contDiff_levelGapAmplitudeJet hF 1 levelGapRelativePosition vs
  have hbase (i : ℕ) (hi : i ≤ N) (q : XY × Space) (_ : q.2 ∈ Metric.closedBall 0 R) :
      ‖iteratedFDeriv ℝ i F q‖ ≤ C₀ :=
    (hCb i j g h a hh hsmall hg htime hell hB (fun s hs ↦ hBj s (hs.trans hi)) q).trans
      (hCC i hi j)
  have hJb (q : XY × Space) : ‖iteratedFDeriv ℝ k J q‖ ≤ A := by
    by_cases hq : q.2 ∈ Metric.closedBall 0 R
    · refine (norm_ampJet_bound hF hC₀ N hbase hV hP hv hphase vs hvs k (by omega) q hq).trans ?_
      apply mul_le_mul_of_nonneg_right _ hC₀
      calc
        T ^ vs.length ≤ max 1 T ^ vs.length := pow_le_pow_left₀ hT (le_max_right _ _) _
        _ ≤ max 1 T ^ 2 := pow_le_pow_right₀ (le_max_left _ _) (by omega)
    · have ho : IsOpen {q : XY × Space | q.2 ∉ Metric.closedBall (0 : Space) R} :=
        (Metric.isClosed_closedBall.isOpen_compl).preimage continuous_snd
      have he : J =ᶠ[𝓝 q] (fun _ ↦ 0) := by
        filter_upwards [ho.mem_nhds hq] with u hu
        refine (levelGapAmplitudeJet_properties 1 levelGapRelativePosition hF vs).2 u.1 u.2
          (.of_forall fun y ↦ ?_)
        change (levelMidpointDiagonal r _ - 1) •
          (levelPhysicalTimeJet j p ((a, _), H⁻¹ • u.2) : ℂ) = 0
        rw [hs j _ _ hu, Complex.ofReal_zero, smul_zero]
      rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
      simpa only [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero] using hA
  let S := (0 : Space →L[ℝ] XY).prod (ContinuousLinearMap.id ℝ Space)
  let Fξ := fun q : XY × Space ↦ J ((H⁻¹ • z, 0) + q)
  have hFξ : ContDiff ℝ ∞ Fξ := hJ.comp (contDiff_const.add contDiff_id)
  have hS : ‖S‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    change ‖((0 : XY), y)‖ ≤ _
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), one_mul]
  have he : (fun η ↦ levelGapAmplitudeJet H levelGapRelativePosition b vs (z, η)) = Fξ ∘ S := by
    funext η
    have hTq : levelKernelPositionStretch H (H⁻¹ • z, η) = (z, η) := by
      simp [levelKernelPositionStretch, smul_smul, mul_inv_cancel₀ hH.ne']
    have hj := congrFun (levelGapAmplitudeJet_comp_positionStretch hb H
      levelGapRelativePosition vs) (H⁻¹ • z, η)
    change levelGapAmplitudeJet H levelGapRelativePosition b vs
        (levelKernelPositionStretch H (H⁻¹ • z, η)) = J (H⁻¹ • z, η) at hj
    rw [hTq] at hj
    simpa [Fξ, S, Function.comp_def] using hj
  change ‖iteratedFDeriv ℝ k (fun η ↦ levelGapAmplitudeJet H levelGapRelativePosition b vs (z, η)) ξ‖ ≤ _
  rw [he]
  refine (norm_iterated_comp_clm_le hFξ S k ξ).trans ?_
  have hBξ : ‖iteratedFDeriv ℝ k Fξ (S ξ)‖ ≤ A := by
    dsimp only [Fξ]
    rw [iteratedFDeriv_comp_add_left]
    exact hJb _
  exact (mul_le_mul hBξ (pow_le_pow_left₀ (norm_nonneg _) hS k) (by positivity) hA).trans_eq
    (by rw [one_pow, mul_one])

end NLW
