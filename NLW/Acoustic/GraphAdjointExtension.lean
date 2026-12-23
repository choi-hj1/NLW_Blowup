module

public import NLW.Acoustic.GraphTrialAdjoint
public import NLW.Acoustic.GraphCutoffJets
public import NLW.Scalar.ShiftWeight

import NLW.Scalar.BackwardCoefficientMoment
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # All-space graph adjoint coefficients

A fixed spatial cutoff localizes the compact parts while the identity matrix
provides the constant part of the spatial principal coefficient.
-/

public section

open ContinuousLinearMap Filter Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "∂ₐ" => spacetimeBasisPartial 0

/-- Iterate differentiation in the graph time direction at fixed spatial coordinate. -/
@[expose] noncomputable def graphAdjointTimeJet : ℕ → (ST → ℝ) → (ST → ℝ)
  | 0, f => f
  | n + 1, f => ∂ₐ (graphAdjointTimeJet n f)

/-- Extend a graph coefficient to the constant `c` outside the spatial cutoff. -/
@[expose] noncomputable def graphAdjointExtend (t₀ : ℝ) (χ : Space → ℝ) (c : ℝ)
    (f : ST → ℝ) (z : ST) : ℝ :=
  c + graphSourceExtend t₀ χ (fun y ↦ f y - c) z.1 z.2

/-- The extension is the original coefficient wherever the cutoff is one. -/
theorem graph_adjoint_extend_eq {t₀ : ℝ} {χ : Space → ℝ} {c : ℝ} {f : ST → ℝ}
    {z : ST} (ha : t₀ < z.1) (hx : χ z.2 = 1) :
    graphAdjointExtend t₀ χ c f z = f z := by
  simp only [graphAdjointExtend, graphSourceExtend, ite_eq_left ha, hx, one_mul]
  ring

/-- The extension has the prescribed constant value off the cutoff support. -/
theorem graph_adjoint_extend_eq_const {t₀ : ℝ} {χ : Space → ℝ} {c : ℝ} {f : ST → ℝ}
    {z : ST} (hx : z.2 ∉ tsupport χ) : graphAdjointExtend t₀ χ c f z = c := by
  have hχ := image_eq_zero_of_notMem_tsupport hx
  simp only [graphAdjointExtend, graphSourceExtend, hχ, zero_mul, ite_self, add_zero]

/-- The compact remainder of each slice is supported in the cutoff support. -/
theorem tsupport_graph_adjoint_extend_sub_const (t₀ : ℝ) (χ : Space → ℝ) (c : ℝ)
    (f : ST → ℝ) (a : ℝ) :
    tsupport (fun x ↦ graphAdjointExtend t₀ χ c f (a, x) - c) ⊆ tsupport χ := by
  have h : (fun x ↦ graphAdjointExtend t₀ χ c f (a, x) - c) =
      graphSourceExtend t₀ χ (fun z ↦ f z - c) a := by
    funext x
    exact add_sub_cancel_left c _
  rw [h]
  exact tsupport_graphSourceExtend_subset _ _ _ _

/-- The cutoff preserves joint smoothness on the time tail. -/
theorem contDiffOn_graphAdjointExtend {t₀ R : ℝ} {χ : Space → ℝ} {f : ST → ℝ}
    (c : ℝ) (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ ball 0 R)
    (hf : ContDiffOn ℝ ∞ f (Ioi t₀ ×ˢ ball 0 R)) :
    ContDiffOn ℝ ∞ (graphAdjointExtend t₀ χ c f) (Ioi t₀ ×ˢ univ) :=
  contDiffOn_const.add (contDiffOn_graphSourceExtend hχ hs (hf.sub contDiffOn_const))

private theorem time_partial_extend {t₀ R : ℝ} {χ : Space → ℝ} {f : ST → ℝ}
    (c : ℝ) (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ ball 0 R)
    (hf : ContDiffOn ℝ ∞ f (Ioi t₀ ×ˢ ball 0 R)) :
    EqOn (∂ₐ (graphAdjointExtend t₀ χ c f))
      (graphAdjointExtend t₀ χ 0 (∂ₐ f)) (Ioi t₀ ×ˢ univ) := by
  intro z hz
  have ha : t₀ < z.1 := hz.1
  by_cases hx : z.2 ∈ ball (0 : Space) R
  · have hloc : graphAdjointExtend t₀ χ c f =ᶠ[𝓝 z] fun y ↦ c + χ y.2 * (f y - c) := by
      filter_upwards [(isOpen_Ioi.prod isOpen_univ).mem_nhds hz] with y hy
      exact congrArg (c + ·) (ite_eq_left (show t₀ < y.1 from hy.1))
    have hd := (hf.contDiffAt ((isOpen_Ioi.prod isOpen_ball).mem_nhds ⟨ha, hx⟩)).differentiableAt (by simp)
    have hχd : DifferentiableAt ℝ (fun y : ST ↦ χ y.2) z :=
      (hχ.differentiable (by simp) (z.2)).comp z differentiableAt_snd
    have hχzero : fderiv ℝ (fun y : ST ↦ χ y.2) z (1, 0) = 0 := by
      change fderiv ℝ (χ ∘ Prod.snd) z (1, 0) = 0
      rw [fderiv_comp z (hχ.differentiable (by simp) z.2) differentiableAt_snd, fderiv_snd]
      change fderiv ℝ χ z.2 0 = 0
      exact map_zero _
    have hsub : HasFDerivAt (fun y : ST ↦ f y - c) (fderiv ℝ f z) z :=
      hd.hasFDerivAt.sub_const c
    have hmul : HasFDerivAt (fun y : ST ↦ χ y.2 * (f y - c))
        (χ z.2 • fderiv ℝ f z + (f z - c) • fderiv ℝ (fun y : ST ↦ χ y.2) z) z :=
      hχd.hasFDerivAt.mul hsub
    unfold spacetimeBasisPartial
    rw [spacetimeBasisDirection_zero, hloc.fderiv_eq, fderiv_const_add, hmul.fderiv]
    simp only [graphAdjointExtend, graphSourceExtend, ite_eq_left ha, zero_add, sub_zero,
      add_apply, smul_apply, smul_eq_mul, hχzero, mul_zero, add_zero]
  · have hout : graphAdjointExtend t₀ χ c f =ᶠ[𝓝 z] fun _ ↦ c := by
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (isClosed_closure.isOpen_compl.mem_nhds (show z.2 ∈ (tsupport χ)ᶜ from fun h ↦ hx (hs h)))]
        with y hy
      exact graph_adjoint_extend_eq_const hy
    rw [graph_adjoint_extend_eq_const (fun h ↦ hx (hs h))]
    simp only [spacetimeBasisPartial, hout.fderiv_eq, fderiv_const_apply, zero_apply]

private theorem graph_fixed_time_jet {t₀ R : ℝ} {ρ : ℝ → ℝ} {N : WithTop ℕ}
    {k : ℕ} {f : ST → ℝ} (hf : GraphFixedJets t₀ R ρ N k f) {m : ℕ} (hm : m ≤ k) :
    GraphFixedJets t₀ R ρ N (k - m) (graphAdjointTimeJet m f) := by
  induction m with
  | zero => exact hf
  | succ m ih =>
    have h := ih (Nat.le_of_succ_le hm)
    have he : k - m = (k - (m + 1)) + 1 := by omega
    rw [he] at h
    exact h.2 0

private theorem graph_fixed_smooth {t₀ R : ℝ} {ρ : ℝ → ℝ} {N : WithTop ℕ}
    {k : ℕ} {f : ST → ℝ} (hf : GraphFixedJets t₀ R ρ N k f) :
    ContDiffOn ℝ ∞ f (Ioi t₀ ×ˢ ball 0 R) := by
  induction k with
  | zero => exact hf.1
  | succ k ih => exact ih hf.1

/-- Time differentiation commutes with the cutoff on the open tail. Positive
orders have zero exterior part because the prescribed exterior value is constant. -/
theorem graph_adjoint_time_jet_extend {t₀ R : ℝ} {χ : Space → ℝ} {c : ℝ} {f : ST → ℝ}
    {ρ : ℝ → ℝ} {N : WithTop ℕ} {k m : ℕ} (hm : m ≤ k)
    (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ ball 0 R)
    (hf : GraphFixedJets t₀ R ρ N k f) :
    EqOn (graphAdjointTimeJet m (graphAdjointExtend t₀ χ c f))
      (graphAdjointExtend t₀ χ (if m = 0 then c else 0) (graphAdjointTimeJet m f))
      (Ioi t₀ ×ˢ univ) := by
  induction m with
  | zero => simp only [graphAdjointTimeJet, ite_true, eqOn_refl]
  | succ m ih =>
    intro z hz
    have he : graphAdjointTimeJet m (graphAdjointExtend t₀ χ c f) =ᶠ[𝓝 z]
        graphAdjointExtend t₀ χ (if m = 0 then c else 0) (graphAdjointTimeJet m f) :=
      Filter.mem_of_superset ((isOpen_Ioi.prod isOpen_univ).mem_nhds hz)
        (ih (Nat.le_of_succ_le hm))
    change ∂ₐ (graphAdjointTimeJet m (graphAdjointExtend t₀ χ c f)) z = _
    have hderiv := congrArg (fun L : ST →L[ℝ] ℝ ↦ L (spacetimeBasisDirection 0)) he.fderiv_eq
    exact hderiv.trans (time_partial_extend _ hχ hs
      (graph_fixed_smooth (graph_fixed_time_jet hf (Nat.le_of_succ_le hm))) hz)

/-- The same fixed compact support contains the remainders of all available
time derivatives of the extension. -/
theorem tsupport_graph_adjoint_time_jet_extend_sub_const {t₀ R : ℝ} {χ : Space → ℝ}
    {c : ℝ} {f : ST → ℝ} {ρ : ℝ → ℝ} {N : WithTop ℕ} {k m : ℕ} (hm : m ≤ k)
    (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ ball 0 R)
    (hf : GraphFixedJets t₀ R ρ N k f) {a : ℝ} (ha : t₀ < a) :
    tsupport (fun x ↦ graphAdjointTimeJet m (graphAdjointExtend t₀ χ c f) (a, x) -
      (if m = 0 then c else 0)) ⊆ tsupport χ := by
  have he := graph_adjoint_time_jet_extend (c := c) hm hχ hs hf
  have hpoint (x : Space) :
      graphAdjointTimeJet m (graphAdjointExtend t₀ χ c f) (a, x) =
        graphAdjointExtend t₀ χ (if m = 0 then c else 0) (graphAdjointTimeJet m f) (a, x) :=
    he ⟨ha, mem_univ x⟩
  simp_rw [hpoint]
  exact tsupport_graph_adjoint_extend_sub_const t₀ χ (if m = 0 then c else 0)
    (graphAdjointTimeJet m f) a

/-- Spatially uniform bounds, with a fixed cost per derivative, on the entire
space over the open time tail. -/
structure GraphAdjointGlobalJets (t₀ : ℝ) (ρ : ℝ → ℝ) (N : WithTop ℕ) (f : ST → ℝ) : Prop where
  smooth : ∀ a > t₀, ContDiff ℝ ∞ (fun x ↦ f (a, x))
  bounds : ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
    ∀ n : ℕ, (n : WithTop ℕ) ≤ N → ∀ a > t₀, ∀ x : Space,
      ‖iteratedFDeriv ℝ n (fun y ↦ f (a, y)) x‖ ≤ C n * ρ a ^ n

private theorem global_jets_eqOn {t₀ : ℝ} {ρ : ℝ → ℝ} {N : WithTop ℕ} {f g : ST → ℝ}
    (hf : GraphAdjointGlobalJets t₀ ρ N f) (he : EqOn f g (Ioi t₀ ×ˢ univ)) :
    GraphAdjointGlobalJets t₀ ρ N g := by
  have h a (ha : a > t₀) : (fun x ↦ f (a, x)) = fun x ↦ g (a, x) :=
    funext fun x ↦ he ⟨ha, mem_univ x⟩
  refine ⟨fun a ha ↦ h a ha ▸ hf.smooth a ha, ?_⟩
  obtain ⟨C, hC, hb⟩ := hf.bounds
  exact ⟨C, hC, fun n hn a ha x ↦ h a ha ▸ hb n hn a ha x⟩

private theorem graph_spatial_jets_sub_const {t₀ R : ℝ} {ρ : ℝ → ℝ} {N : WithTop ℕ}
    {f : ST → ℝ} (c : ℝ) (hf : GraphSpatialJets t₀ R ρ N f) :
    GraphSpatialJets t₀ R ρ N (fun z ↦ f z - c) := by
  obtain ⟨A, hA, hbound⟩ := hf.bounds
  refine ⟨fun a ha ↦ (hf.smooth a ha).sub contDiffOn_const,
    ⟨fun n ↦ A n + if n = 0 then ‖c‖ else 0, ?_, ?_⟩⟩
  · intro n
    exact add_nonneg (hA n) (by split <;> positivity)
  · intro n hn a ha x hx
    cases n with
    | zero =>
      simpa only [norm_iteratedFDeriv_zero, ite_true, pow_zero, mul_one] using
        (norm_sub_le (f (a, x)) c).trans (add_le_add_left
          (by simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using hbound 0 hn a ha x hx) ‖c‖)
    | succ n =>
      rw [iteratedFDeriv_sub_const_apply (Nat.succ_le_succ (Nat.zero_le n))]
      simpa only [ite_eq_right (Nat.succ_ne_zero n), add_zero] using hbound (n + 1) hn a ha x hx

private theorem cutoff_global_jets {t₀ R : ℝ} {χ : Space → ℝ} {ρ : ℝ → ℝ} {N : WithTop ℕ}
    {f : ST → ℝ} (hρ : ∀ a > t₀, 1 ≤ ρ a)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ ball 0 R)
    (hf : GraphSpatialJets t₀ R ρ N f) :
    GraphAdjointGlobalJets t₀ ρ N (uncurry (graphSourceExtend t₀ χ f)) := by
  obtain ⟨D, hD₀, hD⟩ := exists_graph_source_cutoff_derivative_bounds hχ hc
  obtain ⟨A, hA, hbound⟩ := hf.bounds
  let C (n : ℕ) := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * D i * A (n - i)
  have hC n : 0 ≤ C n := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hD₀ i)) (hA (n - i))
  have hfreeze (a : ℝ) (ha : a > t₀) :
      ContDiffOn ℝ ∞ (fun z : ST ↦ f (a, z.2)) (Ioi t₀ ×ˢ ball 0 R) :=
    (hf.smooth a ha).comp contDiff_snd.contDiffOn (fun _ hz ↦ hz.2)
  refine ⟨fun a ha ↦ (graph_source_extend_real_slice hχ hc hs (hfreeze a ha) a).1, ⟨C, hC, ?_⟩⟩
  intro n hn a ha x
  have hscale : 0 ≤ ρ a ^ n := pow_nonneg (zero_le_one.trans (hρ a ha)) _
  have hb (i : ℕ) (hi : i ≤ n) (y : Space) (hy : y ∈ ball (0 : Space) R) :
      ‖iteratedFDeriv ℝ i (fun y ↦ f (a, y)) y‖ ≤ A i * ρ a ^ n :=
    (hbound i ((WithTop.coe_le_coe.mpr hi).trans hn) a ha y hy).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hρ a ha) hi) (hA i))
  have h := norm_iteratedFDeriv_graphSourceExtend_le n hχ hs (hfreeze a ha) ha hD
    (B := fun i ↦ A i * ρ a ^ n) (fun i _ ↦ mul_nonneg (hA i) hscale) hb x
  change ‖iteratedFDeriv ℝ n (graphSourceExtend t₀ χ f a) x‖ ≤ _
  have hfrozen : graphSourceExtend t₀ χ (fun z ↦ f (a, z.2)) a = graphSourceExtend t₀ χ f a :=
    funext fun y ↦ by rfl
  rw [hfrozen] at h
  simpa only [C, Finset.sum_mul, mul_assoc] using h

/-- Spatial localization preserves every available spatial derivative estimate,
with constants depending only on the cutoff, the original bounds and the exterior value. -/
theorem graph_adjoint_extend_spatial_jets {t₀ R : ℝ} {χ : Space → ℝ} {ρ : ℝ → ℝ}
    {N : WithTop ℕ} {f : ST → ℝ} (c : ℝ) (hρ : ∀ a > t₀, 1 ≤ ρ a)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ ball 0 R)
    (hf : GraphSpatialJets t₀ R ρ N f) :
    GraphAdjointGlobalJets t₀ ρ N (graphAdjointExtend t₀ χ c f) := by
  let g := uncurry (graphSourceExtend t₀ χ (fun z ↦ f z - c))
  have hg : GraphAdjointGlobalJets t₀ ρ N g :=
    cutoff_global_jets hρ hχ hc hs (graph_spatial_jets_sub_const c hf)
  obtain ⟨A, hA, hb⟩ := hg.bounds
  refine ⟨fun a ha ↦ contDiff_const.add (hg.smooth a ha),
    ⟨fun n ↦ A n + if n = 0 then ‖c‖ else 0, ?_, ?_⟩⟩
  · intro n
    exact add_nonneg (hA n) (by split <;> positivity)
  · intro n hn a ha x
    change ‖iteratedFDeriv ℝ n (fun y ↦ c + g (a, y)) x‖ ≤ _
    cases n with
    | zero =>
      simpa only [norm_iteratedFDeriv_zero, ite_true, pow_zero, mul_one] using
        ((norm_add_le c (g (a, x))).trans (add_le_add_right
          (by simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using hb 0 hn a ha x) ‖c‖)).trans_eq
          (add_comm _ _)
    | succ n =>
      change ‖iteratedFDeriv ℝ (n + 1) ((fun _ : Space ↦ c) + fun y ↦ g (a, y)) x‖ ≤ _
      rw [iteratedFDeriv_add_apply contDiffAt_const ((hg.smooth a ha).contDiffAt.of_le (by simp)),
        iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n), Pi.zero_apply, zero_add]
      simpa only [ite_eq_right (Nat.succ_ne_zero n), add_zero] using hb (n + 1) hn a ha x

/-- Cutoff and constant extension preserve the mixed time and spatial jet bounds. -/
theorem graph_adjoint_extend_mixed_jets {t₀ R : ℝ} {χ : Space → ℝ} {ρ : ℝ → ℝ}
    {N : WithTop ℕ} {f : ST → ℝ} {k m : ℕ} (c : ℝ) (hm : m ≤ k)
    (hρ : ∀ a > t₀, 1 ≤ ρ a) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ ball 0 R) (hf : GraphFixedJets t₀ R ρ N k f) :
    GraphAdjointGlobalJets t₀ ρ N (graphAdjointTimeJet m (graphAdjointExtend t₀ χ c f)) :=
  global_jets_eqOn (graph_adjoint_extend_spatial_jets _ hρ hχ hc hs
    (graph_fixed_time_jet hf hm).spatial) (graph_adjoint_time_jet_extend hm hχ hs hf).symm


/-- Fourier inversion and a uniform second absolute moment for a coefficient
with a prescribed atom at frequency zero. -/
structure GraphAdjointFourierMoments (t₀ c : ℝ) (f : ST → ℝ) : Prop where
  bound : ∃ M : ℝ, ∀ a > t₀,
    let density := 𝓕 (fun x ↦ (↑(f (a, x) - c) : ℂ))
    Integrable (fun ξ ↦ japaneseBracket ξ ^ 2 * ‖density ξ‖) ∧
    ‖c‖ + (∫ ξ, japaneseBracket ξ ^ 2 * ‖density ξ‖) ≤ M ∧
    ∀ x : Space, (f (a, x) : ℂ) = (c : ℂ) + 𝓕⁻ density x

/-- The zeroth-frequency contribution in the inversion formula is the Dirac
atom with the prescribed constant amplitude. -/
theorem GraphAdjointFourierMoments.inversion_with_dirac {t₀ c : ℝ} {f : ST → ℝ}
    (hf : GraphAdjointFourierMoments t₀ c f) {a : ℝ} (ha : t₀ < a) (x : Space) :
    (f (a, x) : ℂ) =
      (∫ ξ : Space, Complex.exp (↑(2 * Real.pi * @inner ℝ Space _ ξ x) * Complex.I) * (c : ℂ)
        ∂(Measure.dirac 0)) + 𝓕⁻ (𝓕 (fun y ↦ (↑(f (a, y) - c) : ℂ))) x := by
  obtain ⟨M, hM⟩ := hf.bound
  rw [integral_dirac]
  simpa using (hM a ha).2.2 x

/-- The Fourier density of the compact remainder has a bounded second absolute
moment. The constant part is represented separately by its mass at frequency zero.
The weighted norm includes the absolute mass of this atom. -/
theorem graph_adjoint_extend_fourier {t₀ R : ℝ} {χ : Space → ℝ} {f : ST → ℝ}
    (c : ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ ball 0 R) (hf : GraphSpatialJets t₀ R (fun _ ↦ 1) 100 f) :
    GraphAdjointFourierMoments t₀ c (graphAdjointExtend t₀ χ c f) := by
  let u (z : ST) := f z - c
  have hg := cutoff_global_jets (fun _ _ ↦ le_rfl) hχ hc hs
    (graph_spatial_jets_sub_const c hf)
  obtain ⟨A, hA, hb⟩ := hg.bounds
  let B := max (A 0) (A 4)
  have hB : 0 ≤ B := (hA 0).trans (le_max_left _ _)
  let D := fourierL1Constant * (2 ^ (2 + 2 : ℕ) * (1 + 3 ^ (2 + 2 : ℕ))) *
    Real.sqrt (volume.real (tsupport χ))
  refine ⟨⟨‖c‖ + D * B, ?_⟩⟩
  intro a ha
  let q (x : Space) := (↑(graphAdjointExtend t₀ χ c f (a, x) - c) : ℂ)
  let density := 𝓕 q
  change Integrable (fun ξ ↦ japaneseBracket ξ ^ 2 * ‖density ξ‖) ∧
    ‖c‖ + (∫ ξ, japaneseBracket ξ ^ 2 * ‖density ξ‖) ≤ _ ∧ _
  have heq : q = Complex.ofRealLI ∘ graphSourceExtend t₀ χ u a := by
    funext x
    change (↑(c + graphSourceExtend t₀ χ u a x - c) : ℂ) = ↑(graphSourceExtend t₀ χ u a x)
    rw [add_sub_cancel_left]
  have hq : ContDiff ℝ ∞ q := by
    rw [heq]
    exact Complex.ofRealCLM.contDiff.comp (hg.smooth a ha)
  have hqsub : tsupport q ⊆ tsupport χ := by
    apply closure_minimal _ isClosed_closure
    intro x hx
    by_contra h
    exact hx (by simp only [heq, Function.comp_apply, Complex.ofRealLI_apply,
      image_eq_zero_of_notMem_tsupport (fun h' ↦ h (tsupport_graphSourceExtend_subset _ _ _ _ h')),
      Complex.ofReal_zero])
  have hjet (n : ℕ) (hn : (n : WithTop ℕ) ≤ 100) (x : Space) :
      ‖iteratedFDeriv ℝ n q x‖ ≤ A n := by
    have hgs : ContDiff ℝ ∞ (graphSourceExtend t₀ χ u a) := hg.smooth a ha
    rw [heq, Complex.ofRealLI.norm_iteratedFDeriv_comp_left hgs.contDiffAt (by simp)]
    have h := hb n hn a ha x
    change ‖iteratedFDeriv ℝ n (graphSourceExtend t₀ χ u a) x‖ ≤ _ at h
    simpa only [one_pow, mul_one] using h
  obtain ⟨hi, hmoment⟩ := integrable_japaneseBracket_pow_norm_fourier_of_tsupport_subset 2
    hq hc hqsub hB
    (fun x ↦ (by simpa only [norm_iteratedFDeriv_zero] using hjet 0 (by decide) x : ‖q x‖ ≤ A 0).trans
      (le_max_left _ _))
    (fun x ↦ (hjet 4 (by decide) x).trans (le_max_right _ _))
  have hqc : HasCompactSupport q := hc.of_isClosed_subset isClosed_closure hqsub
  let Q := hqc.toSchwartzMap hq
  have hinv : 𝓕⁻ density = q := by
    change 𝓕⁻ (𝓕 (Q : Space → ℂ)) = (Q : Space → ℂ)
    rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
  refine ⟨hi, add_le_add_right hmoment _, fun x ↦ ?_⟩
  rw [hinv]
  change (graphAdjointExtend t₀ χ c f (a, x) : ℂ) =
    (c : ℂ) + (↑(graphAdjointExtend t₀ χ c f (a, x) - c) : ℂ)
  rw [Complex.ofReal_sub]
  ring

/-- The all-space graph drift, with zero exterior value. -/
@[expose] noncomputable def graphAdjointExtendedDrift {r R : ℝ} (t₀ : ℝ)
    (hr : 0 < r) (hrR : r < R) (ψ : ST → ℝ) (i : Fin 3) : ST → ℝ :=
  graphAdjointExtend t₀ (graphSourceCutoff hr hrR) 0 (graphTrialDrift ψ i)

/-- The all-space spatial matrix, with identity exterior value. -/
@[expose] noncomputable def graphAdjointExtendedMatrix {r R : ℝ} (t₀ : ℝ)
    (hr : 0 < r) (hrR : r < R) (ψ : ST → ℝ) (i j : Fin 3) : ST → ℝ :=
  graphAdjointExtend t₀ (graphSourceCutoff hr hrR) (if i = j then 1 else 0)
    (graphTrialSpatialMatrix ψ i j)

/-- The all-space zeroth-order remainder, with zero exterior value. -/
@[expose] noncomputable def graphAdjointExtendedPotential {r R : ℝ} (t₀ : ℝ)
    (hr : 0 < r) (hrR : r < R) (p : ℕ) (ψ V : ST → ℝ) (H P : ℝ → ℝ) : ST → ℝ :=
  graphAdjointExtend t₀ (graphSourceCutoff hr hrR) 0 (graphTrialPotential p ψ V H P)

/-- The exact identity interpolation carries a local ellipticity constant to all
space, capped at the ellipticity constant of the identity. -/
theorem graph_adjoint_extended_matrix_elliptic {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {ψ : ST → ℝ} {ell : ℝ}
    (hlocal : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, ∀ η : Fin 3 → ℝ,
      ell * (∑ i, η i ^ 2) ≤ ∑ i, ∑ j, graphTrialSpatialMatrix ψ i j z * (η i * η j))
    {z : ST} (ha : t₀ < z.1) (η : Fin 3 → ℝ) :
    min ell 1 * (∑ i, η i ^ 2) ≤
      ∑ i, ∑ j, graphAdjointExtendedMatrix t₀ hr hrR ψ i j z * (η i * η j) := by
  let χ := graphSourceCutoff hr hrR
  let δ (i j : Fin 3) : ℝ := if i = j then 1 else 0
  let S := ∑ i, η i ^ 2
  let Q := ∑ i, ∑ j, graphTrialSpatialMatrix ψ i j z * (η i * η j)
  have hspec := graph_source_cutoff_spec hr hrR
  have hχ : χ z.2 ∈ Icc 0 1 := hspec.2.2.2.1 _
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ sq_nonneg (η i)
  have hId : (∑ i, ∑ j, δ i j * (η i * η j)) = S := by
    simp [δ, S, ite_mul, pow_two]
  have hconv (i j : Fin 3) :
      graphAdjointExtendedMatrix t₀ hr hrR ψ i j z =
      (1 - χ z.2) * δ i j + χ z.2 * graphTrialSpatialMatrix ψ i j z := by
    change δ i j + (if t₀ < z.1 then χ z.2 * (graphTrialSpatialMatrix ψ i j z - δ i j)
      else 0) = _
    rw [ite_eq_left ha]
    ring
  simp only [hconv, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hId]
  change min ell 1 * S ≤ (1 - χ z.2) * S + χ z.2 * Q
  have hbase : min ell 1 * S ≤ S := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_right ell 1) hS
  by_cases hx : z.2 ∈ ball (0 : Space) R
  · have hmin : min ell 1 * S ≤ Q :=
      (mul_le_mul_of_nonneg_right (min_le_left ell 1) hS).trans (hlocal z ⟨ha, hx⟩ η)
    calc
      _ = (1 - χ z.2) * (min ell 1 * S) + χ z.2 * (min ell 1 * S) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hbase (sub_nonneg.mpr hχ.2))
        (mul_le_mul_of_nonneg_left hmin hχ.1)
  · rw [show χ z.2 = 0 from image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hspec.2.2.1 h)),
      sub_zero, one_mul, zero_mul, add_zero]
    exact hbase

/-- The extended spatial matrix retains the symmetry of the normalized graph matrix. -/
theorem graph_adjoint_extended_matrix_symm {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (ψ : ST → ℝ) (i j : Fin 3) (z : ST) :
    graphAdjointExtendedMatrix t₀ hr hrR ψ i j z = graphAdjointExtendedMatrix t₀ hr hrR ψ j i z := by
  have he (y : ST) : graphTrialSpatialMatrix ψ i j y = graphTrialSpatialMatrix ψ j i y := by
    simp only [graphTrialSpatialMatrix, graphScalarSpatial]
    rw [mul_comm (graphTrialDrift ψ i y), graph_principal_coefficient_comm ψ y i.succ j.succ]
  simp only [graphAdjointExtendedMatrix, graphAdjointExtend, graphSourceExtend, he, eq_comm (a := i)]

private theorem scalar_transport_congr_at {B B' : Fin 3 → ScalarCoordinates 3 → ℝ}
    {f f' : ScalarCoordinates 3 → ℝ} {x : ScalarCoordinates 3}
    (hb : ∀ i, B i =ᶠ[𝓝 x] B' i) (hf : f =ᶠ[𝓝 x] f') :
    scalarTransport B f x = scalarTransport B' f' x := by
  have he (i : Fin 3) : B i * f =ᶠ[𝓝 x] B' i * f' := (hb i).mul hf
  simp only [scalarTransport, scalarSkewDirection, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Pi.mul_apply, hf.fderiv_eq, (hb _).eq_of_nhds, (he _).fderiv_eq]

private theorem scalar_shift_congr_on {U : Set (ScalarCoordinates 3)} (hU : IsOpen U)
    {B B' : Fin 3 → ScalarCoordinates 3 → ℝ}
    {g g' : Fin 3 → Fin 3 → ScalarCoordinates 3 → ℝ}
    {V V' : ScalarCoordinates 3 → ℝ} (c : ℝ) (f : ScalarCoordinates 3 → ℝ)
    (hb : ∀ i, EqOn (B i) (B' i) U) (hg : ∀ i j, EqOn (g i j) (g' i j) U)
    (hv : EqOn V V' U) {x : ScalarCoordinates 3} (hx : x ∈ U) :
    scalarShiftedOperator B g V c f x = scalarShiftedOperator B' g' V' c f x := by
  have hloc (i : Fin 3) : B i =ᶠ[𝓝 x] B' i := Filter.mem_of_superset (hU.mem_nhds hx) (hb i)
  have hinner : scalarTransport B f + c • f =ᶠ[𝓝 x] scalarTransport B' f + c • f := by
    filter_upwards [hU.mem_nhds hx] with y hy
    simp only [Pi.add_apply, scalar_transport_congr_at
      (fun i ↦ Filter.mem_of_superset (hU.mem_nhds hy) (hb i)) (Filter.EventuallyEq.rfl (f := f))]
  have houter := scalar_transport_congr_at hloc hinner
  have hdiv (i : Fin 3) :
      (∑ j : Fin 3, g i j * fun y ↦ fderiv ℝ f y (scalarSpatialDirection j)) =ᶠ[𝓝 x]
        ∑ j : Fin 3, g' i j * fun y ↦ fderiv ℝ f y (scalarSpatialDirection j) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    simp only [Finset.sum_apply, Pi.mul_apply, hg _ _ hy]
  simp only [scalarShiftedOperator, scalarDivergenceOperator, Pi.add_apply, Pi.smul_apply,
    houter, hinner.eq_of_nhds, Pi.neg_apply, Finset.sum_apply, (hdiv _).fderiv_eq,
    smul_eq_mul, Pi.mul_apply, hv hx]

/-- On the inner open ball the all-space coefficients give the exact shifted
graph trial adjoint, including derivatives of coefficients in the product chart. -/
theorem graph_trial_adjoint_extended_product_chart {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (p : ℕ) (ψ V : ST → ℝ) (H P : ℝ → ℝ) (c : ℝ) (u : ST → ℝ)
    {x : ScalarCoordinates 3}
    (hx : graphTrialProductChart.symm x ∈ Ioi t₀ ×ˢ ball (0 : Space) r) :
    graphTrialAdjoint p ψ V H P c u (graphTrialProductChart.symm x) =
      scalarShiftedOperator
        (fun i ↦ graphAdjointExtendedDrift t₀ hr hrR ψ i ∘ graphTrialProductChart.symm)
        (fun i j ↦ graphAdjointExtendedMatrix t₀ hr hrR ψ i j ∘ graphTrialProductChart.symm)
        (fun y ↦ graphTrialOscillatorPotential p H P (graphTrialProductChart.symm y) +
          graphAdjointExtendedPotential t₀ hr hrR p ψ V H P (graphTrialProductChart.symm y))
        c (u ∘ graphTrialProductChart.symm) x := by
  let F := graphTrialProductChart.symm
  let U := F ⁻¹' (Ioi t₀ ×ˢ ball (0 : Space) r)
  have hU : IsOpen U := (isOpen_Ioi.prod isOpen_ball).preimage F.continuous
  have he {d : ℝ} {f : ST → ℝ} {y : ScalarCoordinates 3} (hy : y ∈ U) :
      graphAdjointExtend t₀ (graphSourceCutoff hr hrR) d f (F y) = f (F y) :=
    graph_adjoint_extend_eq hy.1 ((graph_source_cutoff_spec hr hrR).2.2.2.2 _
      (ball_subset_closedBall hy.2))
  rw [graph_trial_adjoint_product_chart]
  exact scalar_shift_congr_on hU c (u ∘ F)
    (fun _ _ hy ↦ (he hy).symm) (fun _ _ _ hy ↦ (he hy).symm)
    (fun _ hy ↦ congrArg (_ + ·) (he hy).symm) hx

private theorem fourier_moments_eqOn {t₀ c : ℝ} {f g : ST → ℝ}
    (hf : GraphAdjointFourierMoments t₀ c f) (he : EqOn f g (Ioi t₀ ×ˢ univ)) :
    GraphAdjointFourierMoments t₀ c g := by
  obtain ⟨M, hM⟩ := hf.bound
  refine ⟨⟨M, fun a ha ↦ ?_⟩⟩
  have h (x : Space) : f (a, x) = g (a, x) := he ⟨ha, mem_univ x⟩
  simpa only [h] using hM a ha

/-- At each time, the compact Fourier remainder of every time derivative has
a uniform second absolute moment when the local spatial bounds are uniform. -/
theorem graph_adjoint_extend_mixed_fourier {t₀ R : ℝ} {χ : Space → ℝ} {f : ST → ℝ}
    {k m : ℕ} (c : ℝ) (hm : m ≤ k)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ ball 0 R)
    (hf : GraphFixedJets t₀ R (fun _ ↦ 1) 100 k f) :
    GraphAdjointFourierMoments t₀ (if m = 0 then c else 0)
      (graphAdjointTimeJet m (graphAdjointExtend t₀ χ c f)) :=
  fourier_moments_eqOn (graph_adjoint_extend_fourier _ hχ hc hs
    (graph_fixed_time_jet hf hm).spatial) (graph_adjoint_time_jet_extend hm hχ hs hf).symm

/-- The actual graph metric extensions preserve the mixed jet bounds through
three graph time derivatives. The spatial order and the spatial cost can be
chosen independently, giving both the uniform and the scaled estimates. -/
theorem graph_adjoint_extended_metric_jets {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {ψ : ST → ℝ} {ρ : ℝ → ℝ} {N : WithTop ℕ}
    (hρ : ∀ a > t₀, 1 ≤ ρ a) (hN : 0 ≤ N)
    (hψ : GraphFixedJets t₀ R ρ N 4 ψ)
    {w d : ℝ} (hw : 0 < w) (hd : 0 < d)
    (hwlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, w ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    {m : ℕ} (hm : m ≤ 3) :
    (∀ i, GraphAdjointGlobalJets t₀ ρ N (graphAdjointTimeJet m (graphAdjointExtendedDrift t₀ hr hrR ψ i))) ∧
    ∀ i j, GraphAdjointGlobalJets t₀ ρ N
      (graphAdjointTimeJet m (graphAdjointExtendedMatrix t₀ hr hrR ψ i j)) := by
  obtain ⟨hχ, hc, hs, _, _⟩ := graph_source_cutoff_spec hr hrR
  obtain ⟨hB, hb⟩ := graph_trial_metric_fixed_jets (k := 3) hρ hN hψ hw hd hwlo hdlo
  exact ⟨fun i ↦ graph_adjoint_extend_mixed_jets _ hm hρ hχ hc hs (hB i),
    fun i j ↦ graph_adjoint_extend_mixed_jets _ hm hρ hχ hc hs (hb i j)⟩

/-- The actual extended drift and matrix have uniform second Fourier moments
for their compact remainders. This includes the time derivative of the drift.
The only atoms are the diagonal identity entries at time derivative order zero. -/
theorem graph_adjoint_extended_metric_fourier {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {ψ : ST → ℝ} (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) 100 4 ψ)
    {w d : ℝ} (hw : 0 < w) (hd : 0 < d)
    (hwlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, w ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    {m : ℕ} (hm : m ≤ 3) :
    (∀ i, GraphAdjointFourierMoments t₀ 0 (graphAdjointTimeJet m (graphAdjointExtendedDrift t₀ hr hrR ψ i))) ∧
    ∀ i j, GraphAdjointFourierMoments t₀ (if m = 0 then if i = j then 1 else 0 else 0)
      (graphAdjointTimeJet m (graphAdjointExtendedMatrix t₀ hr hrR ψ i j)) := by
  obtain ⟨hχ, hc, hs, _, _⟩ := graph_source_cutoff_spec hr hrR
  obtain ⟨hB, hb⟩ :=
    graph_trial_metric_fixed_jets (k := 3) (fun _ _ ↦ le_rfl) (by decide) hψ hw hd hwlo hdlo
  refine ⟨fun i ↦ ?_, fun i j ↦ graph_adjoint_extend_mixed_fourier _ hm hχ hc hs (hb i j)⟩
  simpa only [ite_self, graphAdjointExtendedDrift] using graph_adjoint_extend_mixed_fourier 0 hm hχ hc hs (hB i)

private theorem graph_adjoint_scale_ge_one {t₀ : ℝ} {H : ℝ → ℝ}
    (hH : ∀ a > t₀, 0 < H a ∧ H a ≤ 1) (a : ℝ) (ha : a > t₀) :
    1 ≤ H a ^ (-(1 / 2) : ℝ) := by
  rw [← Real.rpow_zero (H a)]
  exact Real.rpow_le_rpow_of_exponent_ge (hH a ha).1 (hH a ha).2 (by norm_num)

/-- The actual extended multiplication remainder has bounded low spatial jets,
the full scaled spatial jets, and a uniform second absolute Fourier moment.
The rapidly oscillating spatially constant potential stays separate. -/
theorem graph_adjoint_extended_potential_bounds {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (p : ℕ) {ψ V : ST → ℝ} {H P : ℝ → ℝ}
    (hH : ∀ a > t₀, 0 < H a ∧ H a ≤ 1)
    (hψ₀ : GraphFixedJets t₀ R (fun _ ↦ 1) 100 3 ψ)
    (hψ : GraphFixedJets t₀ R (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤ 3 ψ)
    {w d : ℝ} (hw : 0 < w) (hd : 0 < d)
    (hwlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, w ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    {C : ℝ} (hC : 0 ≤ C) (hP : ∀ a > t₀, |P a| ≤ C)
    (hV₀ : GraphSpatialJets t₀ R (fun _ ↦ 1) 100 V)
    (he₀ : GraphSpatialJets t₀ R (fun _ ↦ 1) 100 (fun z ↦ (V z - P z.1) / H z.1 ^ 2))
    (hV : GraphSpatialJets t₀ R (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤ V)
    (he : GraphSpatialJets t₀ R (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤
      (fun z ↦ (V z - P z.1) / H z.1 ^ 2)) :
    let W := graphAdjointExtendedPotential t₀ hr hrR p ψ V H P
    GraphAdjointGlobalJets t₀ (fun _ ↦ 1) 100 W ∧
    GraphAdjointGlobalJets t₀ (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤ W ∧
    GraphAdjointFourierMoments t₀ 0 W := by
  intro W
  obtain ⟨hχ, hc, hs, _, _⟩ := graph_source_cutoff_spec hr hrR
  have hρ := graph_adjoint_scale_ge_one hH
  have h₀ := graph_trial_potential_spatial_jets p (fun _ _ ↦ le_rfl) (by decide)
    hψ₀ hw hd hwlo hdlo hC hP hV₀ he₀
  have h₁ := graph_trial_potential_spatial_jets p hρ le_top hψ hw hd hwlo hdlo hC hP hV he
  obtain ⟨⟨C₀, hb₀⟩, ⟨C₁, hb₁⟩⟩ :=
    graph_trial_potential_spatial_bounds p hH hψ₀ hψ hw hd hwlo hdlo hC hP hV₀ he₀ hV he
  have hW₀ : GraphSpatialJets t₀ R (fun _ ↦ 1) 100 (graphTrialPotential p ψ V H P) := by
    refine ⟨h₀.smooth, ⟨fun n ↦ max 0 (C₀ n), fun n ↦ le_max_left _ _, ?_⟩⟩
    intro n hn a ha x hx
    simpa only [one_pow, mul_one] using
      (hb₀ n (WithTop.coe_le_coe.mp hn) a ha x hx).trans (le_max_right 0 (C₀ n))
  have hW₁ : GraphSpatialJets t₀ R (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤
      (graphTrialPotential p ψ V H P) := by
    refine ⟨h₁.smooth, ⟨fun n ↦ max 0 (C₁ n), fun n ↦ le_max_left _ _, ?_⟩⟩
    intro n _ a ha x hx
    rw [← Real.rpow_mul_natCast (hH a ha).1.le,
      show -(1 / 2 : ℝ) * n = -(n : ℝ) / 2 by ring]
    exact (hb₁ n a ha x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_right 0 (C₁ n)) (Real.rpow_nonneg (hH a ha).1.le _))
  exact ⟨graph_adjoint_extend_spatial_jets 0 (fun _ _ ↦ le_rfl) hχ hc hs hW₀,
    graph_adjoint_extend_spatial_jets 0 hρ hχ hc hs hW₁, graph_adjoint_extend_fourier 0 hχ hc hs hW₀⟩

private theorem contDiffAt_normalized_graph_principal {ψ : ST → ℝ} {z : ST}
    (hψ : ContDiffAt ℝ ∞ ψ z) (hw : 0 < phaseGraphSlope 1 ψ z)
    (hd : 0 < physicalGraphRadicand ψ z) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun y ↦ graphPrincipalCoefficient ψ i j y / physicalGraphMass ψ y ^ 2) z := by
  have hp : ContDiffAt ℝ ∞ (graphPrincipalCoefficient ψ i j) z := by
    have h := contDiffAt_graphWaveJetPrincipal hψ (contDiffAt_const (c := (1 : ℝ))) hw.ne' i j
    have he : graphWaveJetPrincipal ψ (fun _ ↦ 1) i j = graphPrincipalCoefficient ψ i j := by
      funext y
      rw [graph_wave_jet_principal_eq_weight_mul, one_mul]
    rwa [he] at h
  have hm := (contDiffAt_physicalGraphMass_sigma 2 hψ hd hw).1
  have hmpos : 0 < physicalGraphMass ψ z :=
    mul_pos (Real.exp_pos _) (div_pos (Real.sqrt_pos.2 hd) hw)
  exact hp.div (hm.pow 2) (pow_ne_zero _ hmpos.ne')

/-- The all-space drift and matrix are jointly smooth on the open time tail. -/
theorem contDiffOn_graph_adjoint_extended_metric {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {ψ : ST → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi t₀ ×ˢ ball (0 : Space) R))
    (hw : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, 0 < phaseGraphSlope 1 ψ z)
    (hd : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, 0 < physicalGraphRadicand ψ z) :
    (∀ i, ContDiffOn ℝ ∞ (graphAdjointExtendedDrift t₀ hr hrR ψ i) (Ioi t₀ ×ˢ univ)) ∧
    ∀ i j, ContDiffOn ℝ ∞ (graphAdjointExtendedMatrix t₀ hr hrR ψ i j) (Ioi t₀ ×ˢ univ) := by
  obtain ⟨hχ, _, hs, _, _⟩ := graph_source_cutoff_spec hr hrR
  have hnorm {z : ST} (hz : z ∈ Ioi t₀ ×ˢ ball (0 : Space) R) (i j : Fin 4) :=
    contDiffAt_normalized_graph_principal (hψ.contDiffAt ((isOpen_Ioi.prod isOpen_ball).mem_nhds hz))
      (hw z hz) (hd z hz) i j
  refine ⟨fun i ↦ contDiffOn_graphAdjointExtend 0 hχ hs (fun z hz ↦ (hnorm hz i.succ 0).contDiffWithinAt),
    fun i j ↦ contDiffOn_graphAdjointExtend _ hχ hs (fun z hz ↦ ?_)⟩
  exact (((hnorm hz i.succ 0).mul (hnorm hz j.succ 0)).add
    (hnorm hz i.succ j.succ).neg).contDiffWithinAt

private theorem contDiffAt_graph_adjoint_transport {ψ u : ST → ℝ} {z : ST}
    (hB : ∀ i, ContDiffAt ℝ ∞ (graphTrialDrift ψ i) z) (hu : ContDiffAt ℝ ∞ u z) :
    ContDiffAt ℝ ∞ (graphTrialTransport ψ u) z := by
  let E := graphTrialProductChart
  let q := E z
  let b (i : Fin 3) := graphTrialDrift ψ i ∘ E.symm
  let v := u ∘ E.symm
  have he : E.symm q = z := E.symm_apply_apply z
  have hchart {f : ST → ℝ} (hf : ContDiffAt ℝ ∞ f z) :
      ContDiffAt ℝ ∞ (f ∘ E.symm) q := by
    rw [← he] at hf
    exact hf.comp q E.symm.contDiff.contDiffAt
  have hv : ContDiffAt ℝ ∞ v q := hchart hu
  have hb (i : Fin 3) : ContDiffAt ℝ ∞ (b i) q := hchart (hB i)
  have hderiv {f : ScalarCoordinates 3 → ℝ} (hf : ContDiffAt ℝ ∞ f q)
      (d : ScalarCoordinates 3) : ContDiffAt ℝ ∞ (fun y ↦ fderiv ℝ f y d) q :=
    (hf.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hskew (i : Fin 3) : ContDiffAt ℝ ∞ (scalarSkewDirection (scalarSpatialDirection i) (b i) v) q := by
    exact (((hb i).mul (hderiv hv _)).add (hderiv ((hb i).mul hv) _)).const_smul (1 / 2 : ℝ)
  have hsum : ContDiffAt ℝ ∞ (∑ i, scalarSkewDirection (scalarSpatialDirection i) (b i) v) q := by
    rw [show (∑ i, scalarSkewDirection (scalarSpatialDirection i) (b i) v) =
      (fun y ↦ ∑ i, scalarSkewDirection (scalarSpatialDirection i) (b i) v y) from
      funext fun y ↦ Finset.sum_apply y _ _]
    exact ContDiffAt.sum (s := Finset.univ) (fun i _ ↦ hskew i)
  have ht : ContDiffAt ℝ ∞ (scalarTransport b v) q :=
    (hderiv hv (1, 0)).add hsum
  exact ht.comp z E.contDiff.contDiffAt

/-- For smooth time profiles, the extended multiplication remainder is jointly
smooth on the open time tail. Its quantitative estimates require only spatial jets. -/
theorem contDiffOn_graph_adjoint_extended_potential {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (p : ℕ) {ψ V : ST → ℝ} {H P : ℝ → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi t₀ ×ˢ ball (0 : Space) R))
    (hV : ContDiffOn ℝ ∞ V (Ioi t₀ ×ˢ ball (0 : Space) R))
    (hH : ContDiffOn ℝ ∞ H (Ioi t₀)) (hP : ContDiffOn ℝ ∞ P (Ioi t₀))
    (hHne : ∀ a > t₀, H a ≠ 0)
    (hw : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, 0 < phaseGraphSlope 1 ψ z)
    (hd : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, 0 < physicalGraphRadicand ψ z) :
    ContDiffOn ℝ ∞ (graphAdjointExtendedPotential t₀ hr hrR p ψ V H P) (Ioi t₀ ×ˢ univ) := by
  obtain ⟨hχ, _, hs, _, _⟩ := graph_source_cutoff_spec hr hrR
  apply contDiffOn_graphAdjointExtend 0 hχ hs
  let Ω := Ioi t₀ ×ˢ ball (0 : Space) R
  have hΩ : IsOpen Ω := isOpen_Ioi.prod isOpen_ball
  intro z hz
  have hψz := hψ.contDiffAt (hΩ.mem_nhds hz)
  let J (y : ST) := Real.exp (-4 * (y.1 + ψ y)) * (1 + fderiv ℝ ψ y (1, 0))
  have hJpos {y : ST} (hy : y ∈ Ω) : 0 < J y := by
    have hslope : 0 < 1 + fderiv ℝ ψ y (1, 0) := by
      simpa only [phaseGraphSlope, one_mul, spacetimeBasisPartial, spacetimeBasisDirection_zero] using hw y hy
    exact mul_pos (Real.exp_pos _) hslope
  have hJ : ContDiffAt ℝ ∞ J z :=
    ((contDiffAt_const.mul (contDiffAt_fst.add hψz)).exp).mul
      (contDiffAt_const.add ((hψz.fderiv_right (by simp)).clm_apply contDiffAt_const))
  have hmass := (contDiffAt_physicalGraphMass_sigma p hψz (hd z hz) (hw z hz)).1
  have hmasspos : 0 < physicalGraphMass ψ z :=
    mul_pos (Real.exp_pos _) (div_pos (Real.sqrt_pos.2 (hd z hz)) (hw z hz))
  have hWloc : graphTrialFullWeight ψ =ᶠ[𝓝 z]
      fun y ↦ (physicalGraphMass ψ y * Real.sqrt (J y))⁻¹ := by
    filter_upwards [hΩ.mem_nhds hz] with y hy
    have hslope : 0 < 1 + fderiv ℝ ψ y (1, 0) := by
      simpa only [phaseGraphSlope, one_mul, spacetimeBasisPartial, spacetimeBasisDirection_zero] using hw y hy
    rw [graphTrialFullWeight,
      abs_det_fderiv_physicalGraphMap ((hψ.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)) hslope]
  have hW := ((hmass.mul (hJ.sqrt (hJpos hz).ne')).inv
    (mul_pos hmasspos (Real.sqrt_pos.2 (hJpos hz))).ne').congr_of_eventuallyEq hWloc
  have hWne : graphTrialFullWeight ψ z ≠ 0 := by
    rw [hWloc.eq_of_nhds]
    exact inv_ne_zero (mul_pos hmasspos (Real.sqrt_pos.2 (hJpos hz))).ne'
  have hgeom := (contDiffAt_graphWaveJetZero hψz hW (hw z hz).ne').div
    ((hmass.pow 2).mul hW) (mul_ne_zero (pow_ne_zero _ hmasspos.ne') hWne)
  have hB (i : Fin 3) : ContDiffAt ℝ ∞ (graphTrialDrift ψ i) z :=
    contDiffAt_normalized_graph_principal hψz (hw z hz) (hd z hz) i.succ 0
  have hD {f : ST → ℝ} (hf : ContDiffAt ℝ ∞ f z) :=
    contDiffAt_graph_adjoint_transport hB hf
  have ht : z.1 ∈ Ioi t₀ := hz.1
  have hHz := (hH.contDiffAt (isOpen_Ioi.mem_nhds ht)).comp z contDiffAt_fst
  have hPz := (hP.contDiffAt (isOpen_Ioi.mem_nhds ht)).comp z contDiffAt_fst
  have hpow := (contDiffAt_const (c := (p : ℝ))).mul (((hV.contDiffAt (hΩ.mem_nhds hz)).pow (p - 1)).sub
    (hPz.pow (p - 1)) |>.div (hHz.pow 2) (pow_ne_zero _ (hHne _ ht)))
  have hformula : graphTrialPotential p ψ V H P = fun y ↦
      graphWaveJetZero ψ (graphTrialFullWeight ψ) y /
        graphCorrectionDenominator ψ (graphTrialFullWeight ψ) y -
      graphTrialTransport ψ (graphTrialTransport ψ (fun _ ↦ 1)) y +
      (p : ℝ) * ((V y ^ (p - 1) - P y.1 ^ (p - 1)) / H y.1 ^ 2) := by
    funext y
    rw [graph_trial_potential_eq, graph_trial_power_difference_factor]
  rw [hformula]
  exact ((hgeom.sub (hD (hD contDiffAt_const))).add hpow).contDiffWithinAt

end NLW
