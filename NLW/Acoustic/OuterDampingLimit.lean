module

public import NLW.Acoustic.OuterDampingCaps
import NLW.Acoustic.BaseFamilyInteriorWords
import NLW.Acoustic.OuterDampingStart
import all NLW.Acoustic.OuterDampingData
import all NLW.Acoustic.OuterDampingPullback
import all NLW.Acoustic.OuterDampingBackground
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Convergence of the damped evolutions as the damping tends to zero

Corollary 6.4, the limit `δ → 0`. The comparison potential, the caps and the backgrounds are the
same for all dampings. The initial arrays converge, since the interior phases do, and the evolutions
converge uniformly on the slab.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "P" => AcousticPhysicalSectionPoint
local notation "X" => OuterTorus × UnitSphere
local notation "L" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "toL2" => shiftedAcousticArrayToL2

local instance instCompactSpaceUnitSphereOuterDampingLimit : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

variable {k : ℕ} {ε α ℓ J a D : ℝ} {Ω : ℝ × ℝ}

/-- The arrays of two graphs with respect to one comparison potential differ by
the array of the difference of the graphs. -/
private theorem dampingArray_sub_array {height U₁ U₂ f : P → ℝ}
    (hh : ContDiff ℝ ∞ height) (h₁ : ContDiff ℝ 2 U₁) (h₂ : ContDiff ℝ 2 U₂) (hf : ContDiff ℝ 2 f)
    (x : P) : dampingArray ε J Ω height U₁ f x - dampingArray ε J Ω height U₂ f x =
      dampingArray ε J Ω height (fun z ↦ U₁ z - U₂ z) 0 x := by
  have hd₁ := (contDiffAt_dampingPotential (ε := ε) (x := x) hh h₁.contDiffAt
    hf.contDiffAt).differentiableAt (by simp)
  have hd₂ := (contDiffAt_dampingPotential (ε := ε) (x := x) hh h₂.contDiffAt
    hf.contDiffAt).differentiableAt (by simp)
  have hpot : dampingPotential ε height (fun z ↦ U₁ z - U₂ z) 0 =
      dampingPotential ε height U₁ f - dampingPotential ε height U₂ f := by
    funext s
    simp only [dampingPotential, Pi.sub_apply, Pi.zero_apply]
    ring
  have hgrad (i : Fin 4) : acousticPhysicalSectionGradient J Ω
      (dampingPotential ε height (fun z ↦ U₁ z - U₂ z) 0) x i =
      acousticPhysicalSectionGradient J Ω (dampingPotential ε height U₁ f) x i -
        acousticPhysicalSectionGradient J Ω (dampingPotential ε height U₂ f) x i := by
    simp only [acousticPhysicalSectionGradient, hpot]
    rw [fderiv_sub hd₁ hd₂]
    rfl
  have hrad : dampingRadial ε height (fun z ↦ U₁ z - U₂ z) 0 x =
      dampingRadial ε height U₁ f x - dampingRadial ε height U₂ f x := by
    have e₁ (z : P) := (h₁.differentiable (by simp) z)
    have e₂ (z : P) := (h₂.differentiable (by simp) z)
    have e₃ (z : P) := (hf.differentiable (by simp) z)
    have q₁ : fderiv ℝ ((fun z ↦ U₁ z - U₂ z) - (0 : P → ℝ)) (height x, x.2) =
        fderiv ℝ (U₁ - f) (height x, x.2) - fderiv ℝ (U₂ - f) (height x, x.2) := by
      have hs : (fun z ↦ U₁ z - U₂ z) - (0 : P → ℝ) = (U₁ - f) - (U₂ - f) := by
        funext z
        simp only [Pi.sub_apply, Pi.zero_apply]
        ring
      rw [hs, fderiv_sub ((e₁ _).sub (e₃ _)) ((e₂ _).sub (e₃ _))]
    simp only [dampingRadial, q₁, sub_apply]
    ring
  rw [dampingArray_eq_readings, dampingArray_eq_readings, dampingArray_eq_readings]
  funext i
  refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ ?_) i) i
  · exact (congrFun hpot x).symm
  · simp only [Pi.sub_apply, Fin.cases_succ, Fin.cases_zero, hgrad, hrad]
    ring
  · simp only [Pi.sub_apply, Fin.cases_succ, hgrad]
    ring

variable {u : OuterDampingUndamped k ε α ℓ J a D Ω} {low high cap cap' η₀ : ℝ} {f : P → ℝ}
  {base : ℝ → P → ℝ} {m r : ℕ}

/-- Corollary 6.4, the limit `δ → 0`: the initial arrays on the caps converge. -/
private theorem DampingCaps.initial_limit (C : DampingCaps u f base cap' η₀ m r)
    (I : OuterDampingInterior u low high cap base) (hk : 2 ≤ k) (hf : ContDiff ℝ ∞ f)
    (hcap' : 0 < cap') (hle : cap' ≤ cap) (i : Fin C.count) :
    Tendsto (fun δ ↦ ‖toL2 (C.initial i δ - C.initial i 0)‖) (𝓝[>] 0) (𝓝 0) := by
  have h0 : (0 : ℝ) ∈ Icc 0 cap' := ⟨le_rfl, hcap'.le⟩
  have hk₂ : (2 : ℕ∞ω) ≤ k := by exact_mod_cast hk
  obtain ⟨K, hK, hwords⟩ := exists_dampingInitial_words (ε := ε) (a := a) (Ω := Ω) J
    u.height_smooth u.height_periodic (C.clamp_smooth i) 0
  obtain ⟨κ₁, κ₂, hκ₁, hκ₂, hκ⟩ := I.exists_start_interval
  have hlim : Tendsto (fun δ ↦ C.initial i δ - C.initial i 0) (𝓝[>] 0) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun τ hτ ↦ ?_
    obtain ⟨δ₀, hδ₀, hclose⟩ := I.close κ₁ κ₂ hκ₁ hκ₂ (τ / (2 * (K + 1))) (by positivity)
    filter_upwards [Ioc_mem_nhdsGT (lt_min hδ₀ hcap')] with δ hδ
    have hδ' : δ ∈ Icc 0 cap' := ⟨hδ.1.le, hδ.2.trans (min_le_right _ _)⟩
    have hb₁ := I.smooth δ ⟨hδ'.1, hδ'.2.trans hle⟩
    have hb₂ := I.smooth 0 ⟨le_rfl, hcap'.le.trans hle⟩
    let w : P → ℝ := fun z ↦ base δ z - base 0 z
    have hw : ContDiff ℝ (0 + 2 : ℕ) w := (hb₁.sub hb₂).of_le (by exact_mod_cast hk)
    have hwp : AcousticPhysicalPeriodic w := fun j x ↦ by
      simp only [w, I.periodic δ ⟨hδ'.1, hδ'.2.trans hle⟩ j x,
        I.periodic 0 ⟨le_rfl, hcap'.le.trans hle⟩ j x]
    obtain ⟨g, hg, -, hgb⟩ := hwords w hw hwp
    have he : C.initial i δ - C.initial i 0 = g [] := by
      ext x : 1
      obtain ⟨θ, y, rfl⟩ := exists_section_lift x
      rw [sub_apply, C.initial_eq i δ hδ', C.initial_eq i 0 h0, hg]
      exact dampingArray_sub_array u.height_smooth (hb₁.of_le hk₂) (hb₂.of_le hk₂)
        (hf.of_le (by simp)) _
    rw [dist_zero_right, he]
    have h := hgb (τ / (2 * (K + 1))) (by positivity) (fun θ y j hj ↦
      hclose δ ⟨hδ.1.le, hδ.2.trans (min_le_min_left _ hle)⟩ θ _ (hκ θ y) y j (by omega)) []
      le_rfl
    refine h.trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith only [hτ, hK]
  have h := ((toL2).continuous.tendsto (0 : C(X, Vec))).comp hlim
  rw [map_zero] at h
  have h' := h.norm
  rw [norm_zero] at h'
  exact h'

/-- Corollary 6.4, the limit `δ → 0`: for a fixed comparison potential the evolutions on the caps
converge to the undamped ones, uniformly on the slab. -/
theorem DampingCaps.words_limit (C : DampingCaps u f base cap' η₀ m r)
    (I : OuterDampingInterior u low high cap base) (hk : 2 ≤ k) (hf : ContDiff ℝ ∞ f)
    (hcap' : 0 < cap') (hle : cap' ≤ cap) (hr : 5 ≤ r) (hm : 6 ≤ m) :
    ∀ τ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∀ i, ∀ t ∈ Icc a D, ∀ x,
      ‖C.words i δ [] t x - C.words i 0 [] t x‖ ≤ τ := by
  have hε := u.eps_pos.ne'
  let F (i : Fin C.count) : P → FiniteAcousticBackground :=
    dampingBackground ε J Ω u.height (C.pole i) (C.clamp i) f
  have hF (i : Fin C.count) : ContDiff ℝ ∞ (F i) := contDiff_dampingBackground_infty hε
    u.height_smooth (fun x ↦ (u.height_rate x).ne) (C.clamp_smooth i) (C.clamp_mem i) hf
  let Q (i : Fin C.count) : Set FiniteAcousticPoint :=
    (fun q : ℝ × X × Vec ↦ ((C.background i q.1 q.2.1, q.2.2) : FiniteAcousticPoint)) ''
      (Icc a D ×ˢ (univ : Set X) ×ˢ closedBall (0 : Vec) (C.tube i))
  have hQ (i : Fin C.count) : IsCompact (Q i) := by
    have hBc : Continuous (C.background i) :=
      (finiteAcousticBackground_regular_of_ambient J _ (F i) (hF i) (C.background_eq i)).1.continuous
    have hBj : Continuous (fun q : ℝ × X ↦ C.background i q.1 q.2) :=
      ContinuousEval.continuous_eval.comp (hBc.prodMap continuous_id)
    refine (isCompact_Icc.prod (isCompact_univ.prod (isCompact_closedBall _ _))).image ?_
    exact (hBj.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd
  have hlim := exists_damping_words_limit (ι := Fin C.count) hε hr (by omega : 5 ≤ m - 1)
    u.radius_large u.start_lt.le (half_pos u.mass_pos) hcap' F hF C.background_eq C.evolution hQ
    (fun i ↦ by
      rintro p ⟨⟨t, x, v⟩, ⟨ht, -, hv⟩, rfl⟩
      exact C.tube_domain i t ht x v (mem_closedBall_zero_iff.mp hv))
    (fun i δ hδ t ht x ↦ ⟨(t, x, C.words i δ [] t x),
      ⟨ht, mem_univ _, mem_closedBall_zero_iff.mpr (C.tube_bound i δ hδ t ht x)⟩, rfl⟩)
    C.word_bound (C.initial_limit I hk hf hcap' hle)
  intro τ hτ
  obtain ⟨δ₀, hδ₀, h⟩ := hlim τ hτ
  exact ⟨δ₀, hδ₀, fun δ hδ i t ht x ↦
    ((C.words i δ [] t - C.words i 0 [] t).norm_coe_le_norm x).trans
      (h δ hδ i t ht [] (by simp only [List.length_nil]; omega)
        (by simp only [List.length_nil]; omega))⟩

end NLW
