module

public import NLW.Acoustic.SeedTaperError
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The layer potential as a function of the null height

Section 4.2: the tapered potential of the layer is given on the graphs `κ = B`. Since the graphs are
strictly decreasing in the radius, it defines a function of the null height, extended by zero where
no graph of the interval passes. If the potential also vanishes outside a compact interval of radii
inside the interval, this function is smooth in the null height, the chart position and the angles.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

/-- The function `h` of the radius, read at the height `κ = B r`, and zero if
the height is not attained. -/
@[expose] def seedTaperLift (lo hi : ℝ) (B h : ℝ → ℝ) (κ : ℝ) : ℝ := by
  classical
  exact if hx : ∃ r ∈ Ioo lo hi, B r = κ then h hx.choose else 0

section Line

variable {lo hi : ℝ} {B B' h h' : ℝ → ℝ} {κ r : ℝ}

theorem seedTaperLift_eq (hB : InjOn B (Ioo lo hi)) (hr : r ∈ Ioo lo hi) :
    seedTaperLift lo hi B h (B r) = h r := by
  have hx : ∃ s ∈ Ioo lo hi, B s = B r := ⟨r, hr, rfl⟩
  rw [seedTaperLift, dite_eq_left hx]
  exact congrArg h (hB hx.choose_spec.1 hr hx.choose_spec.2)

theorem seedTaperLift_eq_zero (h0 : ∀ r ∈ Ioo lo hi, B r = κ → h r = 0) :
    seedTaperLift lo hi B h κ = 0 := by
  rw [seedTaperLift]
  split_ifs with hx
  · exact h0 _ hx.choose_spec.1 hx.choose_spec.2
  · rfl

theorem seedTaperLift_congr (hB : EqOn B B' (Ioo lo hi)) (hh : EqOn h h' (Ioo lo hi))
    (hinj : InjOn B (Ioo lo hi)) (κ : ℝ) :
    seedTaperLift lo hi B h κ = seedTaperLift lo hi B' h' κ := by
  have hinj' : InjOn B' (Ioo lo hi) := hinj.congr hB
  by_cases hx : ∃ r ∈ Ioo lo hi, B r = κ
  · obtain ⟨r, hr, rfl⟩ := hx
    rw [seedTaperLift_eq hinj hr, hB hr, seedTaperLift_eq hinj' hr, hh hr]
  · rw [seedTaperLift_eq_zero fun r hr he ↦ absurd ⟨r, hr, he⟩ hx,
      seedTaperLift_eq_zero fun r hr he ↦ absurd ⟨r, hr, (hB hr).trans he⟩ hx]

end Line

/-- A local inverse of the graph map. -/
theorem exists_seedTaperGraphMap_inverse {B : Lift → ℝ} {q : Lift} (hB : ContDiffAt ℝ ∞ B q)
    (hd : fderiv ℝ B q ((1, 0), 0) ≠ 0) :
    ∃ H : Lift → Lift, ContDiffAt ℝ ∞ H (seedTaperGraphMap B q) ∧
      H (seedTaperGraphMap B q) = q ∧
      ∀ᶠ p in 𝓝 (seedTaperGraphMap B q), seedTaperGraphMap B (H p) = p := by
  let D := fderiv ℝ B q
  let c := D ((1, 0), 0)
  let F := ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ)
  let S := ContinuousLinearMap.snd ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ)
  let a := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let b := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let T : Lift →L[ℝ] Lift := (((0 : Lift →L[ℝ] ℝ).prod (b.comp F)).prod S)
  let L₁ : Lift →L[ℝ] Lift := (D.prod (b.comp F)).prod S
  let L₂ : Lift →L[ℝ] Lift := ((c⁻¹ • (a.comp F - D.comp T)).prod (b.comp F)).prod S
  have hD (d : Lift) : D d = d.1.1 * c + D (T d) := by
    have h1 : d = d.1.1 • (((1, 0), 0) : Lift) + T d := by
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · change d.1.1 = d.1.1 * 1 + 0
        ring
      · change d.1.2 = d.1.1 • (0 : ℝ × ℝ) + d.1.2
        rw [smul_zero, zero_add]
      · change d.2 = d.1.1 • (0 : ℝ × ℝ) + d.2
        rw [smul_zero, zero_add]
    conv_lhs => rw [h1]
    rw [map_add, map_smul, smul_eq_mul]
  have h₁₂ : Function.LeftInverse L₂ L₁ := fun d ↦ by
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    change c⁻¹ * (D d - D (T d)) = d.1.1
    rw [hD d, add_sub_cancel_right, mul_comm d.1.1, inv_mul_cancel_left₀ hd]
  have h₂₁ : Function.RightInverse L₂ L₁ := fun d ↦ by
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    change D (L₂ d) = d.1.1
    rw [hD (L₂ d)]
    change c⁻¹ * (d.1.1 - D (T d)) * c + D (T d) = d.1.1
    rw [mul_right_comm, inv_mul_cancel₀ hd, one_mul, sub_add_cancel]
  let L : Lift ≃L[ℝ] Lift := ContinuousLinearEquiv.ofContinuousLinearMap L₁ L₂
    (ContinuousLinearMap.ext h₂₁) (ContinuousLinearMap.ext h₁₂)
  have hΦ : ContDiffAt ℝ ∞ (seedTaperGraphMap B) q := by
    unfold seedTaperGraphMap
    exact (hB.prodMk (contDiffAt_fst.snd)).prodMk contDiffAt_snd
  have hL : HasFDerivAt (seedTaperGraphMap B) (L : Lift →L[ℝ] Lift) q :=
    hasFDerivAt_seedTaperGraphMap (hB.differentiableAt (by simp))
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  exact ⟨hΦ.localInverse hL hn, hΦ.to_localInverse hL hn, hΦ.localInverse_apply_image hL hn,
    (hΦ.hasStrictFDerivAt hL hn).eventually_right_inverse⟩

namespace SeedTaperAtlas

variable {ι K : Type*} (A : SeedTaperAtlas ι K)

/-- The function of the null height whose restriction to the graphs is `S`. -/
@[expose] def chartLift (B S : K → Lift → ℝ) (k : K) (p : Lift) : ℝ :=
  seedTaperLift (A.lo k) A.hi (fun r ↦ B k ((r, p.1.2), p.2)) (fun r ↦ S k ((r, p.1.2), p.2)) p.1.1

variable {A} {B S : K → Lift → ℝ}

theorem line_mem {k : K} {p : Lift} (hp : p.1.2 ∈ A.disk k) {r : ℝ} (hr : r ∈ Ioo (A.lo k) A.hi) :
    (((r, p.1.2), p.2) : Lift) ∈ A.dom k := ⟨⟨hr, hp⟩, mem_univ _⟩

/-- The graphs are strictly decreasing in the radius. -/
theorem strictAntiOn_line (hB : SeedTaperReg A.toSeedTaperWindow B)
    (hneg : ∀ k, ∀ q ∈ A.dom k, seedTaperDir seedTaperNull B k q < 0) {k : K} {p : Lift}
    (hp : p.1.2 ∈ A.disk k) :
    StrictAntiOn (fun r ↦ B k ((r, p.1.2), p.2)) (Ioo (A.lo k) A.hi) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (hB.continuousOn_line (q := ((A.start k, p.1.2), p.2)) (line_mem hp (A.start_mem k)))
    fun r hr ↦ ?_
  rw [interior_Ioo] at hr
  have h1 : HasDerivAt (fun s : ℝ ↦ (((s, p.1.2), p.2) : Lift)) ((1, 0), 0) r :=
    ((hasDerivAt_id' r).prodMk (hasDerivAt_const _ _)).prodMk (hasDerivAt_const _ _)
  have h2 := (hB.differentiableAt (line_mem hp hr)).hasFDerivAt.comp_hasDerivAt r h1
  exact h2.deriv.trans_lt (hneg k _ (line_mem hp hr))

/-- The restriction to the graphs. -/
theorem chartLift_graph (hB : SeedTaperReg A.toSeedTaperWindow B)
    (hneg : ∀ k, ∀ q ∈ A.dom k, seedTaperDir seedTaperNull B k q < 0) {k : K} {q : Lift}
    (hq : q ∈ A.dom k) : A.chartLift B S k (seedTaperGraphMap (B k) q) = S k q :=
  seedTaperLift_eq (h := fun r ↦ S k ((r, q.1.2), q.2)) (strictAntiOn_line hB hneg hq.1.2).injOn
    hq.1.1

/-- If `S` vanishes outside a compact interval of radii, the function of the
null height is smooth everywhere, and it vanishes locally at the heights which
are not attained at radii in this interval. -/
theorem contDiffAt_chartLift (hB : SeedTaperReg A.toSeedTaperWindow B)
    (hneg : ∀ k, ∀ q ∈ A.dom k, seedTaperDir seedTaperNull B k q < 0)
    (hS : SeedTaperReg A.toSeedTaperWindow S) {k : K} {r₀ r₂ : ℝ} (h₀ : A.lo k < r₀)
    (h₂ : r₂ < A.hi) (hzero : ∀ q ∈ A.dom k, q.1.1 ∉ Icc r₀ r₂ → S k q = 0) {p : Lift}
    (hp : p.1.2 ∈ A.disk k) :
    ContDiffAt ℝ ∞ (A.chartLift B S k) p ∧
      ((∀ r ∈ Icc r₀ r₂, B k ((r, p.1.2), p.2) ≠ p.1.1) →
        A.chartLift B S k =ᶠ[𝓝 p] fun _ ↦ 0) := by
  have hdisk : ∀ᶠ p' : Lift in 𝓝 p, p'.1.2 ∈ A.disk k :=
    (continuous_fst.snd).continuousAt.eventually ((A.disk_open k).mem_nhds hp)
  have hfar : (∀ r ∈ Icc r₀ r₂, B k ((r, p.1.2), p.2) ≠ p.1.1) →
      A.chartLift B S k =ᶠ[𝓝 p] fun _ ↦ 0 := by
    intro hne
    have hev : ∀ᶠ p' : Lift in 𝓝 p, ∀ r ∈ Icc r₀ r₂, B k ((r, p'.1.2), p'.2) ≠ p'.1.1 := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually
        (P := fun (p' : Lift) (r : ℝ) ↦ B k ((r, p'.1.2), p'.2) ≠ p'.1.1) fun r hr ↦ ?_
      have hr' : r ∈ Ioo (A.lo k) A.hi := ⟨h₀.trans_le hr.1, hr.2.trans_lt h₂⟩
      have hc : ContinuousAt (fun z : Lift × ℝ ↦ B k ((z.2, z.1.1.2), z.1.2) - z.1.1.1) (p, r) :=
        ((hB.contDiffAt (line_mem hp hr')).continuousAt.comp
          (f := fun z : Lift × ℝ ↦ (((z.2, z.1.1.2), z.1.2) : Lift)) (x := (p, r))
            (by fun_prop)).sub (by fun_prop)
      filter_upwards [hc.eventually_ne (sub_ne_zero.mpr (hne r hr))] with z hz
      exact sub_ne_zero.mp hz
    filter_upwards [hev, hdisk] with p' hp' hd'
    refine seedTaperLift_eq_zero fun r hr he ↦ hzero _ (line_mem hd' hr) fun hr' ↦ hp' r hr' he
  refine ⟨?_, hfar⟩
  by_cases hx : ∃ r ∈ Ioo (A.lo k) A.hi, B k ((r, p.1.2), p.2) = p.1.1
  · obtain ⟨r, hr, he⟩ := hx
    have hq := line_mem (A := A) hp hr
    have hpq : seedTaperGraphMap (B k) ((r, p.1.2), p.2) = p := by
      refine Prod.ext (Prod.ext he rfl) rfl
    obtain ⟨H, hH, hHq, hinv⟩ := exists_seedTaperGraphMap_inverse (hB.contDiffAt hq)
      (hneg k _ hq).ne
    rw [hpq] at hH hHq hinv
    have hnear : ∀ᶠ p' in 𝓝 p, H p' ∈ A.dom k :=
      hH.continuousAt.eventually ((A.isOpen_dom k).mem_nhds (by rw [hHq]; exact hq))
    have h1 : A.chartLift B S k =ᶠ[𝓝 p] S k ∘ H := by
      filter_upwards [hnear, hinv] with p' h3 h4
      have h5 := chartLift_graph (S := S) hB hneg h3
      rw [h4] at h5
      exact h5
    have h2 : ContDiffAt ℝ ∞ (S k) (H p) := by
      rw [hHq]
      exact hS.contDiffAt hq
    exact (h2.comp p hH).congr_of_eventuallyEq h1
  · exact contDiffAt_const.congr_of_eventuallyEq (hfar fun r hr he ↦
      hx ⟨r, ⟨h₀.trans_le hr.1, hr.2.trans_lt h₂⟩, he⟩)

end SeedTaperAtlas

end NLW
