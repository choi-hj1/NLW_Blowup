module

public import NLW.Acoustic.OuterFlatCauchyInverse

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact solution from the unknowns on the graphs

Section 4.4, (4.19): a solution `(w₁, p₁)` of the difference system for which `p₁` is the scaled
gradient of the recovered potential difference gives an exact solution of the flat equation near the
graphs, where `d_B > 0`, `|w₁| ≤ 1 / 2` and the profile residual of the outgoing potential is given.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

variable {O : OuterProfile} {F : OuterFrame} {ε L : ℝ}

/-- Section 4.4, (4.19): the exact solution from the unknowns. Over the open set `U₁` of evolution
variables and slow positions, where `d_B > 0`, `g` is a potential difference with `∂ₛ g = -d_B w₁ /
2`. Over the smaller open set `U` the difference system holds, `p₁` is the scaled gradient of `g`,
and `|w₁| ≤ 1 / 2`. Then there is an exact solution `G` over `U`, smooth near the graphs over `U₁`,
whose differences to the outgoing velocity and potential on the graphs are `w₁` and `g`. -/
theorem exists_outerChartExact (hε : ε ≠ 0) (hO : O.Smooth) (hQ : OuterChartPeriodic O.Q)
    (hU : ∀ z, O.speed F ε z ≠ 0) {U₁ U : Set (ℝ × (ℝ × ℝ))} (hU₁ : IsOpen U₁) (hUo : IsOpen U)
    (hUU : U ⊆ U₁) (hord : ∀ y, OrdConnected {t | (t, y) ∈ U₁})
    (hd : ∀ z, outerChartSlowPoint z ∈ U₁ → 0 < O.d ε z) {W₀ : Set OuterChartPoint}
    {Gout : OuterChartPoint → ℝ} (hW₀ : IsOpen W₀) (hGout : ContDiffOn ℝ ∞ Gout W₀)
    (hmem : ∀ z, outerChartSlowPoint z ∈ U₁ → O.graphPoint ε z ∈ W₀)
    (hturn : ∀ z, outerChartSlowPoint z ∈ U₁ → ∀ k,
      Gout (O.graphPoint ε z + outerChartTurn k) = Gout (O.graphPoint ε z))
    (htrace : ∀ z, outerChartSlowPoint z ∈ U₁ →
      OuterProfile.radialVelocity Gout (O.graphPoint ε z) = O.speed F ε z)
    (hout : ∀ z, outerChartSlowPoint z ∈ U →
      OuterProfile.flatResidual F ε L Gout (O.graphPoint ε z) = ε ^ 2 * O.e z)
    {w g : OuterChartPoint → ℝ} {p : Fin 2 → OuterChartPoint → ℝ}
    (hUw : ∀ z, O.speed F ε z + w z ≠ 0) (hg : ContDiff ℝ ∞ g) (hgp : OuterChartPeriodic g)
    (hgt : ∀ z, outerChartSlowPoint z ∈ U₁ → outerChartTime g z = -(O.d ε z * w z) / 2)
    (hp : ∀ z, outerChartSlowPoint z ∈ U → ∀ v, p v z = outerDir (F.Y ε v) g z / ε)
    (hclose : ∀ z, outerChartSlowPoint z ∈ U → |w z| ≤ 1 / 2)
    (hsol : (O.system F ε w p).Solves ε (fun j v ↦ outerCoeff (F.Y ε v) j)
      (outerChartSlowPoint ⁻¹' U)) :
    ∃ (G : OuterChartPoint → ℝ) (W : Set OuterChartPoint), OuterChartExact O F ε L U W G ∧
      ∀ z, outerChartSlowPoint z ∈ U₁ → O.graphPoint ε z ∈ W ∧
        w z = O.graphDifference ε (OuterProfile.radialVelocity G)
          (OuterProfile.radialVelocity Gout) z ∧ O.graphDifference ε G Gout z = g z := by
  classical
  obtain ⟨hW, Ψ, hΨ, hinv⟩ := O.exists_graph_inverse (ε := ε) hO hU₁ hord hd
  set S := outerChartSlowPoint ⁻¹' U₁ with hS
  set W := O.graphPoint ε '' S with hWd
  have hSo : IsOpen S := hU₁.preimage contDiff_outerChartSlowPoint.continuous
  have hP := OuterProfile.contDiff_graphPoint (ε := ε) hO.Q
  have hWW : W ⊆ W₀ := by
    rintro _ ⟨z, hz, rfl⟩
    exact hmem z hz
  let G : OuterChartPoint → ℝ := fun q ↦ if q ∈ W then Gout q + g (Ψ q) else 0
  have hGe {q : OuterChartPoint} (hq : q ∈ W) : G q = Gout q + g (Ψ q) := ite_eq_left hq
  have hgΨ : ContDiffOn ℝ ∞ (fun q ↦ g (Ψ q)) W := hg.comp_contDiffOn hΨ
  have hGs : ContDiffOn ℝ ∞ G W := ((hGout.mono hWW).add hgΨ).congr fun q hq ↦ hGe hq
  have hdiff (z : OuterChartPoint) (hz : z ∈ S) : O.graphDifference ε G Gout z = g z := by
    unfold OuterProfile.graphDifference
    rw [hGe ⟨z, hz, rfl⟩, hinv z hz, add_sub_cancel_left]
  -- The velocity difference.
  have hvel (z : OuterChartPoint) (hz : z ∈ S) : w z = O.graphDifference ε
      (OuterProfile.radialVelocity G) (OuterProfile.radialVelocity Gout) z := by
    have hq : O.graphPoint ε z ∈ W := ⟨z, hz, rfl⟩
    have h₁ : HasFDerivAt Gout (fderiv ℝ Gout (O.graphPoint ε z)) (O.graphPoint ε z) :=
      ((hGout.contDiffAt (hW₀.mem_nhds (hWW hq))).differentiableAt (by simp)).hasFDerivAt
    have h₂ : HasFDerivAt (fun q ↦ g (Ψ q)) (fderiv ℝ (fun q ↦ g (Ψ q)) (O.graphPoint ε z))
        (O.graphPoint ε z) :=
      ((hgΨ.contDiffAt (hW.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    have h₃ : fderiv ℝ G (O.graphPoint ε z) = fderiv ℝ Gout (O.graphPoint ε z) +
        fderiv ℝ (fun q ↦ g (Ψ q)) (O.graphPoint ε z) := by
      refine ((h₁.add h₂).congr_of_eventuallyEq ?_).fderiv
      filter_upwards [hW.mem_nhds hq] with q hq using hGe hq
    -- The chain rule in the evolution variable.
    have h₄ : HasDerivAt (fun t ↦ g (t, z.2))
        (fderiv ℝ (fun q ↦ g (Ψ q)) (O.graphPoint ε z) (-O.d ε z, 0)) z.1 := by
      have k₁ : HasDerivAt (fun t ↦ O.graphPoint ε (t, z.2)) (-O.d ε z, 0) z.1 :=
        (OuterProfile.time_height hO.Q z).prodMk (hasDerivAt_const z.1 z.2)
      refine (h₂.comp_hasDerivAt z.1 k₁).congr_of_eventuallyEq ?_
      have k₂ : ContinuousAt (fun t : ℝ ↦ ((t, z.2) : OuterChartPoint)) z.1 := by fun_prop
      filter_upwards [k₂.eventually_mem (hSo.mem_nhds hz)] with t ht
      exact congrArg g (hinv (t, z.2) ht).symm
    have h₅ := (hasDerivAt_outerChartTime hg z).unique h₄
    have hv : ((-O.d ε z, 0) : OuterChartPoint) = (-O.d ε z) • ((1 : ℝ), (0 : InwardTraceParameters)) := by
      simp
    rw [hgt z hz, hv, map_smul, smul_eq_mul] at h₅
    have hdz := (hd z hz).ne'
    have h₆ : w z = 2 * fderiv ℝ (fun q ↦ g (Ψ q)) (O.graphPoint ε z) (1, 0) := by
      refine mul_left_cancel₀ hdz ?_
      linear_combination -2 * h₅
    unfold OuterProfile.graphDifference OuterProfile.radialVelocity
    rw [h₃, h₆, add_apply]
    ring
  have hsub : outerChartSlowPoint ⁻¹' U ⊆ S := preimage_mono hUU
  have hUp : IsOpen (outerChartSlowPoint ⁻¹' U) := hUo.preimage contDiff_outerChartSlowPoint.continuous
  refine ⟨G, W, ⟨hW, hGs, ?_, fun z hz ↦ ⟨z, hsub hz, rfl⟩, fun z hz ↦ ?_, fun z hz ↦ ?_⟩,
    fun z hz ↦ ⟨⟨z, hz, rfl⟩, hvel z hz, hdiff z hz⟩⟩
  · -- Periodicity.
    refine outerChartPeriodic_iff_turn.mpr fun q k ↦ ?_
    by_cases hq : q ∈ W
    · obtain ⟨z, hz, rfl⟩ := hq
      have hz' : z + outerChartTurn k ∈ S := by
        change outerChartSlowPoint (z + outerChartTurn k) ∈ U₁
        rwa [outerChartSlowPoint_turn]
      have e : O.graphPoint ε z + outerChartTurn k = O.graphPoint ε (z + outerChartTurn k) :=
        (OuterProfile.graphPoint_turn hQ z k).symm
      rw [hGe ⟨z, hz, rfl⟩, hinv z hz, ← hturn z hz k, e, hGe ⟨_, hz', rfl⟩, hinv _ hz',
        outerChartPeriodic_iff_turn.mp hgp]
    · have hq' : q + outerChartTurn k ∉ W := by
        rintro ⟨z, hz, he⟩
        refine hq ⟨z - outerChartTurn k, ?_, ?_⟩
        · change outerChartSlowPoint (z - outerChartTurn k) ∈ U₁
          have := outerChartSlowPoint_turn (z - outerChartTurn k) k
          rw [sub_add_cancel] at this
          rwa [← this]
        · have h₁ := OuterProfile.graphPoint_turn (ε := ε) hQ (z - outerChartTurn k) k
          rw [sub_add_cancel, he] at h₁
          exact (add_right_cancel h₁).symm
      rw [show G q = 0 from ite_eq_right hq, show G (q + outerChartTurn k) = 0 from ite_eq_right hq']
  · -- The flat equation.
    refine OuterProfile.flatResidual_eq_zero_of_solves (p := p) hε hO hU hW hGs (hGout.mono hWW) hUw
      hUp (fun z hz ↦ ⟨z, hsub hz, rfl⟩) (fun z hz ↦ htrace z (hUU hz))
      (fun z hz ↦ hvel z (hsub hz)) (fun z hz v ↦ ?_) hz (hd z (hUU hz)).ne' (hout z hz) ?_
    · rw [hp z hz v]
      have e : O.graphDifference ε G Gout =ᶠ[𝓝 z] g := by
        filter_upwards [hSo.mem_nhds (hsub hz)] with q hq using hdiff q hq
      unfold outerDir inwardTraceDirectional
      rw [e.fderiv_eq]
    · exact ⟨fun q hq ↦ hsol.velocity q (by rw [mem_singleton_iff.mp hq]; exact hz),
        fun q hq ↦ hsol.gradient q (by rw [mem_singleton_iff.mp hq]; exact hz)⟩
  · have h₁ := hvel z (hsub hz)
    unfold OuterProfile.graphDifference at h₁
    rw [htrace z (hUU hz)] at h₁
    rw [← h₁]
    exact hclose z hz

end NLW
