module

public import NLW.Acoustic.OuterChartDataLocal
public import NLW.Acoustic.OuterChartDataPeriodic

import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The unknowns of the difference system for an exact flat solution

Section 4.4, (4.19): an exact solution of the flat equation is given near the graph over an open
region of the evolution variable and the slow position, for example over shrinking disks. The
differences `w₁ = R - R^out` and `p₁ = ∇_ω (G - G^out)` are extended to the whole chart by a cutoff,
equal to one near a given closed part of the region. There they are the differences themselves.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff Manifold

/-- Periodicity in terms of full turns. -/
theorem outerChartPeriodic_iff_turn {f : OuterChartPoint → ℝ} :
    OuterChartPeriodic f ↔ ∀ (z : OuterChartPoint) k, f (z + outerChartTurn k) = f z := by
  have h₀ (t : ℝ) (y : ℝ × ℝ) (a b : ℝ) : ((t, y, a, b) : OuterChartPoint) + outerChartTurn 0 =
      (t, (y, (a + 2 * Real.pi, b))) := by simp [outerChartTurn]
  have h₁ (t : ℝ) (y : ℝ × ℝ) (a b : ℝ) : ((t, y, a, b) : OuterChartPoint) + outerChartTurn 1 =
      (t, (y, (a, b + 2 * Real.pi))) := by simp [outerChartTurn]
  constructor
  · rintro h ⟨t, y, a, b⟩ k
    fin_cases k
    · exact (congrArg f (h₀ t y a b)).trans (h.first t y b a)
    · exact (congrArg f (h₁ t y a b)).trans (h.second t y a b)
  · intro h
    exact ⟨fun t y b a ↦ (congrArg f (h₀ t y a b)).symm.trans (h (t, y, a, b) 0),
      fun t y a b ↦ (congrArg f (h₁ t y a b)).symm.trans (h (t, y, a, b) 1)⟩

/-- The evolution variable and the slow position of a chart point. -/
@[expose] def outerChartSlowPoint (z : OuterChartPoint) : ℝ × (ℝ × ℝ) := (z.1, z.2.1)

theorem outerChartSlowPoint_turn (z : OuterChartPoint) (k : Fin 2) :
    outerChartSlowPoint (z + outerChartTurn k) = outerChartSlowPoint z :=
  Prod.ext (add_zero z.1) (add_zero z.2.1)

theorem contDiff_outerChartSlowPoint : ContDiff ℝ ∞ outerChartSlowPoint :=
  contDiff_fst.prodMk contDiff_snd.fst

/-- An exact solution of the flat equation near the graph of the profile `O` over the region `U` of
evolution variables and slow positions. The function `G` is smooth on the open set `W` which
contains the graph, and its velocity is within `1 / 2` of the outgoing velocity. This is weaker than
the bootstrap assumption of the paper. -/
structure OuterChartExact (O : OuterProfile) (F : OuterFrame) (ε L : ℝ) (U : Set (ℝ × (ℝ × ℝ)))
    (W : Set OuterChartPoint) (G : OuterChartPoint → ℝ) : Prop where
  isOpen : IsOpen W
  smooth : ContDiffOn ℝ ∞ G W
  periodic : OuterChartPeriodic G
  mem : ∀ z, outerChartSlowPoint z ∈ U → O.graphPoint ε z ∈ W
  flat : ∀ z, outerChartSlowPoint z ∈ U →
    OuterProfile.flatResidual F ε L G (O.graphPoint ε z) = 0
  close : ∀ z, outerChartSlowPoint z ∈ U →
    |OuterProfile.radialVelocity G (O.graphPoint ε z) - O.speed F ε z| ≤ 1 / 2

theorem OuterProfile.graphPoint_turn {O : OuterProfile} {ε : ℝ} (hQ : OuterChartPeriodic O.Q)
    (z : OuterChartPoint) (k : Fin 2) :
    O.graphPoint ε (z + outerChartTurn k) = O.graphPoint ε z + outerChartTurn k := by
  have h₁ : (z + outerChartTurn k).1 = z.1 := add_zero _
  refine Prod.ext ?_ rfl
  change 1 - (z + outerChartTurn k).1 + ε ^ 2 * O.Q (z + outerChartTurn k) =
    1 - z.1 + ε ^ 2 * O.Q z + 0
  rw [outerChartPeriodic_iff_turn.mp hQ, h₁, add_zero]

/-- A smooth cutoff which vanishes near the complement of an open set and is
one on an open neighbourhood of a closed subset. -/
theorem exists_outerChartCutoff {U K : Set (ℝ × (ℝ × ℝ))} (hU : IsOpen U) (hK : IsClosed K)
    (hKU : K ⊆ U) : ∃ (φ : ℝ × (ℝ × ℝ) → ℝ) (V : Set (ℝ × (ℝ × ℝ))), ContDiff ℝ ∞ φ ∧
      (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∉ U, φ =ᶠ[𝓝 x] fun _ ↦ 0) ∧ IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
      ∀ x ∈ V, φ x = 1 := by
  obtain ⟨φ, h₀, h₁, h₂⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℝ × (ℝ × ℝ))
    (n := (⊤ : ℕ∞)) hU.isClosed_compl hK (disjoint_compl_left_iff_subset.mpr hKU)
  obtain ⟨V, hV, hKV, hV₁⟩ := mem_nhdsSet_iff_exists.mp h₁
  refine ⟨φ, V ∩ U, φ.contMDiff.contDiff, h₂, fun x hx ↦ ?_, hV.inter hU,
    subset_inter hKV hKU, inter_subset_right, fun x hx ↦ hV₁ hx.1⟩
  exact eventually_nhdsSet_iff_forall.mp h₀ x hx

/-- The product of a cutoff in the slow variables and a function which is
smooth over the region is smooth on the whole chart. -/
private theorem contDiff_cutoff {U : Set (ℝ × (ℝ × ℝ))} {φ : ℝ × (ℝ × ℝ) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (h₀ : ∀ x ∉ U, φ =ᶠ[𝓝 x] fun _ ↦ 0) {f : OuterChartPoint → ℝ}
    (hf : ∀ z, outerChartSlowPoint z ∈ U → ContDiffAt ℝ ∞ f z) :
    ContDiff ℝ ∞ fun z ↦ φ (outerChartSlowPoint z) * f z := by
  refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
  by_cases hz : outerChartSlowPoint z ∈ U
  · exact (hφ.comp contDiff_outerChartSlowPoint).contDiffAt.mul (hf z hz)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [contDiff_outerChartSlowPoint.continuous.continuousAt.eventually (h₀ _ hz)]
      with q hq
    rw [hq, zero_mul]

private theorem periodic_cutoff {U : Set (ℝ × (ℝ × ℝ))} {φ : ℝ × (ℝ × ℝ) → ℝ}
    (h₀ : ∀ x ∉ U, φ =ᶠ[𝓝 x] fun _ ↦ 0) {f : OuterChartPoint → ℝ}
    (hf : ∀ z, outerChartSlowPoint z ∈ U → ∀ k, f (z + outerChartTurn k) = f z) :
    OuterChartPeriodic fun z ↦ φ (outerChartSlowPoint z) * f z := by
  refine outerChartPeriodic_iff_turn.mpr fun z k ↦ ?_
  rw [outerChartSlowPoint_turn]
  by_cases hz : outerChartSlowPoint z ∈ U
  · rw [hf z hz k]
  · rw [(h₀ _ hz).eq_of_nhds, zero_mul, zero_mul]

/-- Section 4.4, (4.19). From an exact flat solution near the graph over the open region `U` and a
closed set `K ⊆ U` one obtains smooth periodic unknowns on the whole chart. Over an open set `V`
with `K ⊆ V ⊆ U` they are `R - R^out` and `∇_ω (G - G^out)` on the graph and solve the difference
system. -/
theorem OuterChartExact.exists_unknowns {O : OuterProfile} {F : OuterFrame} {ε L : ℝ}
    {U K : Set (ℝ × (ℝ × ℝ))} {W W₀ : Set OuterChartPoint} {G Gout : OuterChartPoint → ℝ}
    (E : OuterChartExact O F ε L U W G) (hε : ε ≠ 0) (hO : O.Smooth)
    (hQ : OuterChartPeriodic O.Q) (hS : OuterChartPeriodic (O.speed F ε))
    (h34 : ∀ z, 3 / 4 ≤ O.speed F ε z) (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (hW₀ : IsOpen W₀) (hGout : ContDiffOn ℝ ∞ Gout W₀)
    (hmem : ∀ z, outerChartSlowPoint z ∈ U → O.graphPoint ε z ∈ W₀)
    (hturn : ∀ z, outerChartSlowPoint z ∈ U → ∀ k,
      Gout (O.graphPoint ε z + outerChartTurn k) = Gout (O.graphPoint ε z))
    (htrace : ∀ z, outerChartSlowPoint z ∈ U →
      OuterProfile.radialVelocity Gout (O.graphPoint ε z) = O.speed F ε z)
    (hout : ∀ z, outerChartSlowPoint z ∈ U →
      OuterProfile.flatResidual F ε L Gout (O.graphPoint ε z) = ε ^ 2 * O.e z) :
    ∃ (w : OuterChartPoint → ℝ) (p : Fin 2 → OuterChartPoint → ℝ) (V : Set (ℝ × (ℝ × ℝ))),
      ContDiff ℝ ∞ w ∧ OuterChartPeriodic w ∧ (∀ v, ContDiff ℝ ∞ (p v)) ∧
      (∀ v, OuterChartPeriodic (p v)) ∧ (∀ z, O.speed F ε z + w z ≠ 0) ∧
      IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
      (∀ z, outerChartSlowPoint z ∈ V → w z = O.graphDifference ε
        (OuterProfile.radialVelocity G) (OuterProfile.radialVelocity Gout) z ∧
        ∀ v, p v z = outerDir (F.Y ε v) (O.graphDifference ε G Gout) z / ε) ∧
      (O.system F ε w p).Solves ε (fun j v ↦ outerCoeff (F.Y ε v) j)
        (outerChartSlowPoint ⁻¹' V) := by
  obtain ⟨φ, V, hφ, hφ₁, h₀, hV, hKV, hVU, h₁⟩ := exists_outerChartCutoff hU hK hKU
  have hP := OuterProfile.contDiff_graphPoint (ε := ε) hO.Q
  have hR : ContDiffOn ℝ ∞ (OuterProfile.radialVelocity G) W :=
    contDiffOn_const.mul ((E.smooth.fderiv_of_isOpen E.isOpen (by simp)).clm_apply
      contDiffOn_const)
  have hRp (z : OuterChartPoint) (k) : OuterProfile.radialVelocity G (z + outerChartTurn k) =
      OuterProfile.radialVelocity G z :=
    congrArg (2 * ·) (outerChartPeriodic_iff_turn.mp (E.periodic.directional (1, 0)) z k)
  let f : OuterChartPoint → ℝ := fun z ↦
    OuterProfile.radialVelocity G (O.graphPoint ε z) - O.speed F ε z
  have hf (z) (hz : outerChartSlowPoint z ∈ U) : ContDiffAt ℝ ∞ f z :=
    (ContDiffAt.comp (g := OuterProfile.radialVelocity G) z
      (hR.contDiffAt (E.isOpen.mem_nhds (E.mem z hz))) hP.contDiffAt).sub
        (OuterProfile.Smooth.speed (F := F) (ε := ε) hO).contDiffAt
  have hH (z) (hz : outerChartSlowPoint z ∈ U) :
      ContDiffAt ℝ ∞ (O.graphDifference ε G Gout) z :=
    ((E.smooth.contDiffAt (E.isOpen.mem_nhds (E.mem z hz))).comp z hP.contDiffAt).sub
      ((hGout.contDiffAt (hW₀.mem_nhds (hmem z hz))).comp z hP.contDiffAt)
  let H : OuterChartPoint → ℝ := fun z ↦
    φ (outerChartSlowPoint z) * O.graphDifference ε G Gout z
  have hHs : ContDiff ℝ ∞ H := contDiff_cutoff hφ h₀ hH
  have hHp : OuterChartPeriodic H := periodic_cutoff h₀ fun z hz k ↦ by
    unfold OuterProfile.graphDifference
    rw [OuterProfile.graphPoint_turn hQ, hturn z hz, outerChartPeriodic_iff_turn.mp E.periodic]
  have hVo : IsOpen (outerChartSlowPoint ⁻¹' V) :=
    hV.preimage contDiff_outerChartSlowPoint.continuous
  have hw (z) (hz : outerChartSlowPoint z ∈ V) : φ (outerChartSlowPoint z) * f z =
      O.graphDifference ε (OuterProfile.radialVelocity G) (OuterProfile.radialVelocity Gout) z := by
    rw [h₁ _ hz, one_mul, OuterProfile.graphDifference, htrace z (hVU hz)]
  have hp (z) (hz : outerChartSlowPoint z ∈ V) (v : Fin 2) : outerDir (F.Y ε v) H z / ε =
      outerDir (F.Y ε v) (O.graphDifference ε G Gout) z / ε := by
    have e : H =ᶠ[𝓝 z] O.graphDifference ε G Gout := by
      filter_upwards [hVo.mem_nhds hz] with q hq
      change φ (outerChartSlowPoint q) * _ = _
      rw [h₁ _ hq, one_mul]
    unfold outerDir inwardTraceDirectional
    rw [e.fderiv_eq]
  have hUw (z) : O.speed F ε z + φ (outerChartSlowPoint z) * f z ≠ 0 := by
    have hb : -(1 / 2) ≤ φ (outerChartSlowPoint z) * f z := by
      by_cases hz : outerChartSlowPoint z ∈ U
      · have h₂ : |φ (outerChartSlowPoint z) * f z| ≤ 1 * (1 / 2) := by
          rw [abs_mul, abs_of_nonneg (hφ₁ _).1]
          exact mul_le_mul (hφ₁ _).2 (E.close z hz) (abs_nonneg _) zero_le_one
        linarith [(abs_le.mp h₂).1]
      · rw [(h₀ _ hz).eq_of_nhds, zero_mul]
        norm_num
    exact (by linarith [h34 z] : (0 : ℝ) < _).ne'
  refine ⟨fun z ↦ φ (outerChartSlowPoint z) * f z, fun v z ↦ outerDir (F.Y ε v) H z / ε, V,
    contDiff_cutoff hφ h₀ hf, periodic_cutoff h₀ fun z hz k ↦ ?_,
    fun v ↦ (contDiff_outerDir hHs _).div_const ε, fun v ↦ ?_, hUw, hV, hKV, hVU,
    fun z hz ↦ ⟨hw z hz, hp z hz⟩, ?_⟩
  · change OuterProfile.radialVelocity G _ - O.speed F ε _ = _
    rw [OuterProfile.graphPoint_turn hQ, hRp, outerChartPeriodic_iff_turn.mp hS]
  · exact (hHp.directional (0, F.Y ε v)).map₂ (outerChartPeriodic_const (0 : ℝ))
      fun u _ ↦ u / ε
  · exact OuterProfile.solves_of_local hε hO
      (fun z ↦ ((by norm_num : (0 : ℝ) < 3 / 4).trans_le (h34 z)).ne')
      (E.isOpen.inter hW₀) (E.smooth.mono inter_subset_left) (hGout.mono inter_subset_right) hUw
      hVo (fun z hz ↦ ⟨E.mem z (hVU hz), hmem z (hVU hz)⟩) (fun z hz ↦ htrace z (hVU hz))
      hw hp (fun z hz ↦ E.flat z (hVU hz)) fun z hz ↦ hout z (hVU hz)

end NLW
