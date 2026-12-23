module

public import NLW.Statement
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Smooth extension near a closed truncated cone -/

public section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace NLW

/-- The closed spacetime cone truncated to times between zero and `b`, with
spatial radius `T - t` on the slice at time `t`. -/
@[expose] def closedTruncatedCone (T b : ℝ) : Set (ℝ × Space) :=
  {z | z.1 ∈ Icc 0 b ∧ ‖z.2‖ ≤ T - z.1}

/-- The closed truncated cone is compact. -/
theorem isCompact_closedTruncatedCone (T b : ℝ) : IsCompact (closedTruncatedCone T b) := by
  refine ((isCompact_Icc : IsCompact (Icc (0 : ℝ) b)).prod
    (isCompact_closedBall (0 : Space) T)).of_isClosed_subset ?_ ?_
  · exact (isClosed_Icc.preimage continuous_fst).inter
      (isClosed_le continuous_snd.norm (continuous_const.sub continuous_fst))
  · intro z hz
    refine ⟨hz.1, mem_closedBall_zero_iff.mpr ?_⟩
    exact hz.2.trans (sub_le_self T hz.1.1)

/-- A smooth cutoff supported in an open neighborhood of a compact set, equal
to one on an open neighborhood of the compact set. -/
theorem exists_smooth_cutoff_near_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ U ∧
      ∀ z ∈ K, χ =ᶠ[𝓝 z] fun _ => 1 := by
  obtain ⟨V, hV, hKV, hVU⟩ := normal_exists_closure_subset hK.isClosed hU hKU
  obtain ⟨W, hW, hKW, hWV⟩ := normal_exists_closure_subset hK.isClosed hV hKV
  obtain ⟨f, hfs, hf, hfr⟩ := hV.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨g, hgs, hg, hgr⟩ := isClosed_closure.isOpen_compl.exists_contDiff_support_eq
    (s := (closure W)ᶜ) (n := ⊤)
  have hden (z : E) : 0 < f z + g z := by
    have hfn := (hfr (mem_range_self z)).1
    have hgn := (hgr (mem_range_self z)).1
    by_cases hz : z ∈ V
    · have hfz : f z ≠ 0 := mem_support.mp (hfs ▸ hz)
      exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne hfn hfz.symm) hgn
    · have hgz : g z ≠ 0 := by
        rw [← mem_support, hgs]
        exact fun hz' => hz (hWV hz')
      exact add_pos_of_nonneg_of_pos hfn (lt_of_le_of_ne hgn hgz.symm)
  refine ⟨fun z => f z / (f z + g z), hf.div (hf.add hg) (fun z => (hden z).ne'), ?_, ?_⟩
  · refine (closure_mono ?_).trans hVU
    rw [← hfs]
    intro z hz
    exact mem_support.mpr fun h => mem_support.mp hz (by simp only [h, zero_div])
  · intro z hz
    filter_upwards [hW.mem_nhds (hKW hz)] with y hy
    have hgy : g y = 0 := by
      by_contra h
      have hys := mem_support.mpr h
      rw [hgs] at hys
      exact hys (subset_closure hy)
    rw [hgy, add_zero]
    exact div_self (by simpa only [hgy, add_zero] using (hden y).ne')

/-- A profile smooth on an open neighborhood of the closed truncated cone has
a globally smooth spacetime extension agreeing locally at every cone point. -/
theorem exists_smooth_extension_near_closedTruncatedCone
    {T b : ℝ} {U : Set (ℝ × Space)} (hU : IsOpen U)
    (hcone : closedTruncatedCone T b ⊆ U) {u : ℝ → Space → ℝ}
    (hu : ContDiffOn ℝ ∞ (uncurry u) U) :
    ∃ v : ℝ → Space → ℝ, ContDiff ℝ ∞ (uncurry v) ∧ tsupport (uncurry v) ⊆ U ∧
      ∀ z ∈ closedTruncatedCone T b, uncurry v =ᶠ[𝓝 z] uncurry u := by
  obtain ⟨χ, hχ, hχs, hχone⟩ :=
    exists_smooth_cutoff_near_compact (isCompact_closedTruncatedCone T b) hU hcone
  refine ⟨fun t x => χ (t, x) * u t x, ?_, tsupport_mul_subset_left.trans hχs, ?_⟩
  · refine contDiff_iff_contDiffAt.mpr fun z => ?_
    by_cases hz : z ∈ U
    · exact hχ.contDiffAt.mul (hu.contDiffAt (hU.mem_nhds hz))
    · have hneigh : (tsupport χ)ᶜ ∈ 𝓝 z :=
        (isClosed_tsupport χ).isOpen_compl.mem_nhds fun hz' => hz (hχs hz')
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hneigh] with y hy
      change χ y * u y.1 y.2 = 0
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  · intro z hz
    filter_upwards [hχone z hz] with y hy
    change χ y * u y.1 y.2 = u y.1 y.2
    rw [show χ y = 1 from hy, one_mul]

/-- Local equality in spacetime preserves the value, the first two time derivatives,
and the spatial Laplacian at the base point. -/
theorem wave_derivatives_eq_of_eventuallyEq {u v : ℝ → Space → ℝ} {t : ℝ} {x : Space}
    (h : uncurry v =ᶠ[𝓝 (t, x)] uncurry u) :
    v t x = u t x ∧
      deriv (fun s => v s x) t = deriv (fun s => u s x) t ∧
      deriv (fun s => deriv (fun r => v r x) s) t =
        deriv (fun s => deriv (fun r => u r x) s) t ∧
      Laplacian.laplacian (v t) x = Laplacian.laplacian (u t) x := by
  have ht : (fun s => v s x) =ᶠ[𝓝 t] fun s => u s x :=
    h.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt
  have hx : v t =ᶠ[𝓝 x] u t :=
    h.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
  exact ⟨mem_of_mem_nhds h, ht.deriv_eq, ht.deriv.deriv_eq,
    mem_of_mem_nhds (InnerProductSpace.laplacian_congr_nhds hx)⟩

/-- The defocusing wave equation transfers at any point of local spacetime agreement. -/
theorem wave_eq_of_eventuallyEq {u v : ℝ → Space → ℝ} {t : ℝ} {x : Space} {p : ℕ}
    (h : uncurry v =ᶠ[𝓝 (t, x)] uncurry u)
    (hu : deriv (fun s => deriv (fun r => u r x) s) t -
      Laplacian.laplacian (u t) x + u t x ^ p = 0) :
    deriv (fun s => deriv (fun r => v r x) s) t -
      Laplacian.laplacian (v t) x + v t x ^ p = 0 := by
  obtain ⟨hv, _, hvtt, hvlap⟩ := wave_derivatives_eq_of_eventuallyEq h
  rwa [hv, hvtt, hvlap]

end NLW
