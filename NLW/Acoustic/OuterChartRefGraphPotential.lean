module

public import NLW.Acoustic.OuterChartRefUnlift
import all NLW.Acoustic.OuterChartRefUnlift
import all NLW.Acoustic.OuterChartRefControl
import all NLW.Acoustic.OuterFlatCauchyCoefficient
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The potential along the graphs

Section 4.4 and Section 6.3. The derivative of a potential along the evolution of the graphs is
minus the speed of the graph times half its velocity. Hence the derivatives of the potential on the
graphs are bounded by those on the initial graph and those of the speed and the velocity.
-/

public section

open Set Multiset
open scoped BigOperators ContDiff Topology

namespace NLW

variable {ε K B : ℝ} {O : OuterProfile} {F : OuterFrame} {g w : OuterChartPoint → ℝ} {n : ℕ}

/-- The evolution derivative of a potential on the graphs. -/
theorem outerChartRef_graph_time (hO : O.Smooth) (hg : ContDiff ℝ ∞ g) {z : OuterChartPoint}
    (h : OuterProfile.radialVelocity g (O.graphPoint ε z) = O.speed F ε z + w z) :
    outerChartTime (fun z ↦ g (O.graphPoint ε z)) z = -(1 / 2) * (O.d ε z * (O.speed F ε z + w z)) := by
  rw [(letters_on_graph (ε := ε) hO hg z).1, ← h]
  change -O.d ε z * outerChartTime g _ = -(1 / 2) * (O.d ε z * (2 * outerChartTime g _))
  ring

/-- The derivatives of a potential on the graphs. The velocity is `R^out + w` near the graphs over
the times in `[s₀, t]` at the slow position and the angles `Y`, the products of the speed of the
graph with it have derivatives at most `K` there, and the spatial derivatives of the potential on
the initial graph are at most `B`. -/
theorem outerChartRef_potential_tame (hO : O.Smooth) (hg : ContDiff ℝ ∞ g) (hw : ContDiff ℝ ∞ w)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) {s₀ t : ℝ} (hst : s₀ ≤ t) (ht : t ≤ s₀ + 2) {Y : InwardTraceParameters}
    (hv : ∀ τ ∈ Icc s₀ t, ∀ᶠ z in 𝓝 ((τ, Y) : OuterChartPoint),
      OuterProfile.radialVelocity g (O.graphPoint ε z) = O.speed F ε z + w z)
    (hK : ∀ τ ∈ Icc s₀ t, IsTameAt n ε 1 K (fun z ↦ O.d ε z * (O.speed F ε z + w z)) (τ, Y))
    (hB : ∀ u : List BootLetter, u.length ≤ n → |outerChartWord (outerChartLetter ε) (u.map some)
      (fun z ↦ g (O.graphPoint ε z)) (s₀, Y)| ≤ B) (hB₀ : 0 ≤ B) :
    IsTameAt n ε 1 (B + K) (fun z ↦ g (O.graphPoint ε z)) (t, Y) := by
  have hgp : ContDiff ℝ ∞ (O.graphPoint ε) := OuterProfile.contDiff_graphPoint hO.Q
  let f : OuterChartPoint → ℝ := fun z ↦ g (O.graphPoint ε z)
  have hf : ContDiff ℝ ∞ f := hg.comp hgp
  let m : OuterChartPoint → ℝ := fun z ↦ O.d ε z * (O.speed F ε z + w z)
  have hm : ContDiff ℝ ∞ m := (OuterProfile.Smooth.d hO).mul ((OuterProfile.Smooth.speed hO).add hw)
  have hK₀ : 0 ≤ K := (hK s₀ ⟨le_rfl, hst⟩).nonneg
  -- Words of the evolution derivative.
  have htime (τ : ℝ) (hτ : τ ∈ Icc s₀ t) (u : List (Option BootLetter)) (hu : u.length ≤ n) :
      |outerChartWord (outerChartLetter ε) u (outerChartTime f) (τ, Y)| ≤ 1 / 2 * K := by
    have h₁ : outerChartTime f =ᶠ[𝓝 ((τ, Y) : OuterChartPoint)] fun z ↦ -(1 / 2) * m z :=
      (hv τ hτ).mono fun z hz ↦ outerChartRef_graph_time hO hg hz
    rw [(outerChartRef_word_congr h₁ u).self_of_nhds, outerChartWord_const_mul _ hm, abs_mul, abs_neg,
      abs_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left (hK τ hτ u hu).1 (by norm_num)
  have key (u : List (Option BootLetter)) (hu : u.length ≤ n) :
      |outerChartWord (outerChartLetter ε) u f (t, Y)| ≤ B + K := by
    by_cases hn : none ∈ u
    · -- One evolution letter.
      have h₁ : u.Perm (u.erase none ++ [none]) :=
        (List.perm_cons_erase hn).trans (List.perm_append_singleton none _).symm
      have h₂ : (u.erase none).length ≤ n := (List.length_erase_le).trans hu
      rw [outerChartWord_perm hf h₁, outerChartWord_append]
      have h₃ : outerChartWord (outerChartLetter ε) [none] f = fun z ↦ ε ^ 2 * outerChartTime f z := by
        funext z
        change fderiv ℝ f z (ε ^ 2, 0) = ε ^ 2 * fderiv ℝ f z (1, 0)
        have h₄ : ((ε ^ 2, 0) : OuterChartPoint) = ε ^ 2 • ((1, 0) : OuterChartPoint) :=
          Prod.ext (mul_one _).symm (smul_zero _).symm
        rw [h₄, map_smul, smul_eq_mul]
      rw [h₃, outerChartWord_const_mul _ (contDiff_outerChartTime hf), abs_mul, abs_of_nonneg (sq_nonneg ε)]
      have h₅ := htime t ⟨hst, le_rfl⟩ _ h₂
      have h₆ := mul_le_mul (pow_le_one₀ (n := 2) hε.le hε₁) h₅ (abs_nonneg _) zero_le_one
      linarith only [h₆, hK₀, hB₀]
    · -- Only spatial letters.
      obtain ⟨v, rfl⟩ : ∃ v : List BootLetter, u = v.map some := by
        clear hu
        induction u with
        | nil => exact ⟨[], rfl⟩
        | cons l u ih =>
          obtain ⟨v, hv⟩ := ih fun h ↦ hn (List.mem_cons_of_mem _ h)
          rcases l with _ | l
          · exact absurd List.mem_cons_self hn
          · exact ⟨l :: v, by rw [hv]; rfl⟩
      let W := outerChartWord (outerChartLetter ε) (v.map some) f
      have hW : ContDiff ℝ ∞ W := contDiff_outerChartWord hf _
      have hd (τ : ℝ) (hτ : τ ∈ Icc s₀ t) : HasDerivWithinAt (fun τ ↦ W (τ, Y))
          (outerChartWord (outerChartLetter ε) (v.map some) (outerChartTime f) (τ, Y)) (Icc s₀ t) τ := by
        have h₁ := ((hW.differentiable (by simp) (τ, Y)).hasFDerivAt).comp_hasDerivAt τ
          ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ Y))
        have h₂ : outerChartWord (outerChartLetter ε) (v.map some) (outerChartTime f) =
            inwardTraceDirectional (1, 0) W := outerChartWord_directional hf _ _
        rw [h₂]
        exact h₁.hasDerivWithinAt
      have h₁ := norm_image_sub_le_of_norm_deriv_le_segment' hd
        (fun τ hτ ↦ htime τ (Ico_subset_Icc_self hτ) _ hu) t ⟨hst, le_rfl⟩
      have h₂ := hB v (by simpa using hu)
      have h₃ : |W (t, Y)| ≤ |W (s₀, Y)| + ‖W (t, Y) - W (s₀, Y)‖ := by
        have := abs_add_le (W (s₀, Y)) (W (t, Y) - W (s₀, Y))
        rwa [add_sub_cancel] at this
      have h₄ : 1 / 2 * K * (t - s₀) ≤ K := by
        have := mul_le_mul_of_nonneg_left (show t - s₀ ≤ 2 by linarith only [ht]) (show 0 ≤ 1 / 2 * K by positivity)
        linarith only [this]
      exact h₃.trans (add_le_add h₂ (h₁.trans h₄))
  exact fun u hu ↦ ⟨key u hu, fun _ ↦ (key u hu).trans_eq (mul_one _).symm⟩

end NLW
