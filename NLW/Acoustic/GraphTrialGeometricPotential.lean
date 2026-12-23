module

public import NLW.Acoustic.GraphTrialPotentialJets
import all NLW.Acoustic.GraphTrialPotential
import all NLW.Acoustic.GraphTrialPotentialJets
import all NLW.Scalar.WeylCompactLimit
import all NLW.Acoustic.GraphTrialClockPullback

/-! # The geometric potential of the realized trial

The slow graph calculation retains two derivatives of reserve after forming
the geometric multiplication coefficient. The fast profile is added only
after restricting to spatial slices.
-/

public section

namespace NLW

open Function Filter Metric Set MeasureTheory
open scoped ContDiff Topology FourierTransform

local notation "ST" => ℝ × Space
local notation "∂ᵢ" => spacetimeBasisPartial

private def GeoGrowth {ι : Type*} (U : Set ST) (ρ : ι → ST → ℝ) (k : ℕ)
    (f : ι → ST → ℝ) : Prop :=
  (∀ i, ContDiffOn ℝ ∞ (f i) U) ∧ ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ i z, z ∈ U →
    ‖iteratedFDeriv ℝ n (f i) z‖ ≤ C * ρ i z ^ (n - k)

section Calculus

variable {ι : Type*} {U : Set ST} {ρ : ι → ST → ℝ} {k : ℕ} {f g : ι → ST → ℝ}

private theorem geo_congr (ho : IsOpen U) (hf : GeoGrowth U ρ k f)
    (he : ∀ i, EqOn (f i) (g i) U) : GeoGrowth U ρ k g := by
  refine ⟨fun i ↦ (hf.1 i).congr (he i).symm, fun n ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := hf.2 n
  refine ⟨C, hC, fun i z hz ↦ ?_⟩
  have he' : f i =ᶠ[𝓝 z] g i := Filter.mem_of_superset (ho.mem_nhds hz) (he i)
  rw [← (Filter.EventuallyEq.iteratedFDeriv ℝ he' n).eq_of_nhds]
  exact hb i z hz

private theorem geo_weaken {j : ℕ} (hj : j ≤ k) (hρ : ∀ i z, z ∈ U → 1 ≤ ρ i z)
    (hf : GeoGrowth U ρ k f) : GeoGrowth U ρ j f := by
  refine ⟨hf.1, fun n ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := hf.2 n
  exact ⟨C, hC, fun i z hz ↦ (hb i z hz).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (hρ i z hz) (by omega)) hC)⟩

private theorem geo_const (hρ : ∀ i z, z ∈ U → 1 ≤ ρ i z) (c : ℝ) :
    GeoGrowth U ρ k (fun _ _ ↦ c) := by
  refine ⟨fun _ ↦ contDiff_const.contDiffOn, fun n ↦ ⟨‖c‖, norm_nonneg _, fun i z hz ↦ ?_⟩⟩
  cases n with
  | zero => simp
  | succ n =>
    rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
    exact mul_nonneg (norm_nonneg _) (pow_nonneg (zero_le_one.trans (hρ i z hz)) _)

private theorem geo_sub (ho : IsOpen U) (hf : GeoGrowth U ρ k f) (hg : GeoGrowth U ρ k g) :
    GeoGrowth U ρ k (fun i z ↦ f i z - g i z) := by
  refine ⟨fun i ↦ (hf.1 i).sub (hg.1 i), fun n ↦ ?_⟩
  obtain ⟨A, hA, ha⟩ := hf.2 n
  obtain ⟨B, hB, hb⟩ := hg.2 n
  refine ⟨A + B, add_nonneg hA hB, fun i z hz ↦ ?_⟩
  change ‖iteratedFDeriv ℝ n (f i - g i) z‖ ≤ _
  rw [iteratedFDeriv_sub_apply (((hf.1 i).contDiffAt (ho.mem_nhds hz)).of_le (by simp))
    (((hg.1 i).contDiffAt (ho.mem_nhds hz)).of_le (by simp)), add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (ha i z hz) (hb i z hz))

private theorem geo_add (ho : IsOpen U) (hρ : ∀ i z, z ∈ U → 1 ≤ ρ i z)
    (hf : GeoGrowth U ρ k f) (hg : GeoGrowth U ρ k g) :
    GeoGrowth U ρ k (fun i z ↦ f i z + g i z) :=
  geo_congr ho (geo_sub ho hf (geo_sub ho (geo_const hρ 0) hg)) (fun i z _ ↦ by ring)

private theorem geo_sum (ho : IsOpen U) (hρ : ∀ i z, z ∈ U → 1 ≤ ρ i z)
    {α : Type*} (s : Finset α) {f : α → ι → ST → ℝ}
    (hf : ∀ j ∈ s, GeoGrowth U ρ k (f j)) : GeoGrowth U ρ k (fun i z ↦ ∑ j ∈ s, f j i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using geo_const (k := k) hρ 0
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact geo_add ho hρ (hf j (Finset.mem_insert_self _ _))
      (ih fun l hl ↦ hf l (Finset.mem_insert_of_mem hl))

private theorem geo_mul (ho : IsOpen U) (hρ : ∀ i z, z ∈ U → 1 ≤ ρ i z)
    (hf : GeoGrowth U ρ k f) (hg : GeoGrowth U ρ k g) :
    GeoGrowth U ρ k (fun i z ↦ f i z * g i z) := by
  choose A hA ha using hf.2
  choose B hB hb using hg.2
  let D (n : ℕ) := ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * A l * B (n - l)
  have hD n : 0 ≤ D n := Finset.sum_nonneg fun l _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA l)) (hB (n - l))
  refine ⟨fun i ↦ (hf.1 i).mul (hg.1 i), fun n ↦ ⟨D n, hD n, fun i z hz ↦ ?_⟩⟩
  have h := norm_iteratedFDerivWithin_mul_le (hf.1 i) (hg.1 i) ho.uniqueDiffOn hz
    (by simp : (n : ℕ∞ω) ≤ ∞)
  simp only [iteratedFDerivWithin_of_isOpen _ ho hz] at h
  refine h.trans ?_
  simp only [D, Finset.sum_mul]
  refine Finset.sum_le_sum fun l hl ↦ ?_
  have hl' : l ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  calc
    _ ≤ (n.choose l : ℝ) * (A l * ρ i z ^ (l - k)) * (B (n - l) * ρ i z ^ (n - l - k)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (ha l i z hz) (Nat.cast_nonneg _)) (hb _ i z hz)
        (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (hA _) (pow_nonneg (zero_le_one.trans (hρ i z hz)) _)))
    _ = (n.choose l : ℝ) * A l * B (n - l) * ρ i z ^ ((l - k) + (n - l - k)) := by
      rw [pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hρ i z hz) (by omega))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA _)) (hB _))

private theorem geo_partial (ho : IsOpen U) (hf : GeoGrowth U ρ (k + 1) f) (j : Fin 4) :
    GeoGrowth U ρ k (fun i ↦ ∂ᵢ j (f i)) := by
  let v := spacetimeBasisDirection j
  let L := ContinuousLinearMap.apply ℝ ℝ v
  refine ⟨fun i z hz ↦ ?_, fun n ↦ ?_⟩
  · exact ((((hf.1 i).contDiffAt (ho.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).contDiffWithinAt
  · obtain ⟨C, hC, hb⟩ := hf.2 (n + 1)
    refine ⟨‖L‖ * C, mul_nonneg (norm_nonneg L) hC, fun i z hz ↦ ?_⟩
    have hd := ((hf.1 i).contDiffAt (ho.mem_nhds hz)).fderiv_right (m := ∞) (by simp)
    change ‖iteratedFDeriv ℝ n (L ∘ fderiv ℝ (f i)) z‖ ≤ _
    rw [mul_assoc]
    refine (L.norm_iteratedFDeriv_comp_left hd (by simp)).trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    exact mul_le_mul_of_nonneg_left (by simpa only [Nat.add_sub_add_right] using hb i z hz) (norm_nonneg L)

private theorem geo_rpow (ho : IsOpen U) (hρ : ∀ i z, z ∈ U → 1 ≤ ρ i z)
    (hf : GeoGrowth U ρ k f) {b : ℝ} (hb : 0 < b) (hlo : ∀ i z, z ∈ U → b ≤ f i z)
    (e : ℝ) : GeoGrowth U ρ k (fun i z ↦ f i z ^ e) := by
  choose A hA ha using hf.2
  let s := Ioi (0 : ℝ)
  let K := Icc b (A 0)
  let g := fun y : ℝ ↦ y ^ e
  have hg : ContDiffOn ℝ ∞ g s :=
    fun _ hy ↦ (contDiffAt_id.rpow_const_of_ne (ne_of_gt hy)).contDiffWithinAt
  have hK (i : ι) : MapsTo (f i) U K := by
    intro z hz
    have h := ha 0 i z hz
    simp only [norm_iteratedFDeriv_zero, Nat.zero_sub, pow_zero, mul_one, Real.norm_eq_abs] at h
    exact ⟨hlo i z hz, (le_abs_self _).trans h⟩
  have hKs : K ⊆ s := fun _ hy ↦ hb.trans_le hy.1
  have houter (n : ℕ) : ∃ C ≥ (0 : ℝ), ∀ j ≤ n, ∀ y ∈ K,
      ‖iteratedFDerivWithin ℝ j g s y‖ ≤ C := by
    have hB (j : ℕ) : ∃ B ≥ (0 : ℝ), ∀ y ∈ K, ‖iteratedFDerivWithin ℝ j g s y‖ ≤ B := by
      obtain ⟨B, hB⟩ := (isCompact_Icc (a := b) (b := A 0)).bddAbove_image
        ((hg.continuousOn_iteratedFDerivWithin (by simp : (j : ℕ∞ω) ≤ ∞)
          isOpen_Ioi.uniqueDiffOn).norm.mono hKs)
      exact ⟨max 0 B, le_max_left _ _, fun y hy ↦ (hB ⟨y, hy, rfl⟩).trans (le_max_right _ _)⟩
    choose B hB hBb using hB
    exact ⟨∑ j ∈ Finset.range (n + 1), B j, Finset.sum_nonneg (fun j _ ↦ hB j),
      fun j hj y hy ↦ (hBb j y hy).trans (Finset.single_le_sum (fun l _ ↦ hB l)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))⟩
  refine ⟨fun i ↦ hg.comp (hf.1 i) (fun z hz ↦ hKs (hK i hz)), fun n ↦ ?_⟩
  obtain ⟨C, hC, hCb⟩ := houter n
  let D := 1 + ∑ j ∈ Finset.range (n + 1), A j
  have hD : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hA j)
  refine ⟨n.factorial * C * D ^ n, by positivity, fun i z hz ↦ ?_⟩
  let r := ρ i z
  let α := (↑(n - k) : ℝ) / n
  have hr : 0 ≤ r := zero_le_one.trans (hρ i z hz)
  have hinner (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) :
      ‖iteratedFDerivWithin ℝ j (f i) U z‖ ≤ (D * r ^ α) ^ j := by
    rw [iteratedFDerivWithin_of_isOpen _ ho hz, mul_pow, ← Real.rpow_mul_natCast hr]
    refine (ha j i z hz).trans (mul_le_mul ?_ ?_ (pow_nonneg hr _) (by positivity))
    · calc
        A j ≤ ∑ l ∈ Finset.range (n + 1), A l :=
          Finset.single_le_sum (fun l _ ↦ hA l) (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn))
        _ ≤ D := le_add_of_nonneg_left zero_le_one
        _ ≤ D ^ j := by simpa only [pow_one] using pow_le_pow_right₀ hD hj
    · rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (hρ i z hz)
      have hn : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hj.trans hjn))
      change (↑(j - k) : ℝ) ≤ (↑(n - k) : ℝ) / n * j
      rw [div_mul_eq_mul_div, le_div_iff₀ hn]
      by_cases hkj : k ≤ j
      · rw [Nat.cast_sub hkj, Nat.cast_sub (hkj.trans hjn)]
        have h := mul_le_mul_of_nonneg_left (show (j : ℝ) ≤ n by exact_mod_cast hjn)
          (Nat.cast_nonneg k)
        calc
          ((j : ℝ) - k) * n = n * j - (k : ℝ) * n := by ring
          _ ≤ n * j - (k : ℝ) * j := sub_le_sub_left h _
          _ = ((n : ℝ) - k) * j := by ring
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hkj), Nat.cast_zero, zero_mul]
        positivity
  have h := norm_iteratedFDerivWithin_comp_le hg (hf.1 i) (by simp : (n : ℕ∞ω) ≤ ∞)
    isOpen_Ioi.uniqueDiffOn ho.uniqueDiffOn (fun y hy ↦ hKs (hK i hy)) hz
    (fun j hj ↦ hCb j hj _ (hK i hz)) hinner
  rw [iteratedFDerivWithin_of_isOpen _ ho hz, mul_pow, ← mul_assoc] at h
  have hpow : (r ^ α) ^ n = r ^ (n - k) := by
    cases n with
    | zero => simp
    | succ n =>
      rw [← Real.rpow_mul_natCast hr, show α * (↑(n + 1) : ℝ) = (↑(n + 1 - k) : ℝ) from
        div_mul_cancel₀ _ (by positivity), Real.rpow_natCast]
  rw [hpow] at h
  exact h

end Calculus

section Geometry

variable {ι : Type*} {t₀ R : ℝ} {ρ : ι → ST → ℝ} {ψ : ι → ST → ℝ}
local notation "Ω" => Set.prod (Ioi t₀) (ball (0 : Space) R)

private theorem geo_coordinate (hρ : ∀ i z, z ∈ Ω → 1 ≤ ρ i z) (j : Fin 3) (k : ℕ) :
    GeoGrowth Ω ρ k (fun _ z ↦ z.2 j) := by
  let L := (EuclideanSpace.proj j : Space →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Space)
  change GeoGrowth Ω ρ k (fun _ ↦ L)
  refine ⟨fun _ ↦ L.contDiff.contDiffOn, fun n ↦ ?_⟩
  cases n with
  | zero =>
    let P : Space →L[ℝ] ℝ := EuclideanSpace.proj j
    refine ⟨‖P‖ * max 0 R, by positivity, fun i z hz ↦ ?_⟩
    rw [norm_iteratedFDeriv_zero, Nat.zero_sub, pow_zero, mul_one]
    exact (P.le_opNorm z.2).trans (mul_le_mul_of_nonneg_left
      ((mem_ball_zero_iff.mp hz.2).le.trans (le_max_right _ _)) (norm_nonneg _))
  | succ n =>
    refine ⟨‖L‖, norm_nonneg L, fun i z hz ↦ ?_⟩
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (L : ST → ℝ) = fun _ ↦ L from
      funext fun z ↦ L.fderiv]
    cases n with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (hρ i z hz))
    | succ n =>
      rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      exact mul_nonneg (norm_nonneg _) (pow_nonneg (zero_le_one.trans (hρ i z hz)) _)

private theorem geo_trace {k : ℕ} (hρ : ∀ i z, z ∈ Ω → 1 ≤ ρ i z)
    {f : ST → ι → ST → ℝ} (hf : ∀ v, GeoGrowth Ω ρ k (f v)) :
    GeoGrowth Ω ρ k (fun i z ↦ graphWaveTrace (fun v ↦ f v i z)) :=
  geo_sub (isOpen_Ioi.prod isOpen_ball) (hf (1, 0))
    (geo_sum (isOpen_Ioi.prod isOpen_ball) hρ Finset.univ fun j _ ↦
      hf (0, EuclideanSpace.basisFun (Fin 3) ℝ j))

private theorem geo_slowComponent (hρ : ∀ i z, z ∈ Ω → 1 ≤ ρ i z)
    (hψ : GeoGrowth Ω ρ 5 ψ) {w : ℝ} (hw : 0 < w)
    (hwlo : ∀ i z, z ∈ Ω → w ≤ phaseGraphSlope 1 (ψ i) z)
    (hs : GeoGrowth Ω ρ 4 (fun i ↦ phaseGraphSlope 1 (ψ i))) (v : ST) (j : Fin 4) :
    GeoGrowth Ω ρ 4 (fun i ↦ graphSlowComponent (ψ i) v j) := by
  have ho : IsOpen Ω := isOpen_Ioi.prod isOpen_ball
  have hu (l : Fin 3) : GeoGrowth Ω ρ 4 (fun _ z ↦ (v.2 + v.1 • z.2) l) := by
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      geo_add ho hρ (geo_const hρ (v.2 l))
        (geo_mul ho hρ (geo_const hρ v.1) (geo_coordinate hρ l 4))
  refine Fin.cases ?_ (fun l ↦ ?_) j
  · have hsum := geo_sum ho hρ Finset.univ fun l _ ↦
      geo_mul ho hρ (hu l) (geo_partial ho hψ l.succ)
    refine geo_congr ho (geo_mul ho hρ (geo_sub ho (geo_const hρ v.1) hsum)
      (geo_rpow ho hρ hs hw hwlo (-1))) (fun i z _ ↦ ?_)
    have he := basis_eval (fderiv ℝ (ψ i) z) (0, v.2 + v.1 • z.2)
    rw [Fin.sum_univ_succ] at he
    simp only [boxCoordinates_zero, boxCoordinates_succ, zero_mul, zero_add] at he
    simp only [graphSlowComponent, graphSlowVelocity, boxCoordinates_zero, ← he,
      spacetimeBasisPartial, Real.rpow_neg_one, div_eq_mul_inv]
  · exact geo_congr ho (hu l) (fun _ _ _ ↦ by rw [graphSlowComponent, boxCoordinates_succ, graphSlowVelocity])

private theorem geo_slowDerivative {k : ℕ} (hρ : ∀ i z, z ∈ Ω → 1 ≤ ρ i z)
    {f : ι → ST → ℝ}
    (hv : ∀ v j, GeoGrowth Ω ρ k (fun i ↦ graphSlowComponent (ψ i) v j))
    (hs : ∀ j, GeoGrowth Ω ρ k (fun i ↦ ∂ᵢ j (graphLogTime (ψ i))))
    (hf : GeoGrowth Ω ρ (k + 1) f) (v : ST) (l : ℝ) :
    GeoGrowth Ω ρ k (fun i ↦ graphSlowDerivative (ψ i) v l (f i)) := by
  have ho : IsOpen Ω := isOpen_Ioi.prod isOpen_ball
  exact geo_add ho hρ (geo_sum ho hρ Finset.univ fun j _ ↦ geo_mul ho hρ (hv v j) (geo_partial ho hf j))
    (geo_mul ho hρ (geo_mul ho hρ (geo_const hρ l)
      (geo_sum ho hρ Finset.univ fun j _ ↦ geo_mul ho hρ (hv v j) (hs j)))
        (geo_weaken (Nat.le_succ _) hρ hf))

private theorem geo_transport_square (hρ : ∀ i z, z ∈ Ω → 1 ≤ ρ i z)
    (hB : ∀ j, GeoGrowth Ω ρ 4 (fun i ↦ graphTrialDrift (ψ i) j)) :
    GeoGrowth Ω ρ 2 (fun i ↦ graphTrialTransport (ψ i) (graphTrialTransport (ψ i) fun _ ↦ 1)) := by
  have ho : IsOpen Ω := isOpen_Ioi.prod isOpen_ball
  have hd : GeoGrowth Ω ρ 3 (fun i ↦ graphTrialHalfDiv (ψ i)) :=
    geo_sum ho hρ Finset.univ fun j _ ↦ geo_mul ho hρ (geo_const hρ (1 / 2))
      (geo_partial ho (hB j) j.succ)
  refine geo_congr ho (geo_add ho hρ (geo_partial ho hd 0)
    (geo_sum ho hρ Finset.univ fun j _ ↦ geo_add ho hρ
      (geo_mul ho hρ (geo_weaken (by decide) hρ (hB j)) (geo_partial ho hd j.succ))
      (geo_mul ho hρ (geo_mul ho hρ (geo_const hρ (1 / 2))
        (geo_weaken (by decide) hρ (geo_partial ho (hB j) j.succ)))
        (geo_weaken (by decide) hρ hd)))) (fun i z hz ↦ ?_)
  have hb j := (((hB j).1 i).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  have he := graph_trial_transport_one_eq ho (fun j ↦ (hB j).1 i)
  have hloc : graphTrialTransport (ψ i) (fun _ ↦ 1) =ᶠ[𝓝 z] graphTrialHalfDiv (ψ i) :=
    Filter.mem_of_superset (ho.mem_nhds hz) he
  have hdif := ((hd.1 i).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  change _ = graphTrialTransport (ψ i) (graphTrialTransport (ψ i) fun _ ↦ 1) z
  rw [graph_trial_transport_apply (hdif.congr_of_eventuallyEq hloc) hb]
  simp only [spacetimeBasisPartial, hloc.fderiv_eq, hloc.eq_of_nhds]

private theorem geo_potential (hρ : ∀ i z, z ∈ Ω → 1 ≤ ρ i z)
    (hψ : GeoGrowth Ω ρ 5 ψ) {w d : ℝ} (hw : 0 < w) (hd : 0 < d)
    (hwlo : ∀ i z, z ∈ Ω → w ≤ phaseGraphSlope 1 (ψ i) z)
    (hdlo : ∀ i z, z ∈ Ω → d ≤ physicalGraphRadicand (ψ i) z) :
    GeoGrowth Ω ρ 2 (fun i ↦ graphTrialPotential 0 (ψ i) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)) := by
  have ho : IsOpen Ω := isOpen_Ioi.prod isOpen_ball
  have hlog j : GeoGrowth Ω ρ 4 (fun i ↦ ∂ᵢ j (graphLogTime (ψ i))) := by
    refine geo_congr ho (geo_add ho hρ (geo_const hρ (spacetimeBasisDirection j).1)
      (geo_partial ho hψ j)) (fun i z hz ↦ ?_)
    have hdiff := ((hψ.1 i).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
    change _ = fderiv ℝ (fun z : ST ↦ z.1 + ψ i z) z (spacetimeBasisDirection j)
    simp [spacetimeBasisPartial, fderiv_fun_add differentiableAt_fst hdiff, fderiv_fst]
  have hs : GeoGrowth Ω ρ 4 (fun i ↦ phaseGraphSlope 1 (ψ i)) :=
    geo_congr ho (geo_add ho hρ (geo_const hρ 1) (geo_partial ho hψ 0)) (fun i z _ ↦ by
      simp [phaseGraphSlope, spacetimeBasisPartial])
  have hv v j := geo_slowComponent hρ hψ hw hwlo hs v j
  have hrad : GeoGrowth Ω ρ 4 (fun i ↦ physicalGraphRadicand (ψ i)) := by
    refine geo_congr ho (geo_mul ho hρ (geo_mul ho hρ hs hs)
      (geo_trace hρ fun v ↦ geo_mul ho hρ (hv v 0) (hv v 0))) (fun i z hz ↦ ?_)
    have hdiff := ((hψ.1 i).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
    have he := graph_principal_coefficient_time_time_eq_mass_sq hdiff (hd.trans_le (hdlo i z hz)).le
    rw [graph_principal_eq_exp_sq_mul_trace] at he
    change _ = (Real.exp (graphLogTime (ψ i) z) * graphSlowMass (ψ i) z) ^ 2 at he
    rw [mul_pow, mul_right_inj' (pow_ne_zero _ (Real.exp_pos _).ne'), graphSlowMass, div_pow,
      Real.sq_sqrt (hd.trans_le (hdlo i z hz)).le] at he
    rw [he, ← pow_two]
    exact mul_div_cancel₀ _ (pow_ne_zero 2 (hw.trans_le (hwlo i z hz)).ne')
  have hK : GeoGrowth Ω ρ 4 (fun i ↦ graphSlowWeight (ψ i)) :=
    geo_mul ho hρ (geo_rpow ho hρ hs hw hwlo (1 / 2))
      (geo_rpow ho hρ hrad hd hdlo (-(1 / 2)))
  have hinner v := geo_slowDerivative hρ (fun v j ↦ geo_weaken (by decide : 3 ≤ 4) hρ (hv v j))
    (fun j ↦ geo_weaken (by decide) hρ (hlog j)) hK v 1
  have hnum := geo_trace hρ fun v ↦ geo_slowDerivative hρ
    (fun v j ↦ geo_weaken (by decide : 2 ≤ 4) hρ (hv v j))
    (fun j ↦ geo_weaken (by decide) hρ (hlog j)) (hinner v) v 2
  have hKinv := geo_mul ho hρ (geo_rpow ho hρ hs hw hwlo (-(1 / 2)))
    (geo_rpow ho hρ hrad hd hdlo (1 / 2))
  have hmInvSq := geo_mul ho hρ (geo_mul ho hρ hs hs) (geo_rpow ho hρ hrad hd hdlo (-1))
  have hgeom : GeoGrowth Ω ρ 2 (fun i z ↦ graphWaveJetZero (ψ i) (graphTrialFullWeight (ψ i)) z /
      graphCorrectionDenominator (ψ i) (graphTrialFullWeight (ψ i)) z) := by
    refine geo_congr ho (geo_mul ho hρ hnum
      (geo_weaken (by decide) hρ (geo_mul ho hρ hmInvSq hKinv))) (fun i z hz ↦ ?_)
    have hww z hz := hw.trans_le (hwlo i z hz)
    have hrr z hz := hd.trans_le (hdlo i z hz)
    rw [graph_wave_zero_eq_slow ho (hψ.1 i) hrr hww (fun v j ↦ (hv v j).1 i) hz]
    simp only [graphSlowMass, graphSlowWeight, div_eq_mul_inv, mul_pow,
      Real.sq_sqrt (hrr z hz).le, Real.rpow_neg (hrr z hz).le, Real.rpow_neg (hww z hz).le]
    field_simp [(hww z hz).ne', (hrr z hz).ne',
      (Real.rpow_pos_of_pos (hww z hz) (1 / 2)).ne',
      (Real.rpow_pos_of_pos (hrr z hz) (1 / 2)).ne']
    rw [Real.rpow_one]
    ring
  have hB (j : Fin 3) : GeoGrowth Ω ρ 4 (fun i ↦ graphTrialDrift (ψ i) j) := by
    refine geo_congr ho (geo_mul ho hρ
      (geo_trace hρ fun v ↦ geo_mul ho hρ (hv v j.succ) (hv v 0)) hmInvSq) (fun i z hz ↦ ?_)
    change _ = graphPrincipalCoefficient (ψ i) j.succ 0 z / physicalGraphMass (ψ i) z ^ 2
    rw [graph_trial_normalized_principal_eq_slow, graphSlowMass, div_pow,
      Real.sq_sqrt (hd.trans_le (hdlo i z hz)).le, Real.rpow_neg_one, div_div_eq_mul_div,
      div_eq_mul_inv, pow_two]
    ring
  exact geo_congr ho (geo_sub ho hgeom (geo_transport_square hρ hB)) (fun i z _ ↦ by
    rw [graph_trial_potential_eq]; simp)

end Geometry

section Trial

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]

/-- Proposition 2.1(iv): the geometric part of the potential `𝒱₁` uses at most three slow graph
 directions and retains reserve two on each spatial slice. -/
theorem exists_graph_trial_geometric_potential_spatial_growth
    (rate : E) (L : E × ST →L[ℝ] G) {base : G → ℝ} {corr : ℕ → G → ℝ}
    {δ t₀ R h₀ w d : ℝ} (hw : 0 < w) (hd : 0 < d)
    (hscale : ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ a > t₀, sourceScheduleScale h δ a ≤ 1)
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199), ContDiff ℝ (5 : ℕ) (trialGraphCoefficient base corr i))
    (hbd : ∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ n ≤ 5, ∃ C : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ n (trialGraphCoefficient base corr i) y‖ ≤ C) :
    let ψ (h : ℝ) (z : ST) := graphTrialIndependentSmoothedGraph L base corr
      ((z.1 • rate, acousticScale h δ z.1), z)
    (∀ h ∈ Ioo (0 : ℝ) h₀, ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R,
      w ≤ phaseGraphSlope 1 (ψ h) z ∧ d ≤ physicalGraphRadicand (ψ h) z) →
    ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ a > t₀, ∀ x ∈ ball (0 : Space) R,
      ‖iteratedFDeriv ℝ n (fun y ↦ graphTrialPotential 0 (ψ h) (fun _ ↦ 0)
        (fun _ ↦ 1) (fun _ ↦ 0) (a, y)) x‖ ≤
        C * (sourceScheduleScale h δ a ^ (-1 / 2 : ℝ)) ^ (n - 2) := by
  intro ψ hreg
  let I := Ioo (0 : ℝ) h₀
  let U := Ioi t₀ ×ˢ ball (0 : Space) R
  let ρ (i : I) (z : ST) := sourceScheduleScale i.val δ z.1 ^ (-1 / 2 : ℝ)
  obtain ⟨hs, hb⟩ := exists_graph_trial_uniform_joint_growth rate δ L 5 hf hbd
  have hψ : GeoGrowth U ρ 5 (fun i ↦ ψ i.val) := by
    refine ⟨fun i ↦ (hs i.val i.property.1).contDiffOn, fun n ↦ ?_⟩
    obtain ⟨C, hC, hc⟩ := hb n
    exact ⟨C, hC, fun i z hz ↦ hc i.val i.property.1 z.1 z.2 (hscale i.val i.property z.1 hz.1)⟩
  have hρ (i : I) (z : ST) (hz : z ∈ U) : 1 ≤ ρ i z :=
    trial_scale_ge_one (mul_pos i.property.1 (Real.exp_pos _)) (hscale i.val i.property z.1 hz.1)
  have hg := geo_potential hρ hψ hw hd (fun i z hz ↦ (hreg i.val i.property z hz).1)
    (fun i z hz ↦ (hreg i.val i.property z hz).2)
  intro n
  obtain ⟨C, hC, hc⟩ := hg.2 n
  refine ⟨C, hC, fun h hh a ha x hx ↦ ?_⟩
  let i : I := ⟨h, hh⟩
  have hz : (a, x) ∈ U := ⟨ha, hx⟩
  exact (norm_iteratedFDeriv_spatial_slice ((hg.1 i).contDiffAt
    ((isOpen_Ioi.prod isOpen_ball).mem_nhds hz)) n).trans (hc i (a, x) hz)

end Trial

section Realized

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-- Slow phase obtained by evaluating the smoothed graph on the slow orbit. -/
@[expose] noncomputable def graphJoinRealizedPotentialPhase (rate : ℝ × ℝ) (eG : G ≃L[ℝ] (ℝ × ℝ) × Space)
    (R : ℝ) (base : (ℝ × ℝ) × Space → ℝ) (corr : ℕ → (ℝ × ℝ) × Space → ℝ)
    (h δ : ℝ) (z : ST) : ℝ :=
  graphTrialIndependentSmoothedGraph (graphTrialBallGraphChart eG)
    (trialBallCoefficientExtension eG 2060 R base)
    (fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i))
    ((z.1 • rate, acousticScale h δ z.1), z)

/-- Smoothed trial profile evaluated on the graph clock. -/
@[expose] noncomputable def graphJoinRealizedPotentialProfile (rate : ℝ × ℝ)
    (eW : Y ≃L[ℝ] ((ℝ × ℝ) × ℝ) × Space) (R : ℝ) (P : ℝ → ℝ)
    (wave : ℕ → ((ℝ × ℝ) × ℝ) × Space → ℝ) (h δ : ℝ) : ST → ℝ :=
  graphTrialSmoothedProfile (graphTrialBallWaveChart eW) (P ∘ graphTrialBallFastAngle eW)
    (fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)) ∘ graphTrialClock rate h δ

/-- The realized multiplication remainder with spatial cutoff and time retraction. -/
@[expose] noncomputable def graphJoinRealizedTrialPotential {t₀ η r₀ r : ℝ}
    (hr₀ : 0 < r₀) (hr₀r : r₀ < r) (p : ℕ) (rate : ℝ × ℝ)
    (eG : G ≃L[ℝ] (ℝ × ℝ) × Space) (eW : Y ≃L[ℝ] ((ℝ × ℝ) × ℝ) × Space)
    (R : ℝ) (base : (ℝ × ℝ) × Space → ℝ) (corr : ℕ → (ℝ × ℝ) × Space → ℝ)
    (P : ℝ → ℝ) (wave : ℕ → ((ℝ × ℝ) × ℝ) × Space → ℝ) (h δ : ℝ) : ST → ℝ :=
  graphGlobalPotential t₀ η hr₀ hr₀r p (graphJoinRealizedPotentialPhase rate eG R base corr h δ)
    (graphJoinRealizedPotentialProfile rate eW R P wave h δ) (sourceScheduleScale h δ) (P ∘ acousticFastPhase h δ)

variable {p : ℕ} {rate : ℝ × ℝ} {eG : G ≃L[ℝ] (ℝ × ℝ) × Space}
  {eW : Y ≃L[ℝ] ((ℝ × ℝ) × ℝ) × Space} {base : (ℝ × ℝ) × Space → ℝ}
  {L₁ L₂ δ a₀ r R ε w M t₀ hTrial bTrial μ η r₀ : ℝ} {P v : ℝ → ℝ}
  {corr : ℕ → (ℝ × ℝ) × Space → ℝ} {wave : ℕ → ((ℝ × ℝ) × ℝ) × Space → ℝ}

private theorem realized_potential_local_growth
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave
      t₀ hTrial bTrial μ) (hw : 0 < w) (hε : 0 < ε) :
    let ψ := fun h ↦ graphJoinRealizedPotentialPhase rate eG R base corr h δ
    let V := fun h ↦ graphJoinRealizedPotentialProfile rate eW R P wave h δ
    let f := fun h ↦ graphTrialPotential p (ψ h) (V h) (sourceScheduleScale h δ) (P ∘ acousticFastPhase h δ)
    (∀ h ∈ Ioo (0 : ℝ) hTrial, ∀ a > t₀, sourceScheduleScale h δ a ≤ 1) ∧
    (∀ h ∈ Ioo (0 : ℝ) hTrial, ContDiffOn ℝ ∞ (f h) (Ioi t₀ ×ˢ ball (0 : Space) r)) ∧
    ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ h ∈ Ioo (0 : ℝ) hTrial, ∀ a > t₀, ∀ x ∈ ball (0 : Space) r,
      ‖iteratedFDeriv ℝ n (fun y ↦ f h (a, y)) x‖ ≤
        C * (sourceScheduleScale h δ a ^ (-1 / 2 : ℝ)) ^ (n - 2) := by
  intro ψ V f
  rcases hData with ⟨hPs, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, hG103, hG103bd, hW200, hW200bd, _, hPbd, hangle, hVs,
    _, _, _, _, _, _, _, _, _, _, _, _, _, hrealize⟩
  let L := graphTrialBallGraphChart eG
  let Q := graphTrialBallWaveChart eW
  have hscale h hh := (hrealize h hh).2.1
  have hreg (h : ℝ) (hh : h ∈ Ioo (0 : ℝ) hTrial) (z : ST)
      (hz : z ∈ Ioi t₀ ×ˢ ball (0 : Space) r) :
      w / 2 ≤ phaseGraphSlope 1 (ψ h) z ∧ (ε / 2) ^ 2 ≤ physicalGraphRadicand (ψ h) z := by
    obtain ⟨_, _, graph, hrad, hgap, hmin, _, _, _, _, hψg, _⟩ := hrealize h hh
    change graph.ψ = ψ h at hψg
    rw [← hψg]
    rw [← hrad] at hz
    refine ⟨?_, ?_⟩
    · rw [← hmin]
      exact (graph.slope_bounds z hz).1
    · rw [← hgap]
      exact sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le (graph.spacelike_gap z hz)
  have hg := exists_graph_trial_geometric_potential_spatial_growth rate L (half_pos hw)
    (pow_pos (half_pos hε) 2) hscale (fun i hi ↦ (hG103 i hi).of_le (by decide))
    (fun i hi j hj ↦ hG103bd i hi j (hj.trans (by decide))) hreg
  obtain ⟨hs, _⟩ := exists_graph_trial_uniform_joint_growth rate δ L 5
    (fun i hi ↦ (hG103 i hi).of_le (by decide))
    (fun i hi j hj ↦ hG103bd i hi j (hj.trans (by decide)))
  have hf h (hh : h ∈ Ioo (0 : ℝ) hTrial) : ContDiffOn ℝ ∞ (ψ h) (Ioi t₀ ×ˢ ball (0 : Space) r) :=
    (hs h hh.1).contDiffOn
  have hsl h hh z hz := (half_pos hw).trans_le (hreg h hh z hz).1
  have hrad h hh z hz := (pow_pos (half_pos hε) 2).trans_le (hreg h hh z hz).2
  obtain ⟨B, hB⟩ := hPbd 0
  have hP (a : ℝ) : ‖P a‖ ≤ max 0 B := by
    let q : ((ℝ × ℝ) × ℝ) × ST := ((0, a), (0, 0))
    have hb := hB (Q q)
    rw [norm_iteratedFDeriv_zero, hangle] at hb
    exact hb.trans (le_max_right _ _)
  refine ⟨hscale, fun h hh ↦ ?_, ?_⟩
  · have hH : ContDiff ℝ ∞ (sourceScheduleScale h δ) :=
      contDiff_const.mul (contDiff_const.mul contDiff_id).exp
    have hc : ContDiff ℝ ∞ (graphTrialClock rate h δ) :=
      (((contDiff_fst.smul contDiff_const).prodMk ((hH.comp contDiff_fst).prodMk
        ((contDiff_fastPhase h δ).comp contDiff_fst))).prodMk contDiff_id)
    have hV : ContDiffOn ℝ ∞ (V h) (Ioi t₀ ×ˢ ball (0 : Space) r) := fun z _ ↦
      ((hVs (graphTrialClock rate h δ z) (mul_pos hh.1 (Real.exp_pos _))).comp z hc.contDiffAt).contDiffWithinAt
    exact contDiffOn_graph_trial_potential p (hf h hh) hV hH.contDiffOn
      (hPs.comp (contDiff_fastPhase h δ)).contDiffOn
      (fun _ _ ↦ (mul_pos hh.1 (Real.exp_pos _)).ne') (hsl h hh) (hrad h hh)
  · exact exists_graph_trial_potential_spatial_growth_of_geometry rate Q δ p hangle
      (le_max_left _ _) hP hW200 hW200bd hscale hf hsl hrad hg

/-- Proposition 2.1(iv), for Section 9.2: the potential of the realized approximate wave has uniform
 moment budgets with no quantitative potential hypotheses. -/
theorem exists_graph_join_realized_potential_moment_budgets
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave
      t₀ hTrial bTrial μ) (hδ : 0 ≤ δ) (hη : 0 < η) (hr₀ : 0 < r₀) (hr₀r : r₀ < r)
    (hw : 0 < w) (hε : 0 < ε) {Lc : ℝ} (hLc : 0 ≤ Lc) :
    let W := fun h ↦ graphJoinRealizedTrialPotential (t₀ := t₀) (η := η) hr₀ hr₀r p rate eG eW
      R base corr P wave h δ
    ∃ Lpot : ℝ, ∃ Dpot : ℕ → ℝ, 0 ≤ Lpot ∧ (∀ n, 0 ≤ Dpot n) ∧
      ∀ h ∈ Ioo (0 : ℝ) hTrial, ∀ a, 0 ≤ a → sourceScheduleScale h δ a ≤ 1 →
      ∀ (m : SchwartzMap Space ℂ) (c : ℂ), (∀ y, m y = (W h (a, y) : ℂ)) → ‖c‖ ≤ Lc →
      let m₀ (z : Space) := if z = 0 then c else (𝓕 m : SchwartzMap Space ℂ) z
      let μ := volume + Measure.dirac (0 : Space)
      (∫ z, ‖m₀ z‖ ∂μ) ≤ Lpot ∧ ∀ N : ℕ, let n := 4 * (N + 3) + 8
        (∫ z, ‖z‖ ^ n * ‖m₀ z‖ ∂μ) ≤ Dpot N * sourceScheduleScale h δ a ^ (-((n : ℝ) + 4) / 2) := by
  intro W
  obtain ⟨hscale, hs, hb⟩ := realized_potential_local_growth hData hw hε
  let I := Ioo (0 : ℝ) hTrial
  obtain ⟨A, D, hA, hD, hm⟩ := exists_graph_global_potential_moment_budgets_of_spatial_growth
    (t₀ := t₀) (h := fun i : I ↦ i.val) p hη hr₀ hr₀r hδ (fun i ↦ i.property.1)
    (fun i ↦ hscale i.val i.property) (fun i ↦ hs i.val i.property)
    (fun n ↦ by
      obtain ⟨C, hC, hc⟩ := hb n
      exact ⟨C, hC, fun i a x ha hx ↦ hc i.val i.property a ha x hx⟩) hLc
  exact ⟨A, D, hA, hD, fun h hh ↦ hm ⟨h, hh⟩⟩

/-- The realized spatial potential admits a Schwartz representative, at every time. -/
theorem exists_schwartz_graph_join_realized_potential_slice
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave
      t₀ hTrial bTrial μ) (hη : 0 < η) (hr₀ : 0 < r₀) (hr₀r : r₀ < r)
    (hw : 0 < w) (hε : 0 < ε) {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) hTrial) (a : ℝ) :
    let W := graphJoinRealizedTrialPotential (t₀ := t₀) (η := η) hr₀ hr₀r p rate eG eW
      R base corr P wave h δ
    ∃ m : SchwartzMap Space ℂ, ∀ x, m x = (W (a, x) : ℂ) := by
  intro W
  obtain ⟨_, hs, _⟩ := realized_potential_local_growth hData hw hε
  obtain ⟨hχ, hcompact, hχr, _, _⟩ := graph_source_cutoff_spec hr₀ hr₀r
  have hWs : ContDiff ℝ ∞ W := contDiff_graph_coefficient_time_extend hη
    (contDiffOn_graphAdjointExtend 0 hχ hχr (hs h hh))
  let f : Space → ℂ := Complex.ofReal ∘ (fun x ↦ W (a, x))
  have hfs : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp
    (hWs.comp (contDiff_const.prodMk contDiff_id))
  have hsub : tsupport f ⊆ tsupport (graphSourceCutoff hr₀ hr₀r) :=
    (tsupport_comp_subset Complex.ofReal_zero _).trans
      (tsupport_graphGlobalPotential_slice_subset hr₀ hr₀r p _ _ _ _ a)
  have hc : HasCompactSupport f := hcompact.isCompact.of_isClosed_subset (isClosed_tsupport _) hsub
  exact ⟨hc.toSchwartzMap hfs, fun _ ↦ rfl⟩

local notation "Sc" => SchwartzMap Space ℂ
local notation "Σ" => (volume + Measure.dirac (0 : Space))
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "GapL²" => WithLp 2 (L² × L²)

/-- Section 9.2: the realized lower-source slice cost uses the actual drift and potential.
 Identifying the potential slice replaces all support and jet inputs of
 `exists_graph_join_realized_lower_source_slice_cost`. -/
theorem exists_graph_join_realized_lower_source_slice_cost_of_trial_potential
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave
      t₀ hTrial bTrial μ)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hr : 1 < r) (hw : 0 < w) (hε : 0 < ε)
    {K : ℕ → ℝ} {C β L₀ Lc : ℝ} (hC : 10 ≤ C) (hK : ∀ i, 0 < K i)
    (hL₀ : 0 ≤ L₀) (hLc : 0 ≤ Lc) {D₀ : ℕ → ℝ} (hD₀ : ∀ n, 0 ≤ D₀ n) :
    let Rcoeff := r - (r - 1) / 8
    let hrCoeff : 0 < Rcoeff := by dsimp only [Rcoeff]; linarith only [hr]
    let hrCoeffR : Rcoeff < r := by dsimp only [Rcoeff]; linarith only [hr]
    let ψ := fun h ↦ graphJoinRealizedPotentialPhase rate eG R base corr h δ
    let B := fun h j q ↦ graphGlobalDrift t₀ η hrCoeff hrCoeffR (ψ h) q j
    let W := fun h ↦ graphJoinRealizedTrialPotential (t₀ := t₀) (η := η) hrCoeff hrCoeffR
      p rate eG eW R base corr P wave h δ
    ∃ D : ℕ → ℕ → ℝ, (∀ i N, 0 ≤ D i N) ∧
      ∀ h ∈ Ioo (0 : ℝ) hTrial, ∀ {A widths : ℕ → ℝ}, (∀ j, 0 < widths j) → (∀ j, 0 ≤ A j) →
      ∀ (hsched : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop)
      {pw a : ℝ}, 1 ≤ pw → 100 * C < K 0 →
      (∀ j, 10 ^ 5 * pw * C ^ 4 * K j < K (j + 1)) →
      h ≤ 1 → 0 ≤ a → 1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹ →
      ∀ (γ : ℝ) (i : ℕ) {vv : ScalarCoordinates 3 → ℂ}, ContDiff ℝ ∞ vv →
      ∀ (b : Fin 3 → Sc) (s st U m : Sc) (c : ℂ),
      (∀ j y, b j y = (B h j (a, y) : ℂ)) →
      (∀ y, s y = vv (scalarSliceMap a y)) →
      (∀ y, st y = scalarTimeDeriv vv (scalarSliceMap a y)) →
      (∀ y, m y = (W h (a, y) : ℂ)) → ‖c‖ ≤ Lc →
      ∀ (q : Fin 2 → Fin 2 → Space → Space → ℂ) (E : Fin 2 → Fin 2 → Space → ℝ)
        (Q : Fin 2 → Fin 2 → L² →L[ℂ] L²),
      (∀ k j, Measurable (Function.uncurry (q k j))) → (∀ k j, Measurable (E k j)) →
      (∀ k j z y, ‖q k j z y‖ ≤ E k j z) → (∀ k j, Integrable (E k j) Σ) →
      (∀ k j u, ⇑(Q k j u) =ᵐ[volume] weylFourierOp Σ (q k j) u) →
      (∀ x y : GapL², inner ℝ x (levelGapWeylBlock Q y) = inner ℝ (levelGapWeylBlock Q x) y) →
      let H := sourceScheduleScale h δ a
      let levels := sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hsched a
      let N := levels.card
      let n := 4 * (N + 3) + 8
      let R := H ^ (-((n : ℝ) + 4) / 2)
      (∀ k j z y, q k j z y ≠ 0 → y ∈ annularBand H (K i) (C / 2)) →
      (∀ k j, (∫ z, E k j z ∂Σ) ≤ L₀) →
      (∀ k j, Integrable (fun z ↦ ‖z‖ ^ n * E k j z) Σ) →
      (∀ k j, (∫ z, ‖z‖ ^ n * E k j z ∂Σ) ≤ D₀ N * R) →
      let Δ := fun j ↦ smoothStageIncrement A widths δ j a
      let F := smoothLevel γ (δ / 32) A widths i a
      let X := annularTailX levels K Δ (γ * a) C H (Lp.fourierTransformₗᵢ Space ℂ (s.toLp 2 volume))
        (Lp.fourierTransformₗᵢ Space ℂ (st.toLp 2 volume))
      let Y := annularTailY levels K Δ (γ * a) C H (Lp.fourierTransformₗᵢ Space ℂ (U.toLp 2 volume))
      let Z₁ := ((H⁻¹ : ℝ) : ℂ) • s
      let Z₂ := st + adjointSpatialDriftSlice b s
      let z : GapL² := WithLp.toLp 2 (Z₁.toLp 2 volume, Z₂.toLp 2 volume)
      let f := levelGapLowerSourceSchwartz δ β c m Z₁ Z₂ s U
      let u : GapL² := WithLp.toLp 2 (f.1.toLp 2 volume, f.2.toLp 2 volume)
      let r := levelRamp (A i) (Real.sqrt (A i)) a
      |(r ^ 2 * Real.exp (-2 * F) * H ^ (1 / 2 : ℝ)) *
        (inner ℝ u (levelGapWeylBlock Q z) + inner ℝ z (levelGapWeylBlock Q u))| ≤
        D i N * (H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)) := by
  intro Rcoeff hrCoeff hrCoeffR ψ B W
  have hBs := contDiff_graph_join_realized_drift rate eG eW base hData hη hr hw hε
  obtain ⟨M₀, Dm, hM₀, hDm, hdrift⟩ :=
    exists_graph_join_realized_drift_moment_budgets rate eG eW base hData hδ hη hr hw hε
  obtain ⟨Lpot, Dpot, hLpot, hDpot, hpot⟩ :=
    exists_graph_join_realized_potential_moment_budgets hData hδ hη hrCoeff hrCoeffR hw hε hLc
  obtain ⟨D, hD, hcost⟩ := exists_uniform_level_gap_lower_source_slice_cost (β := β)
    hC hK hδ hM₀ hL₀ hLpot hDm hD₀ hDpot
  refine ⟨D, hD, ?_⟩
  intro h hh A widths ht hA hs pw a hp hk hg hh₁ ha hlog γ i vv hv b s st U m c hb hs₁ hst
    hm hc q E Q hqm hEm hqa hEi hQ hsym H levels N n Rpow hband hEL hEn hED
  have hH₁ : H ≤ 1 := (mul_le_of_le_one_right hh.1.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) ha))).trans hh₁
  obtain ⟨hM, hJm⟩ := hdrift h hh a ha hH₁ b hb
  obtain ⟨hmL, hmD⟩ := hpot h hh a ha hH₁ m c hm hc
  exact hcost ht hA hs hp hk hg hh.1 hh₁ ha hlog γ i (hBs h hh) hv b s st U m c hb hs₁ hst hM
    q E Q hqm hEm hqa hEi hQ hsym (hJm (2 * (N + 7))) hband hEL hmL hEn hED (hmD N)

end Realized

end NLW
