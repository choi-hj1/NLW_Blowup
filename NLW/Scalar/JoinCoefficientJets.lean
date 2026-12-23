module

public import NLW.Scalar.TemporalCoefficientCases
public import NLW.Scalar.JoinCycleData

import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Compact spatial jets of the temporal coefficients

The spatial derivatives already present in the transport square consume up
to two of the fixed extra derivative orders in the smoothing bounds.
-/

public section

namespace NLW

open Set Filter
open scoped ContDiff FourierTransform Topology

/-- Derivative order charged to the scale after reserving `r` fixed spatial
derivatives. Twenty output orders are uniform. -/
@[expose] def joinCoefficientJetLoss (r n : ℕ) : ℕ :=
  if n ≤ 20 + r then 0 else n - r

/-- Scale factor in a reserved spatial jet estimate. -/
@[expose] noncomputable def joinCoefficientJetWeight (h : ℝ) (r n : ℕ) : ℝ :=
  h ^ (-((joinCoefficientJetLoss r n : ℕ) : ℝ) / 2)

/-- Spatial jet data for a real coefficient that is constant off a fixed set.
The reserve is the number of additional spatial derivatives allowed by the
smoothing estimates. Constants in the jet estimates are uniform in time. -/
structure JoinCoefficientJetBounds (K : Set Space) (T : Set ℝ) (H : ℝ → ℝ)
    (r : ℕ) (f : ℝ → Space → ℝ) (c : ℝ → ℝ) : Prop where
  smooth : ∀ a ∈ T, ContDiff ℝ ∞ (f a)
  exterior : ∀ a ∈ T, ∀ x ∉ K, f a x = c a
  bound : ∃ J : ℕ → ℝ, (∀ n, 0 ≤ J n) ∧
    ∀ a ∈ T, ∀ n : ℕ, ∀ x, ‖iteratedFDeriv ℝ n (f a) x‖ ≤ J n * joinCoefficientJetWeight (H a) r n

namespace JoinCoefficientJetBounds

variable {K : Set Space} {T : Set ℝ} {H : ℝ → ℝ}
variable {r s : ℕ} {f g : ℝ → Space → ℝ} {c d : ℝ → ℝ}

private theorem weight_mono {h : ℝ} (hh : h ∈ Ioc (0 : ℝ) 1)
    {r n s m : ℕ} (hle : joinCoefficientJetLoss r n ≤ joinCoefficientJetLoss s m) :
    joinCoefficientJetWeight h r n ≤ joinCoefficientJetWeight h s m := by
  unfold joinCoefficientJetWeight
  apply Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2
  have hcast : (joinCoefficientJetLoss r n : ℝ) ≤ (joinCoefficientJetLoss s m : ℝ) := by
    exact_mod_cast hle
  linarith only [hcast]

/-- Input bounds through order `20 + r` and high-order estimates with `r`
additional derivatives give jet data with reserve `r`. -/
theorem of_shifted_bounds
    (hs : ∀ a ∈ T, ContDiff ℝ ∞ (f a))
    (he : ∀ a ∈ T, ∀ x ∉ K, f a x = c a)
    {M : ℝ} (hM : 0 ≤ M)
    (hl : ∀ a ∈ T, ∀ n ≤ 20 + r, ∀ x, ‖iteratedFDeriv ℝ n (f a) x‖ ≤ M)
    {J : ℕ → ℝ} (hJ : ∀ n, 0 ≤ J n)
    (hh : ∀ a ∈ T, ∀ n : ℕ, ∀ x,
      ‖iteratedFDeriv ℝ (n + r) (f a) x‖ ≤ J n * H a ^ (-(n : ℝ) / 2)) :
    JoinCoefficientJetBounds K T H r f c := by
  refine ⟨hs, he, ⟨fun n ↦ if n ≤ 20 + r then M else J (n - r), ?_, ?_⟩⟩
  · intro n
    dsimp only
    split
    · exact hM
    · exact hJ _
  · intro a ha n x
    by_cases hn : n ≤ 20 + r
    · simpa only [joinCoefficientJetWeight, joinCoefficientJetLoss, ite_eq_left hn, Nat.cast_zero, neg_zero,
        zero_div, Real.rpow_zero, mul_one] using hl a ha n hn x
    · have hr : n - r + r = n := by omega
      have hb := hh a ha (n - r) x
      rw [hr] at hb
      simpa only [joinCoefficientJetWeight, joinCoefficientJetLoss, ite_eq_right hn] using hb

/-- A fixed numerical coefficient has every spatial derivative reserve. -/
theorem const (v : ℝ) :
    JoinCoefficientJetBounds K T H r (fun _ _ ↦ v) (fun _ ↦ v) := by
  refine ⟨fun _ _ ↦ contDiff_const, fun _ _ _ _ ↦ rfl,
    ⟨fun n ↦ if n = 0 then ‖v‖ else 0, ?_, ?_⟩⟩
  · intro n
    dsimp only
    split <;> positivity
  · intro a ha n x
    rcases n with _ | n
    · simp [joinCoefficientJetWeight, joinCoefficientJetLoss, norm_iteratedFDeriv_zero]
    · simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]

/-- Part of an available reserve can be discarded at scales in ((0,1]). -/
theorem of_le_reserve (hf : JoinCoefficientJetBounds K T H r f c)
    (hrs : s ≤ r) (hH : ∀ a ∈ T, H a ∈ Ioc (0 : ℝ) 1) :
    JoinCoefficientJetBounds K T H s f c := by
  obtain ⟨J, hJ, hb⟩ := hf.bound
  refine ⟨hf.smooth, hf.exterior, ⟨J, hJ, fun a ha n x ↦ (hb a ha n x).trans ?_⟩⟩
  apply mul_le_mul_of_nonneg_left (weight_mono (hH a ha) ?_) (hJ n)
  unfold joinCoefficientJetLoss
  split <;> split <;> omega

/-- Addition adds the exterior constants and preserves the derivative reserve. -/
theorem add (hf : JoinCoefficientJetBounds K T H r f c)
    (hg : JoinCoefficientJetBounds K T H r g d) :
    JoinCoefficientJetBounds K T H r (fun a ↦ f a + g a) (c + d) := by
  obtain ⟨J, hJ, hj⟩ := hf.bound
  obtain ⟨L, hL, hl⟩ := hg.bound
  refine ⟨fun a ha ↦ (hf.smooth a ha).add (hg.smooth a ha), ?_,
    ⟨fun n ↦ J n + L n, fun n ↦ add_nonneg (hJ n) (hL n), ?_⟩⟩
  · intro a ha x hx
    rw [Pi.add_apply, Pi.add_apply, hf.exterior a ha x hx, hg.exterior a ha x hx]
  · intro a ha n x
    rw [iteratedFDeriv_add ((hf.smooth a ha).of_le (by simp))
      ((hg.smooth a ha).of_le (by simp)), Pi.add_apply, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hj a ha n x) (hl a ha n x))

/-- A finite sum adds the exterior constants and preserves the derivative reserve. -/
theorem sum {ι : Type*} (I : Finset ι) {f : ι → ℝ → Space → ℝ} {c : ι → ℝ → ℝ}
    (hf : ∀ i ∈ I, JoinCoefficientJetBounds K T H r (f i) (c i)) :
    JoinCoefficientJetBounds K T H r (∑ i ∈ I, f i) (∑ i ∈ I, c i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (show JoinCoefficientJetBounds K T H r 0 0 from const 0)
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i I)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem loss_add_le (r n i : ℕ) (hi : i ≤ n) :
    joinCoefficientJetLoss r i + joinCoefficientJetLoss r (n - i) ≤
      joinCoefficientJetLoss r n := by
  unfold joinCoefficientJetLoss
  split <;> split <;> split <;> omega

private theorem weight_mul_le {h : ℝ} (hh : h ∈ Ioc (0 : ℝ) 1) {r n i : ℕ} (hi : i ≤ n) :
    joinCoefficientJetWeight h r i * joinCoefficientJetWeight h r (n - i) ≤ joinCoefficientJetWeight h r n := by
  unfold joinCoefficientJetWeight
  rw [← Real.rpow_add hh.1]
  apply Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2
  have h : (joinCoefficientJetLoss r i : ℝ) + (joinCoefficientJetLoss r (n - i) : ℝ) ≤
      (joinCoefficientJetLoss r n : ℝ) := by
    exact_mod_cast loss_add_le r n i hi
  linarith only [h]

/-- Products preserve the reserve and multiply the constants at infinity.
The jet constant is the binomial convolution of the input constants. -/
theorem mul (hf : JoinCoefficientJetBounds K T H r f c)
    (hg : JoinCoefficientJetBounds K T H r g d) (hH : ∀ a ∈ T, H a ∈ Ioc (0 : ℝ) 1) :
    JoinCoefficientJetBounds K T H r (fun a ↦ f a * g a) (c * d) := by
  obtain ⟨J, hJ, hj⟩ := hf.bound
  obtain ⟨L, hL, hl⟩ := hg.bound
  refine ⟨fun a ha ↦ (hf.smooth a ha).mul (hg.smooth a ha), ?_,
    ⟨fun n ↦ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * J i * L (n - i),
      fun n ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (by positivity) (hJ i))
        (hL (n - i)), ?_⟩⟩
  · intro a ha x hx
    rw [Pi.mul_apply, Pi.mul_apply, hf.exterior a ha x hx, hg.exterior a ha x hx]
  · intro a ha n x
    rw [Finset.sum_mul]
    refine (norm_iteratedFDeriv_mul_le (hf.smooth a ha) (hg.smooth a ha) x
      (by simp)).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have hchoose : (0 : ℝ) ≤ n.choose i := Nat.cast_nonneg _
    calc
      _ ≤ (n.choose i : ℝ) * (J i * joinCoefficientJetWeight (H a) r i) *
            (L (n - i) * joinCoefficientJetWeight (H a) r (n - i)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hj a ha i x) hchoose)
          (hl a ha (n - i) x) (norm_nonneg _)
          (mul_nonneg hchoose (mul_nonneg (hJ i) (show 0 ≤ joinCoefficientJetWeight (H a) r i from Real.rpow_nonneg (hH a ha).1.le _)))
      _ = (n.choose i : ℝ) * J i * L (n - i) *
            (joinCoefficientJetWeight (H a) r i * joinCoefficientJetWeight (H a) r (n - i)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (weight_mul_le (hH a ha) (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
        (mul_nonneg (mul_nonneg hchoose (hJ i)) (hL (n - i)))

/-- Multiplication by a fixed real scalar preserves the derivative reserve. -/
theorem scale (hf : JoinCoefficientJetBounds K T H r f c) (v : ℝ)
    (hH : ∀ a ∈ T, H a ∈ Ioc (0 : ℝ) 1) :
    JoinCoefficientJetBounds K T H r (fun a ↦ v • f a) (v • c) :=
  (const v).mul hf hH

/-- A coordinate partial consumes one reserved derivative and vanishes off
the compact set. Its derivative norm is bounded by the next input jet norm. -/
theorem spatial_partial (hf : JoinCoefficientJetBounds K T H (r + 1) f c)
    (hK : IsClosed K) (i : Fin 3) :
    JoinCoefficientJetBounds K T H r (fun a ↦ temporalSlicePartial i (f a)) 0 := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ i
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one i
  obtain ⟨J, hJ, hj⟩ := hf.bound
  have hd (a) (ha : a ∈ T) : ContDiff ℝ ∞ (fderiv ℝ (f a)) :=
    (hf.smooth a ha).fderiv_right (by simp)
  refine ⟨fun a ha ↦ (ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp (hd a ha), ?_,
    ⟨fun n ↦ J (n + 1), fun n ↦ hJ _, ?_⟩⟩
  · intro a ha x hx
    have hEq : f a =ᶠ[𝓝 x] fun _ ↦ c a :=
      Filter.mem_of_superset (hK.isOpen_compl.mem_nhds hx) fun y hy ↦ hf.exterior a ha y hy
    rw [temporalSlicePartial, hEq.fderiv_eq, fderiv_const_apply]
    rfl
  · intro a ha n x
    have hshift : joinCoefficientJetLoss (r + 1) (n + 1) = joinCoefficientJetLoss r n := by
      unfold joinCoefficientJetLoss
      split <;> split <;> omega
    have hb := norm_iteratedFDeriv_clm_apply_const (c := e) (hd a ha).contDiffAt
      (n := n) (by simp) (x := x)
    rw [he, one_mul, norm_iteratedFDeriv_fderiv] at hb
    change ‖iteratedFDeriv ℝ n (fun y : Space ↦ fderiv ℝ (f a) y e) x‖ ≤ _
    have hbound := hj a ha (n + 1) x
    unfold joinCoefficientJetWeight at hbound ⊢
    rw [hshift] at hbound
    exact hb.trans hbound

end JoinCoefficientJetBounds

/-- The scalar multipliers in the displayed spatial expansions of
`temporal_t1_coefficient_cases`, `temporal_dt1_coefficient_cases`, and
`temporal_t2_coefficient_cases`. The two metric multipliers occur under the
outer minus sign of the divergence term. -/
inductive JoinTemporalCoefficient
  | t1Drift (i : Fin 3)
  | t1Scalar
  | dt1Drift (i : Fin 3)
  | dt1Scalar
  | t2TimeDrift (i : Fin 3)
  | t2TimeScalar
  | t2DriftPartial (i j : Fin 3)
  | t2DriftProduct (i j : Fin 3)
  | t2ShiftPartial (i : Fin 3)
  | t2DriftShift (i : Fin 3)
  | t2ShiftDrift (i : Fin 3)
  | t2ShiftSquare
  | t2MetricPartial (i j : Fin 3)
  | t2Metric (i j : Fin 3)
  | t2Potential

/-- The spatial divergence of the physical graph drift at a fixed time. -/
@[expose] noncomputable def joinDriftDiv (B : ℝ × Space → Space) (a : ℝ) : Space → ℝ :=
  ∑ i : Fin 3, temporalSlicePartial i (fun x ↦ B (a, x) i)

/-- Physical coefficient in the exact monomial expansion. The metric is
transposed relative to the physical matrix input in `TemporalCoefficientCases`. -/
@[expose] noncomputable def JoinTemporalCoefficient.coefficient (q : JoinTemporalCoefficient)
    (b : ℝ) (B : ℝ × Space → Space) (d : Fin 3 → Fin 3 → ℝ × Space → ℝ)
    (W : ℝ → Space → ℝ) : ℝ → Space → ℝ := fun a ↦
  let β : Fin 3 → Space → ℝ := fun i x ↦ B (a, x) i
  let βt : Fin 3 → Space → ℝ := fun i x ↦ (fderiv ℝ B (a, x) (1, 0)) i
  let c : Space → ℝ := (1 / 2 : ℝ) • joinDriftDiv B a + (fun _ : Space ↦ b)
  match q with
  | .t1Drift i => (2 : ℝ) • β i
  | .t1Scalar => joinDriftDiv B a + (fun _ : Space ↦ 2 * b)
  | .dt1Drift i => (2 : ℝ) • βt i
  | .dt1Scalar => ∑ i : Fin 3, temporalSlicePartial i (βt i)
  | .t2TimeDrift i => βt i
  | .t2TimeScalar => (1 / 2 : ℝ) • ∑ i : Fin 3, temporalSlicePartial i (βt i)
  | .t2DriftPartial i j => β i * temporalSlicePartial i (β j)
  | .t2DriftProduct i j => β i * β j
  | .t2ShiftPartial i => β i * temporalSlicePartial i c
  | .t2DriftShift i => β i * c
  | .t2ShiftDrift i => c * β i
  | .t2ShiftSquare => c * c
  | .t2MetricPartial i j => temporalSlicePartial i (fun x ↦ d j i (a, x))
  | .t2Metric i j => fun x ↦ d j i (a, x)
  | .t2Potential => W a

/-- Constant term of each coefficient at spatial infinity, computed from
the exterior constants of the drift, its time derivative, metric, and potential. -/
@[expose] noncomputable def JoinTemporalCoefficient.exteriorConstant (q : JoinTemporalCoefficient)
    (b : ℝ) (β βt : Fin 3 → ℝ → ℝ) (d : Fin 3 → Fin 3 → ℝ → ℝ)
    (W : ℝ → ℝ) : ℝ → ℝ :=
  match q with
  | .t1Drift i => (2 : ℝ) • β i
  | .t1Scalar => fun _ ↦ 2 * b
  | .dt1Drift i => (2 : ℝ) • βt i
  | .dt1Scalar => 0
  | .t2TimeDrift i => βt i
  | .t2TimeScalar => 0
  | .t2DriftPartial _ _ => 0
  | .t2DriftProduct i j => β i * β j
  | .t2ShiftPartial _ => 0
  | .t2DriftShift i => β i * (fun _ : ℝ ↦ b)
  | .t2ShiftDrift i => (fun _ : ℝ ↦ b) * β i
  | .t2ShiftSquare => (fun _ : ℝ ↦ b) * (fun _ : ℝ ↦ b)
  | .t2MetricPartial _ _ => 0
  | .t2Metric i j => d j i
  | .t2Potential => W

/-- The graph drift spends at most two reserved spatial orders, its first
time derivative and the metric spend at most one, and the residual potential
spends none. These physical inputs give the jet data of each actual temporal
coefficient with uniform orders through twenty and loss `H^(-n/2)` at order
`n` above twenty. -/
theorem join_temporal_coefficient_jets
    {K : Set Space} (hK : IsClosed K) {T : Set ℝ} {H : ℝ → ℝ}
    (hH : ∀ a ∈ T, H a ∈ Ioc (0 : ℝ) 1)
    (b : ℝ) {B : ℝ × Space → Space} {d : Fin 3 → Fin 3 → ℝ × Space → ℝ}
    {W : ℝ → Space → ℝ} {βInf βtInf : Fin 3 → ℝ → ℝ}
    {dInf : Fin 3 → Fin 3 → ℝ → ℝ} {WInf : ℝ → ℝ}
    (hB : ∀ i, JoinCoefficientJetBounds K T H 2 (fun a x ↦ B (a, x) i) (βInf i))
    (hBt : ∀ i, JoinCoefficientJetBounds K T H 1
      (fun a x ↦ (fderiv ℝ B (a, x) (1, 0)) i) (βtInf i))
    (hd : ∀ i j, JoinCoefficientJetBounds K T H 1 (fun a x ↦ d i j (a, x)) (dInf i j))
    (hW : JoinCoefficientJetBounds K T H 0 W WInf)
    (q : JoinTemporalCoefficient) :
    JoinCoefficientJetBounds K T H 0 (q.coefficient b B d W)
      (q.exteriorConstant b βInf βtInf dInf WInf) := by
  let β (i : Fin 3) (a : ℝ) (x : Space) := B (a, x) i
  let βt (i : Fin 3) (a : ℝ) (x : Space) := (fderiv ℝ B (a, x) (1, 0)) i
  have hβ (i : Fin 3) : JoinCoefficientJetBounds K T H 0 (β i) (βInf i) :=
    (hB i).of_le_reserve (by decide) hH
  have hβt (i : Fin 3) : JoinCoefficientJetBounds K T H 0 (βt i) (βtInf i) :=
    (hBt i).of_le_reserve (by decide) hH
  have hdiv : JoinCoefficientJetBounds K T H 1 (joinDriftDiv B) 0 := by
    have hsum := JoinCoefficientJetBounds.sum Finset.univ (fun i _ ↦ (hB i).spatial_partial hK i)
    simp only [Finset.sum_const_zero] at hsum
    convert hsum using 1
    funext a
    rw [Finset.sum_apply]
    rfl
  have hdivt : JoinCoefficientJetBounds K T H 0
      (fun a ↦ ∑ i : Fin 3, temporalSlicePartial i (βt i a)) 0 := by
    have hsum := JoinCoefficientJetBounds.sum Finset.univ (fun i _ ↦ (hBt i).spatial_partial hK i)
    simp only [Finset.sum_const_zero] at hsum
    convert hsum using 1
    funext a
    rw [Finset.sum_apply]
  let c (a : ℝ) : Space → ℝ := (1 / 2 : ℝ) • joinDriftDiv B a + fun _ ↦ b
  have hc : JoinCoefficientJetBounds K T H 1 c (fun _ ↦ b) := by
    simpa only [c, smul_zero, zero_add] using
      ((hdiv.scale (1 / 2 : ℝ) hH).add (JoinCoefficientJetBounds.const b))
  have hc₀ := hc.of_le_reserve (show 0 ≤ 1 by decide) hH
  cases q with
  | t1Drift i => exact (hβ i).scale 2 hH
  | t1Scalar =>
    unfold JoinTemporalCoefficient.coefficient
    simpa only [JoinTemporalCoefficient.exteriorConstant,
      zero_add] using
      ((hdiv.of_le_reserve (show 0 ≤ 1 by decide) hH).add (JoinCoefficientJetBounds.const (2 * b)))
  | dt1Drift i => exact (hβt i).scale 2 hH
  | dt1Scalar => exact hdivt
  | t2TimeDrift i => exact hβt i
  | t2TimeScalar =>
    unfold JoinTemporalCoefficient.coefficient
    simpa only [JoinTemporalCoefficient.exteriorConstant,
      smul_zero, βt] using hdivt.scale (1 / 2 : ℝ) hH
  | t2DriftPartial i j =>
    unfold JoinTemporalCoefficient.coefficient
    simpa only [JoinTemporalCoefficient.exteriorConstant,
      mul_zero, β] using
      (hβ i).mul (((hB j).spatial_partial hK i).of_le_reserve (show 0 ≤ 1 by decide) hH) hH
  | t2DriftProduct i j => exact (hβ i).mul (hβ j) hH
  | t2ShiftPartial i =>
    unfold JoinTemporalCoefficient.coefficient
    simpa only [JoinTemporalCoefficient.exteriorConstant,
      mul_zero, β, c] using (hβ i).mul (hc.spatial_partial hK i) hH
  | t2DriftShift i => exact (hβ i).mul hc₀ hH
  | t2ShiftDrift i => exact hc₀.mul (hβ i) hH
  | t2ShiftSquare => exact hc₀.mul hc₀ hH
  | t2MetricPartial i j => exact (hd j i).spatial_partial hK i
  | t2Metric i j => exact (hd j i).of_le_reserve (show 0 ≤ 1 by decide) hH
  | t2Potential => exact hW

namespace JoinCoefficientJetBounds

variable {K : Set Space} {T : Set ℝ} {H : ℝ → ℝ}
variable {r : ℕ} {f : ℝ → Space → ℝ} {c : ℝ → ℝ}

/-- The complex physical coefficient minus its exterior constant has compact
spatial support. -/
theorem hasCompactSupport_remainder (hf : JoinCoefficientJetBounds K T H r f c)
    (hK : IsCompact K) {a : ℝ} (ha : a ∈ T) :
    HasCompactSupport (fun x ↦ (f a x : ℂ) - (c a : ℂ)) := by
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro x hx
  by_contra hout
  apply hx
  change (f a x : ℂ) - (c a : ℂ) = 0
  rw [hf.exterior a ha x hout, sub_self]

/-- The hypotheses for the uniform and growing Fourier moments of
`JoinCycleData`, with the same compact set and exterior constant. -/
theorem cycle_jets (hf : JoinCoefficientJetBounds K T H 0 f c)
    (hH : ∀ a ∈ T, H a ∈ Ioc (0 : ℝ) 1) :
    (∀ a ∈ T, ContDiff ℝ ∞ (fun x ↦ (f a x : ℂ))) ∧
    (∀ a ∈ T, ∀ x ∉ K, (f a x : ℂ) = (c a : ℂ)) ∧
    ∃ (M : ℝ) (J : ℕ → ℝ), 0 ≤ M ∧ (∀ n, 0 ≤ J n) ∧
      (∀ a ∈ T, ∀ n ≤ 20, ∀ x, ‖iteratedFDeriv ℝ n (fun y ↦ (f a y : ℂ)) x‖ ≤ M) ∧
      (∀ a ∈ T, ∀ n : ℕ, ∀ x,
        ‖iteratedFDeriv ℝ n (fun y ↦ (f a y : ℂ)) x‖ ≤ J n * H a ^ (-((n : ℝ) / 2))) := by
  obtain ⟨J, hJ, hj⟩ := hf.bound
  let M := ∑ n ∈ Finset.range 21, J n
  refine ⟨fun a ha ↦ Complex.ofRealCLM.contDiff.comp (hf.smooth a ha),
    fun a ha x hx ↦ congrArg Complex.ofReal (hf.exterior a ha x hx),
    ⟨M, J, Finset.sum_nonneg (fun n _ ↦ hJ n), hJ, ?_, ?_⟩⟩
  · intro a ha n hn x
    rw [norm_iteratedFDeriv_complex_ofReal (hf.smooth a ha) (by simp)]
    have hbound : ‖iteratedFDeriv ℝ n (f a) x‖ ≤ J n := by
      simpa only [joinCoefficientJetWeight, joinCoefficientJetLoss, Nat.add_zero, ite_eq_left hn,
        Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one] using hj a ha n x
    exact hbound.trans (Finset.single_le_sum (fun j _ ↦ hJ j) (Finset.mem_range.mpr (by omega)))
  · intro a ha n x
    rw [norm_iteratedFDeriv_complex_ofReal (hf.smooth a ha) (by simp)]
    refine (hj a ha n x).trans (mul_le_mul_of_nonneg_left ?_ (hJ n))
    apply Real.rpow_le_rpow_of_exponent_ge (hH a ha).1 (hH a ha).2
    have hle : joinCoefficientJetLoss 0 n ≤ n := by
      unfold joinCoefficientJetLoss
      split <;> omega
    have hcast : (joinCoefficientJetLoss 0 n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
    linarith only [hcast]

/-- For a compactly supported remainder, the zeroth join density reconstructs
the physical coefficient with its exterior constant restored. -/
theorem cycle_reconstruct (hf : JoinCoefficientJetBounds K T H r f c) (hK : IsCompact K)
    {a : ℝ} (ha : a ∈ T) (x : Space) :
    𝓕⁻ (joinCycleDensity 0 (fun t y ↦ (f t y : ℂ)) (fun t ↦ (c t : ℂ)) a) x +
      (c a : ℂ) = (f a x : ℂ) := by
  apply joinCycleDensity_zero_fourierInv_add_const hK
    (Complex.ofRealCLM.contDiff.comp (hf.smooth a ha))
  exact fun y hy ↦ congrArg Complex.ofReal (hf.exterior a ha y hy)

end JoinCoefficientJetBounds


section TemporalOperators

open MeasureTheory LineDeriv
open scoped ENNReal LineDeriv SchwartzMap

local notation "S" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "e[" i "]" => EuclideanSpace.basisFun (Fin 3) ℝ i

variable (b a : ℝ) (B : ℝ × Space → Space)
  (d : Fin 3 → Fin 3 → ℝ × Space → ℝ) (W : ℝ → Space → ℝ)
  (v : Fin 3 → BackwardBesselCoefficientFamily)

/-- The indexed drift and scalar coefficients reconstruct the actual first
time coefficient in the weak Bessel chart. -/
theorem temporal_t1_join_coefficient_cases
    (hB : ∀ i x, backwardBesselPhysicalCoefficient ((v i).constant a) ((v i).profile a) x =
      (B (a, x) i : ℂ)) (u : L²) :
    let R := fun q : JoinTemporalCoefficient ↦ temporalSliceMul (q.coefficient b B d W a)
    let w := backwardBesselReconstruct 0 u
    (-backwardBesselReconstruct (-2) (backwardBesselWeakAdjointB 0 b v a u)) =
      (∑ i : Fin 3, R (.t1Drift i) (∂_{e[i]} w)) + R .t1Scalar w := by
  have hscalar : JoinTemporalCoefficient.t1Scalar.coefficient b B d W a =
      fun x ↦ (∑ i : Fin 3, temporalSlicePartial i (fun y ↦ B (a, y) i) x) + 2 * b := by
    funext x
    rw [JoinTemporalCoefficient.coefficient, Pi.add_apply, joinDriftDiv, Finset.sum_apply]
  dsimp only
  rw [hscalar]
  simpa only [JoinTemporalCoefficient.coefficient] using temporal_t1_coefficient_cases b a v B hB u

/-- The indexed time-differentiated drift and scalar coefficients reconstruct
the operator-norm time derivative of the first time coefficient. -/
theorem temporal_dt1_join_coefficient_cases
    (hBt : ∀ i x, backwardBesselPhysicalCoefficient
        ((v i).constantDeriv a) ((v i).profileDeriv a) x =
      ((fderiv ℝ B (a, x) (1, 0)) i : ℂ)) (u : L²) :
    let R := fun q : JoinTemporalCoefficient ↦ temporalSliceMul (q.coefficient b B d W a)
    let w := backwardBesselReconstruct 0 u
    backwardBesselReconstruct (-2)
        (backwardBesselLower 1
          (deriv (fun t ↦ (2 : ℂ) • backwardBesselDriftShift 0 b v t) a u)) =
      (∑ i : Fin 3, R (.dt1Drift i) (∂_{e[i]} w)) + R .dt1Scalar w := by
  simpa only [JoinTemporalCoefficient.coefficient] using temporal_dt1_coefficient_cases b a v B hBt u

/-- The indexed transport, metric, and potential coefficients reconstruct the
actual zeroth-time coefficient in the weak Bessel chart. -/
theorem temporal_t2_join_coefficient_cases
    (m : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily) (Vconst : ℂ) (Vprofile : S)
    (hB : ∀ i x, backwardBesselPhysicalCoefficient ((v i).constant a) ((v i).profile a) x =
      (B (a, x) i : ℂ))
    (hBt : ∀ i x, backwardBesselPhysicalCoefficient
        ((v i).constantDeriv a) ((v i).profileDeriv a) x =
      ((fderiv ℝ B (a, x) (1, 0)) i : ℂ))
    (hm : ∀ i j x, backwardBesselPhysicalCoefficient ((m j i).constant a) ((m j i).profile a) x =
      (d i j (a, x) : ℂ))
    (hW : ∀ x, backwardBesselPhysicalCoefficient Vconst Vprofile x = (W a x : ℂ)) (u : L²) :
    let R := fun q : JoinTemporalCoefficient ↦ temporalSliceMul (q.coefficient b B d W a)
    let w := backwardBesselReconstruct 0 u
    backwardBesselReconstruct (-2)
      (backwardBesselLower 1
          (deriv (fun t ↦ (2 : ℂ) • backwardBesselDriftShift 0 b v t) a u) -
        backwardBesselAdjointC 0 b v m a u +
        backwardBesselCoefficient (-2) Vconst Vprofile (backwardBesselLower 2 u)) =
      ((∑ i : Fin 3, R (.t2TimeDrift i) (∂_{e[i]} w)) + R .t2TimeScalar w) +
      ((∑ i : Fin 3, ((∑ j : Fin 3, (R (.t2DriftPartial i j) (∂_{e[j]} w) +
          R (.t2DriftProduct i j) (∂_{e[i]} (∂_{e[j]} w)))) +
        (R (.t2ShiftPartial i) w + R (.t2DriftShift i) (∂_{e[i]} w)))) +
      ((∑ j : Fin 3, R (.t2ShiftDrift j) (∂_{e[j]} w)) + R .t2ShiftSquare w)) -
      (∑ i : Fin 3, ∑ j : Fin 3, (R (.t2MetricPartial i j) (∂_{e[j]} w) +
        R (.t2Metric i j) (∂_{e[i]} (∂_{e[j]} w)))) + R .t2Potential w := by
  simpa only [JoinTemporalCoefficient.coefficient, joinDriftDiv] using
    temporal_t2_coefficient_cases b a v m B d (W a) Vconst Vprofile hB hBt hm hW u

end TemporalOperators

end NLW
