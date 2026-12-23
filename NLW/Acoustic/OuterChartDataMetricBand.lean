module

public import NLW.Acoustic.OuterChartDataGrowth
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The metric term on the moving graphs

Section 3.3, (3.24), and Section 4.3. The metric term is the operator in the difference between the
flat and the spherical angular operator. For a potential, such as the transition approximation,
restricted to the graphs, the metric term divided by `r²` has derivatives of polynomial growth in `1
/ ε`, under the hypotheses of `outerChartMetricPart_growth`. Here `r` is the chart radius. The
derivatives at a fixed null height are computed from the restrictions to the graphs by the chain
rule.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

/-- The operator which multiplies `J⁻²` in the difference between the flat and the
spherical angular operator, in the outgoing chart coordinates `(κ, y, θ)`. -/
@[expose] noncomputable def outerChartMetricPart (F : OuterFrame) (e : ℝ)
    (G : OuterChartPoint → ℝ) (p : OuterChartPoint) : ℝ :=
  p.2.1.1 ^ 2 * outerDir (F.Y e 0) (outerDir (F.Y e 0) G) p +
    p.2.1.1 * p.2.1.2 * (outerDir (F.Y e 0) (outerDir (F.Y e 1) G) p +
      outerDir (F.Y e 1) (outerDir (F.Y e 0) G) p) +
    p.2.1.2 ^ 2 * outerDir (F.Y e 1) (outerDir (F.Y e 1) G) p +
    2 * e * (p.2.1.1 * outerDir (F.Y e 0) G p + p.2.1.2 * outerDir (F.Y e 1) G p)

/-- The chain rule on the graph `κ = 1 + e² A` for tangential derivatives. -/
theorem outerDir_heightPoint {f A : OuterChartPoint → ℝ} {e : ℝ} {q : OuterChartPoint}
    (hf : DifferentiableAt ℝ f (outerChartHeightPoint e A q)) (hA : DifferentiableAt ℝ A q)
    (v : InwardTraceParameters) : outerDir v (fun q ↦ f (outerChartHeightPoint e A q)) q =
      outerDir v f (outerChartHeightPoint e A q) +
        e ^ 2 * outerDir v A q * fderiv ℝ f (outerChartHeightPoint e A q) (1, 0) := by
  have h₁ : HasFDerivAt (outerChartHeightPoint e A)
      (((e ^ 2) • fderiv ℝ A q).prod (ContinuousLinearMap.snd ℝ ℝ InwardTraceParameters)) q :=
    ((hA.hasFDerivAt.const_mul (e ^ 2)).const_add 1).prodMk hasFDerivAt_snd
  have h₂ := (hf.hasFDerivAt.comp q h₁).fderiv
  change fderiv ℝ (f ∘ outerChartHeightPoint e A) q (0, v) = _
  rw [h₂]
  change fderiv ℝ f (outerChartHeightPoint e A q) (e ^ 2 * fderiv ℝ A q (0, v), v) = _
  have h₃ : ((e ^ 2 * fderiv ℝ A q (0, v), v) : OuterChartPoint) =
      (0, v) + (e ^ 2 * fderiv ℝ A q (0, v)) • ((1, 0) : OuterChartPoint) := by
    refine Prod.ext ?_ ?_
    · change _ = 0 + _ * (1 : ℝ)
      ring
    · change v = v + _ • (0 : InwardTraceParameters)
      rw [smul_zero, add_zero]
  rw [h₃, map_add, map_smul, smul_eq_mul]
  rfl

private theorem outerDir_congr_on {f g : OuterChartPoint → ℝ} {U : Set OuterChartPoint}
    (hU : IsOpen U) (h : EqOn f g U) (v : InwardTraceParameters) {q : OuterChartPoint}
    (hq : q ∈ U) : outerDir v f q = outerDir v g q :=
  DFunLike.congr_fun (h.eventuallyEq_of_mem (hU.mem_nhds hq)).fderiv_eq _

private theorem dir_differentiable {G : OuterChartPoint → ℝ} {p : OuterChartPoint}
    (hG : ContDiffAt ℝ ∞ G p) (d : OuterChartPoint) :
    DifferentiableAt ℝ (fun p ↦ fderiv ℝ G p d) p :=
  ((hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)

/-- The radial derivative of a tangential derivative is half the tangential derivative
of the velocity. -/
private theorem radial_outerDir {G : OuterChartPoint → ℝ} {p : OuterChartPoint}
    (hG : ContDiffAt ℝ ∞ G p) (v : InwardTraceParameters) :
    fderiv ℝ (outerDir v G) p (1, 0) = 1 / 2 * outerDir v (OuterProfile.radialVelocity G) p := by
  have hD : DifferentiableAt ℝ (fderiv ℝ G) p :=
    (hG.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h₁ (d d' : OuterChartPoint) : fderiv ℝ (fun p ↦ fderiv ℝ G p d) p d' =
      fderiv ℝ (fderiv ℝ G) p d' d :=
    DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ ℝ d).hasFDerivAt.comp p
      hD.hasFDerivAt).fderiv d'
  have h₂ : outerDir v (OuterProfile.radialVelocity G) p =
      2 * fderiv ℝ (fun p ↦ fderiv ℝ G p (1, 0)) p (0, v) := by
    unfold outerDir inwardTraceDirectional OuterProfile.radialVelocity
    rw [fderiv_const_mul (dir_differentiable hG _)]
    rfl
  change fderiv ℝ (fun p ↦ fderiv ℝ G p (0, v)) p (1, 0) = _
  rw [h₂, h₁, h₁, (hG.isSymmSndFDerivAt (by simp)).eq]
  ring

variable {P : Type*} {F : OuterFrame} {ε : P → ℝ} {Y : P → Set (ℝ × ℝ)} {R : ℝ}
  {A V Φ W Gl : P → OuterChartPoint → ℝ}

/-- The coordinates of the slow position divided by the radius of the chart. -/
private theorem coord_bounded {r : P → ℝ} (hr : ∀ i, 1 ≤ r i)
    (hYr : ∀ i, ∀ y ∈ Y i, y.1 ^ 2 + y.2 ^ 2 ≤ r i ^ 2) :
    OuterChartBandBounded R Y (fun i q ↦ (r i)⁻¹ * q.2.1.1) ∧
      OuterChartBandBounded R Y (fun i q ↦ (r i)⁻¹ * q.2.1.2) := by
  have key (L : OuterChartPoint →L[ℝ] ℝ)
      (hL : ∀ i, ∀ q ∈ outerChartBand R (Y i), L q ^ 2 ≤ q.2.1.1 ^ 2 + q.2.1.2 ^ 2) :
      OuterChartBandBounded R Y fun i q ↦ (r i)⁻¹ * L q := fun n ↦ by
    have hr₀ (i : P) : 0 < r i := zero_lt_one.trans_le (hr i)
    refine (OuterChartJetSlope.linear (fun i ↦ (r i)⁻¹ • L) (C := ‖L‖) fun i ↦ ?_).bounded
      (C := 1) fun i q hq ↦ ?_
    · rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (hr₀ i)).le]
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (hr i))
    · change |(r i)⁻¹ * L q| ≤ 1
      rw [abs_mul, abs_of_pos (inv_pos.mpr (hr₀ i)), inv_mul_le_iff₀ (hr₀ i), mul_one]
      exact abs_le_of_sq_le_sq ((hL i q hq).trans (hYr i _ hq.2)) (hr₀ i).le
  let S := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ InwardTraceParameters)
  refine ⟨key ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp S) fun i q _ ↦ ?_,
    key ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp S) fun i q _ ↦ ?_⟩
  · change q.2.1.1 ^ 2 ≤ _
    linarith [sq_nonneg q.2.1.2]
  · change q.2.1.2 ^ 2 ≤ _
    linarith [sq_nonneg q.2.1.1]

/-- Section 3.3, (3.24). On the graphs `κ = 1 + ε² A` over the bands, the metric term of a potential
`Gl` which is smooth there, divided by the square of the radius `r ≥ 1` of the chart, has
derivatives of polynomial growth in `1 / ε`, if this holds for the restriction `Φ` of the potential,
and if the graph, the velocity `V` and its radial derivative `W` on the graphs are bounded with all
derivatives. -/
theorem outerChartMetricPart_growth (hY : ∀ i, IsOpen (Y i)) (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1)
    (hA : OuterChartBandBounded R Y A) (hV : OuterChartBandBounded R Y V)
    (hW : OuterChartBandBounded R Y W) (hΦ : OuterChartBandGrowth R ε Y Φ)
    (hs : ∀ i, ∀ q ∈ outerChartBand R (Y i),
      ContDiffAt ℝ ∞ (Gl i) (outerChartHeightPoint (ε i) (A i) q))
    (hΦe : ∀ i, ∀ q ∈ outerChartBand R (Y i), Gl i (outerChartHeightPoint (ε i) (A i) q) = Φ i q)
    (hVe : ∀ i, ∀ q ∈ outerChartBand R (Y i),
      OuterProfile.radialVelocity (Gl i) (outerChartHeightPoint (ε i) (A i) q) = V i q)
    (hWe : ∀ i, ∀ q ∈ outerChartBand R (Y i), fderiv ℝ (OuterProfile.radialVelocity (Gl i))
      (outerChartHeightPoint (ε i) (A i) q) (1, 0) = W i q)
    {r : P → ℝ} (hr : ∀ i, 1 ≤ r i) (hYr : ∀ i, ∀ y ∈ Y i, y.1 ^ 2 + y.2 ^ 2 ≤ r i ^ 2) :
    OuterChartBandGrowth R ε Y fun i q ↦ (r i ^ 2)⁻¹ *
      outerChartMetricPart F (ε i) (Gl i) (outerChartHeightPoint (ε i) (A i) q) := by
  have hb (v : Fin 2) (i : P) : ‖((0, F.Y (ε i) v) : OuterChartPoint)‖ ≤ outerChartFrameSize F := by
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    exact (norm_outerFrame_le F (hε i).1.le (hε i).2).2 v
  have ho (i : P) := isOpen_outerChartBand (R := R) (hY i)
  have hd {f : P → OuterChartPoint → ℝ} (hf : OuterChartBandGrowth R ε Y f) (i : P)
      {q : OuterChartPoint} (hq : q ∈ outerChartBand R (Y i)) : DifferentiableAt ℝ (f i) q :=
    ((hf.smooth hε i).contDiffAt ((ho i).mem_nhds hq)).differentiableAt (by simp)
  have he₂ : ∀ i, |ε i ^ 2| ≤ 1 := fun i ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (hε i).1.le (hε i).2
  let a (v : Fin 2) : P → OuterChartPoint → ℝ := fun i q ↦ ε i ^ 2 * outerDir (F.Y (ε i) v) (A i) q
  have ha (v : Fin 2) : OuterChartBandBounded R Y (a v) :=
    (hA.dir hY (hb v)).const_mul hY he₂
  have hhalf : OuterChartBandBounded R Y fun (_ : P) (_ : OuterChartPoint) ↦ (1 / 2 : ℝ) :=
    outerChartBandBounded_const (C := 1) fun _ ↦ by norm_num
  let φ (v : Fin 2) : P → OuterChartPoint → ℝ := fun i q ↦
    outerDir (F.Y (ε i) v) (Φ i) q - a v i q * (1 / 2 * V i q)
  have hφ (v : Fin 2) : OuterChartBandGrowth R ε Y (φ v) :=
    (hΦ.dir hY hε (hb v)).sub hY hε ((ha v).mul hY (hhalf.mul hY hV)).growth
  have hφe (v : Fin 2) (i : P) {q : OuterChartPoint} (hq : q ∈ outerChartBand R (Y i)) :
      outerDir (F.Y (ε i) v) (Gl i) (outerChartHeightPoint (ε i) (A i) q) = φ v i q := by
    have h₁ := outerDir_heightPoint ((hs i q hq).differentiableAt (by simp))
      (hd hA.growth i hq) (F.Y (ε i) v)
    have h₂ : outerDir (F.Y (ε i) v) (fun q ↦ Gl i (outerChartHeightPoint (ε i) (A i) q)) q =
        outerDir (F.Y (ε i) v) (Φ i) q := outerDir_congr_on (ho i) (hΦe i) _ hq
    have h₃ : fderiv ℝ (Gl i) (outerChartHeightPoint (ε i) (A i) q) (1, 0) = 1 / 2 * V i q := by
      rw [← hVe i q hq]
      unfold OuterProfile.radialVelocity
      ring
    rw [h₂, h₃] at h₁
    change _ = _ - _ * _
    linear_combination -h₁
  let ψ (v : Fin 2) : P → OuterChartPoint → ℝ := fun i q ↦
    1 / 2 * (outerDir (F.Y (ε i) v) (V i) q - a v i q * W i q)
  have hψ (v : Fin 2) : OuterChartBandBounded R Y (ψ v) :=
    hhalf.mul hY ((hV.dir hY (hb v)).sub hY ((ha v).mul hY hW))
  have hψe (v : Fin 2) (i : P) {q : OuterChartPoint} (hq : q ∈ outerChartBand R (Y i)) :
      fderiv ℝ (outerDir (F.Y (ε i) v) (Gl i)) (outerChartHeightPoint (ε i) (A i) q) (1, 0) =
        ψ v i q := by
    have h₁ : DifferentiableAt ℝ (OuterProfile.radialVelocity (Gl i))
        (outerChartHeightPoint (ε i) (A i) q) := (dir_differentiable (hs i q hq) _).const_mul 2
    have h₂ := outerDir_heightPoint h₁ (hd hA.growth i hq) (F.Y (ε i) v)
    have h₃ : outerDir (F.Y (ε i) v) (fun q ↦ OuterProfile.radialVelocity (Gl i)
        (outerChartHeightPoint (ε i) (A i) q)) q = outerDir (F.Y (ε i) v) (V i) q :=
      outerDir_congr_on (ho i) (hVe i) _ hq
    rw [h₃, hWe i q hq] at h₂
    rw [radial_outerDir (hs i q hq)]
    change _ = 1 / 2 * (_ - _ * _)
    linear_combination -(1 / 2) * h₂
  let S (u v : Fin 2) : P → OuterChartPoint → ℝ := fun i q ↦
    outerDir (F.Y (ε i) u) (φ v i) q - a u i q * ψ v i q
  have hS (u v : Fin 2) : OuterChartBandGrowth R ε Y (S u v) :=
    ((hφ v).dir hY hε (hb u)).sub hY hε ((ha u).mul hY (hψ v)).growth
  have hSe (u v : Fin 2) (i : P) {q : OuterChartPoint} (hq : q ∈ outerChartBand R (Y i)) :
      outerDir (F.Y (ε i) u) (outerDir (F.Y (ε i) v) (Gl i))
        (outerChartHeightPoint (ε i) (A i) q) = S u v i q := by
    have h₁ := outerDir_heightPoint (dir_differentiable (hs i q hq) (0, F.Y (ε i) v))
      (hd hA.growth i hq) (F.Y (ε i) u)
    have h₂ : outerDir (F.Y (ε i) u) (fun q ↦ outerDir (F.Y (ε i) v) (Gl i)
        (outerChartHeightPoint (ε i) (A i) q)) q = outerDir (F.Y (ε i) u) (φ v i) q :=
      outerDir_congr_on (ho i) (fun q hq ↦ hφe v i hq) _ hq
    have h₃ := hψe v i hq
    change fderiv ℝ (fun p ↦ fderiv ℝ (Gl i) p (0, F.Y (ε i) v)) _ (1, 0) = _ at h₃
    change outerDir _ (fun q ↦ outerDir (F.Y (ε i) v) (Gl i) _) q =
      outerDir _ (outerDir (F.Y (ε i) v) (Gl i)) _ + _ * _ at h₁
    rw [h₂, h₃] at h₁
    change _ = _ - _ * _
    linear_combination -h₁
  obtain ⟨hy₁, hy₂⟩ := coord_bounded (R := R) hr hYr
  have hr₁ : ∀ i, |2 * ε i * (r i)⁻¹| ≤ 2 := fun i ↦ by
    have h₁ := inv_le_one_of_one_le₀ (hr i)
    have h₂ := inv_pos.mpr (zero_lt_one.trans_le (hr i))
    have h₃ : ε i * (r i)⁻¹ ≤ 1 := (mul_le_of_le_one_left h₂.le (hε i).2).trans h₁
    rw [abs_of_pos (mul_pos (mul_pos two_pos (hε i).1) h₂), mul_assoc]
    linarith
  have hc : OuterChartBandBounded R Y fun i _ ↦ 2 * ε i * (r i)⁻¹ :=
    outerChartBandBounded_const hr₁
  refine ((((((hy₁.mul hY hy₁).growth.mul hY (hS 0 0)).add hY hε
    ((hy₁.mul hY hy₂).growth.mul hY ((hS 0 1).add hY hε (hS 1 0)))).add hY hε
      ((hy₂.mul hY hy₂).growth.mul hY (hS 1 1))).add hY hε
        (hc.growth.mul hY ((hy₁.growth.mul hY (hφ 0)).add hY hε
          (hy₂.growth.mul hY (hφ 1)))))).congr hY fun i q hq ↦ ?_
  unfold outerChartMetricPart
  rw [hSe 0 0 i hq, hSe 0 1 i hq, hSe 1 0 i hq, hSe 1 1 i hq, hφe 0 i hq, hφe 1 i hq]
  have h₁ : (outerChartHeightPoint (ε i) (A i) q).2 = q.2 := rfl
  rw [h₁, ← inv_pow]
  ring

end NLW
