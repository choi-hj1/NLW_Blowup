module

public import NLW.Acoustic.GraphWavePullback
public import NLW.Acoustic.GraphClosure
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Cauchy blowup from the local graph correction equation -/

public section

open Function Metric Set
open scoped ContDiff

namespace NLW

/-- At a physical point of the inverse chart, the conjugated correction equation
is equivalent to its graph expression. The differentiated fields are the trial
field `A * V` and the weighted correction `D * q`. -/
theorem physical_graph_correction_eq_iff
    {a₀ s₀ R t : ℝ} {x : Space} {ψ phase m H σ V q : ℝ × Space → ℝ} {p : ℕ}
    (htx : (t, x) ∈ physicalGraphTail s₀ R)
    (hphase : ContDiffOn ℝ ∞ phase (physicalGraphTail s₀ R))
    (hmaps : MapsTo (physicalGraphCoordinates phase) (physicalGraphTail s₀ R)
      (Ioi a₀ ×ˢ ball 0 R))
    (hinverse : ∀ z ∈ physicalGraphTail s₀ R,
      physicalGraphMap ψ (physicalGraphCoordinates phase z) = z)
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi a₀ ×ˢ ball 0 R))
    (hm : ContDiffOn ℝ ∞ m (Ioi a₀ ×ˢ ball 0 R))
    (hH : ContDiffOn ℝ ∞ H (Ioi a₀ ×ˢ ball 0 R))
    (hσ : ContDiffOn ℝ ∞ σ (Ioi a₀ ×ˢ ball 0 R))
    (hV : ContDiffOn ℝ ∞ V (Ioi a₀ ×ˢ ball 0 R))
    (hq : ContDiffOn ℝ ∞ q (Ioi a₀ ×ˢ ball 0 R))
    (hslope : ∀ z ∈ Ioi a₀ ×ˢ ball 0 R, phaseGraphSlope 1 ψ z ≠ 0)
    (hmpos : ∀ z ∈ Ioi a₀ ×ˢ ball 0 R, 0 < m z)
    (hHpos : ∀ z ∈ Ioi a₀ ×ˢ ball 0 R, 0 < H z)
    (hσpos : ∀ z ∈ Ioi a₀ ×ˢ ball 0 R, 0 < σ z) :
    let z := physicalGraphCoordinates phase (t, x)
    let A := fun r => (m r / H r) ^ (2 / ((p : ℝ) - 1))
    let D := fun r => A r * σ r ^ (-(1 / 2) : ℝ)
    let Aₚ := physicalAmplitude p (physicalGraphPullback phase m) (physicalGraphPullback phase H)
    let σₚ := physicalGraphPullback phase σ
    let Vₚ := physicalGraphPullback phase V
    let qₚ := physicalGraphPullback phase q
    (physicalConjugatedLinearized p (m z) Aₚ σₚ Vₚ qₚ t x =
        physicalTrialSource p (m z) (H z) Aₚ σₚ Vₚ t x -
          physicalNonlinearRemainder p (H z) (σ z) (V z) (q z)) ↔
      (graphWaveOperator ψ (fun r => D r * q r) z +
          (p : ℝ) * (A z * V z) ^ (p - 1) * (D z * q z)) / (m z ^ 2 * D z) =
        -(σ z ^ (1 / 2 : ℝ) * (H z ^ 2)⁻¹ *
          (H z ^ 2 / (m z ^ 2 * A z) *
            (graphWaveOperator ψ (fun r => A r * V r) z + (A z * V z) ^ p))) -
          physicalNonlinearRemainder p (H z) (σ z) (V z) (q z) := by
  intro z A D Aₚ σₚ Vₚ qₚ
  have hA : ContDiffOn ℝ ∞ A (Ioi a₀ ×ˢ ball 0 R) :=
    contDiffOn_physical_amplitude (m := curry m) (H := curry H) p hm hH hmpos hHpos
  have hD : ContDiffOn ℝ ∞ D (Ioi a₀ ×ˢ ball 0 R) :=
    hA.mul (hσ.rpow_const_of_ne fun r hr => (hσpos r hr).ne')
  have hn := (isOpen_physicalGraphTail (E := Space) s₀ R).mem_nhds htx
  have h₂ : (2 : WithTop ℕ∞) ≤ ∞ := by simp
  have hAₚ : ContDiffAt ℝ 2 (uncurry Aₚ) (t, x) :=
    ((contDiffOn_physicalGraphPullback hA hphase hmaps).contDiffAt hn).of_le h₂
  have hσₚ : ContDiffAt ℝ 2 (uncurry σₚ) (t, x) :=
    ((contDiffOn_physicalGraphPullback hσ hphase hmaps).contDiffAt hn).of_le h₂
  have hqₚ : ContDiffAt ℝ 2 (uncurry qₚ) (t, x) :=
    ((contDiffOn_physicalGraphPullback hq hphase hmaps).contDiffAt hn).of_le h₂
  have hwaveQ := waveOperator_physicalGraphPullback_eq htx hphase hmaps hinverse hψ
    (hD.mul hq) hslope
  have hwaveV := waveOperator_physicalGraphPullback_eq htx hphase hmaps hinverse hψ
    (hA.mul hV) hslope
  rw [physical_conjugated_linearized_eq_wave hAₚ hσₚ (hσpos z (hmaps htx)) hqₚ,
    physicalTrialSource, physicalTrialError]
  change ((waveOperator (physicalGraphPullback phase (fun r => D r * q r)) t x + _) / _ =
    -(_ * _ * (_ * (waveOperator (physicalGraphPullback phase (fun r => A r * V r)) t x + _))) -
      _) ↔ _
  rw [hwaveQ, hwaveV]
  rfl

/-- A smooth correction satisfying the local conjugated equation on the graph
cylinder gives a finite-time forward blowup at the same power, with smooth
compactly supported data and arbitrarily large values near the endpoint. -/
theorem exists_forward_blowup_of_graph_correction_eq
    {p : ℕ} (hp : 1 < p) {a₀ B R : ℝ} (hR : 1 < R)
    {ψ m σ V q : ℝ × Space → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi a₀ ×ˢ ball 0 R))
    (hm : ContDiffOn ℝ ∞ m (Ioi a₀ ×ˢ ball 0 R))
    (hσ : ContDiffOn ℝ ∞ σ (Ioi a₀ ×ˢ ball 0 R))
    (hV : ContDiffOn ℝ ∞ V (Ioi a₀ ×ˢ ball 0 R))
    (hq : ContDiffOn ℝ ∞ q (Ioi a₀ ×ˢ ball 0 R))
    (hbound : ∀ z ∈ Ioi a₀ ×ˢ ball 0 R, |ψ z| ≤ B)
    (hslope : ∀ z ∈ Ioi a₀ ×ˢ ball 0 R, 0 < 1 + fderiv ℝ ψ z (1, 0))
    {δ h c τ C : ℝ} {P : ℝ → ℝ}
    (hδ : 0 < δ) (hh : 0 < h) (hc : 0 < c) (hτ : 0 < τ)
    (hperiod : Periodic P τ) (hP : 0 < P 0) (hC : 0 ≤ C)
    (hmLower : ∀ z ∈ Ioi a₀ ×ˢ ball 0 R, c ≤ Real.exp (-(z.1 + ψ z)) * m z)
    (hσLower : ∀ z ∈ Ioi a₀ ×ˢ ball 0 R, c ≤ σ z)
    (hVAxis : ∀ a > a₀, |V (a, 0) - P (1 / (δ * acousticScale h δ a))| ≤
      C * acousticScale h δ a ^ 2)
    (hqAxis : ∀ a > a₀, |q (a, 0)| ≤ C * h ^ (-20 : ℝ) * Real.exp (-80 * δ * a))
    (heq :
      let H := fun z : ℝ × Space => acousticScale h δ z.1
      let A := fun z => (m z / H z) ^ (2 / ((p : ℝ) - 1))
      let D := fun z => A z * σ z ^ (-(1 / 2) : ℝ)
      ∀ z ∈ Ioi a₀ ×ˢ ball 0 R,
        (graphWaveOperator ψ (fun r => D r * q r) z +
            (p : ℝ) * (A z * V z) ^ (p - 1) * (D z * q z)) / (m z ^ 2 * D z) =
          -(σ z ^ (1 / 2 : ℝ) * (H z ^ 2)⁻¹ *
            (H z ^ 2 / (m z ^ 2 * A z) *
              (graphWaveOperator ψ (fun r => A r * V r) z + (A z * V z) ^ p))) -
            physicalNonlinearRemainder p (H z) (σ z) (V z) (q z)) :
    ∃ (u₀ u₁ : Space → ℝ) (T : ℝ) (u : ℝ → Space → ℝ),
      ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
      ContDiff ℝ ∞ u₁ ∧ HasCompactSupport u₁ ∧
      0 < T ∧ IsForwardSolution p u₀ u₁ T u ∧
      (¬ ∃ (S : ℝ) (v : ℝ → Space → ℝ),
        T < S ∧ IsForwardSolution p u₀ u₁ S v ∧
        ∀ t ∈ Ico 0 T, ∀ x, v t x = u t x) ∧
      (∀ M ε : ℝ, 0 < ε →
        ∃ t ∈ Ico 0 T, T - ε < t ∧ ∃ x, M < |u t x|) := by
  refine exists_forward_blowup_of_graph_correction hp hR hψ hm hσ hV hq hbound hslope
    hδ hh hc hτ hperiod hP hC hmLower hσLower hVAxis hqAxis ?_
  intro phase hphase hright _
  dsimp only
  intro t x htx
  have hmaps : MapsTo (physicalGraphCoordinates phase) (physicalGraphTail (a₀ + B) R)
      (Ioi a₀ ×ˢ ball 0 R) := fun z hz => (hright z hz).1
  have hslope' : ∀ z ∈ Ioi a₀ ×ˢ ball 0 R, phaseGraphSlope 1 ψ z ≠ 0 := by
    intro z hz
    simpa only [phaseGraphSlope, one_mul] using (hslope z hz).ne'
  have hmpos : ∀ z ∈ Ioi a₀ ×ˢ ball 0 R, 0 < m z :=
    fun z hz => pos_of_mul_pos_right (hc.trans_le (hmLower z hz)) (Real.exp_pos _).le
  have hσpos : ∀ z ∈ Ioi a₀ ×ˢ ball 0 R, 0 < σ z :=
    fun z hz => hc.trans_le (hσLower z hz)
  let H := fun z : ℝ × Space => acousticScale h δ z.1
  have hH : ContDiffOn ℝ ∞ H (Ioi a₀ ×ˢ ball 0 R) :=
    contDiffOn_const.mul ((contDiffOn_const.mul contDiffOn_fst).exp)
  have hHpos : ∀ z ∈ Ioi a₀ ×ˢ ball 0 R, 0 < H z :=
    fun _ _ => mul_pos hh (Real.exp_pos _)
  exact (physical_graph_correction_eq_iff (p := p) htx hphase hmaps
    (fun z hz => (hright z hz).2) hψ hm hH hσ hV hq hslope' hmpos hHpos hσpos).2
    (heq _ (hmaps htx))

end NLW

end
