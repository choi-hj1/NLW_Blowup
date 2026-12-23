module

public import NLW.Radial.JoinedCompatibleSpace
public import NLW.Radial.JoinedLocalCoercivity
public import NLW.Acoustic.ShiftedPairedSolver

import all NLW.Radial.JoinedLocalCoercivity
import all NLW.Acoustic.ShiftedPairedSolver
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The joined basic estimate on compatible energy jets

Section 5.4, (5.40). The signed smooth estimate passes through the closure of the smooth solution
graph. The field converges in the compatible energy norm and its right-hand side converges in the
joined source norm. On the range of a bounded radial solver, dense source data give the
corresponding density argument.
-/

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace NLW

section Smooth

variable {a b S τ : ℝ}

local notation "Hx" => JoinedPhysicalShellScalarL2 a b S

/-- Section 5.4, (5.40). The integrated wave test gives the signed inequality before bounding the
pairing by source norms. -/
theorem joined_basic_B_paired_of_integrated_wave_test
    (S₀ W : Hx →L[ℝ] Hx) {U V F MV X L R Q J E hx : Hx}
    {ε lam K B C Cwave rRadial rWave A Ib pb : ℝ} {j m N : ℕ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hlam : 0 < lam) (hK : 1 ≤ K)
    (hC : 0 ≤ C) (hCwave : 0 ≤ Cwave) (hr : 0 ≤ rRadial) (hrw : 0 ≤ rWave)
    (hIb : 0 ≤ Ib)
    (hF : ‖F‖ ≤ (4 * K / ε) * ‖U‖)
    (hX : X = L + R + (-(ε * B)) • U) (heq : hx = X + (Q + J) + E)
    (hbase : ⟪X, U + (MV + (ε * lam) • F)⟫_ℝ - pb ≤ -Ib -
      ε * (7 / 30 * ‖U‖ ^ 2 + (lam / K / 5) * ‖V‖ ^ 2 + (lam / 8) * A ^ 2))
    (hEta : |⟪Q, MV⟫_ℝ| ≤
      C * ε * lam * ‖U‖ ^ 2 + C * ε * (ε * lam / K) * ‖U‖ * ‖V‖)
    (hMass : |⟪Q, (ε * lam) • F⟫_ℝ| ≤ C * ε ^ 2 * lam * ‖U‖ ^ 2)
    (hJ : |⟪J, MV + (ε * lam) • F⟫_ℝ| ≤
      C * ε * lam * ‖U‖ * ‖V‖ + C * ε ^ 2 * lam * ‖U‖ * ‖F‖)
    (hDamp : |B| * ‖S₀‖ ≤ C)
    (hbudget : outerZeroOrderBudget ε lam K C Cwave rRadial rWave m N ≤ 1 / 16) :
    let avg := joinedShellAverage a b S τ
    let T := ε • joinedPairingMultiplier avg S₀ U
    let WU := joinedPairingMultiplier avg W U
    let E₀ := Ib + ε * (‖U‖ ^ 2 + (lam / K) * ‖V‖ ^ 2 + lam * A ^ 2)
    (|⟪L, T⟫_ℝ + ε * ((j : ℝ) + 1 / 2) * ⟪WU, U⟫_ℝ| ≤
      ε * (Cwave * (m + 1) / Real.sqrt N + rWave) * ‖U‖ ^ 2) →
    (|⟪Q + J, U⟫_ℝ - ε * ((j : ℝ) + 1 / 2) * ⟪WU, U⟫_ℝ| ≤
      ε * rRadial * ‖U‖ ^ 2) →
    (|⟪R + (Q + J), T⟫_ℝ| ≤ C * ε ^ 2 * ‖U‖ ^ 2) →
    (|⟪E, U + (MV + (ε * lam) • F) + T⟫_ℝ| ≤ E₀ / 32) →
    (1 / 32) * E₀ ≤ pb - ⟪hx, U + (MV + (ε * lam) • F) + T⟫_ℝ := by
  intro avg T WU E₀ hWave hRad hDiv hErr
  let M := U + (MV + (ε * lam) • F)
  have hdamp : |⟪(-(ε * B)) • U, T⟫_ℝ| ≤ C * ε ^ 2 * ‖U‖ ^ 2 :=
    (abs_inner_joinedShellAverage_damping_le (τ := τ) S₀ ε B U).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hDamp (sq_nonneg ε)) (sq_nonneg ‖U‖))
  have herr : ⟪E, M + T⟫_ℝ ≤ (1 / 16 - 1 / 32) * E₀ :=
    ((le_abs_self _).trans hErr).trans_eq (by ring)
  have h := joined_basic_coercive_of_local_and_wave_test hε.1 hε.2.le hlam hK
    hC hCwave hr hrw hF hIb hbase hRad hWave hEta hMass hJ hdamp hDiv hbudget herr
  have hp := split_joined_source_pairing (M := M) (T := T) hX heq
  change (1 / 32) * E₀ ≤ pb - _ at h
  rw [← hp] at h
  exact h

end Smooth

section Completion

variable {ε ε₀ R a b S : ℝ} {Ω : ℝ × ℝ}
variable {ρb : C(BallForcingDomain R, ℝ)} {ρx : C(UnitSphere, ℝ)}

local notation "Src" => JoinedL2Source R a b S ρb ρx
local notation "Energy" => JoinedPhysicalModalL2 R a b S
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S

private theorem norm_le_of_joinedBasicB_pairing
    (localPair : Src →L[ℝ] Energy →L[ℝ] ℝ)
    (Wf : Src →L[ℝ] Hx) (Wu Pi S₀ : Hx →L[ℝ] Hx) (hPi : ‖Pi‖ ≤ 1)
    {κ : ℝ} (hκ : 0 < κ) (f : Src) (u : Energy)
    (hpair : κ * ‖u‖ ^ 2 ≤ shiftedJoinedPairing (ε := ε) localPair Wf Wu Pi S₀ f u) :
    ‖u‖ ≤ ((‖localPair‖ + |ε| * (‖Wf‖ * (‖S₀‖ * ‖Wu‖))) / κ) * ‖f‖ := by
  let K := ‖localPair‖ + |ε| * (‖Wf‖ * (‖S₀‖ * ‖Wu‖))
  change ‖u‖ ≤ (K / κ) * ‖f‖
  by_cases hz : ‖u‖ = 0
  · rw [hz]
    exact mul_nonneg (div_nonneg (by dsimp only [K]; positivity) hκ.le) (norm_nonneg f)
  have hu : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hz)
  have hh : κ * ‖u‖ * ‖u‖ ≤ K * ‖f‖ * ‖u‖ := by
    rw [mul_assoc κ, ← pow_two]
    exact hpair.trans (shiftedJoinedPairing_le (ε := ε) localPair Wf Wu Pi S₀ hPi f u)
  rw [div_mul_eq_mul_div, le_div_iff₀ hκ, mul_comm ‖u‖ κ]
  exact le_of_mul_le_mul_right hh hu

variable (hR : 0 < R) (hab : a < b)

local notation "Compatible" => joinedCompatibleSpace ε Ω S hR hab
local notation "SmoothJets" =>
  (Submodule.span ℝ (Set.range fun p : JoinedSmoothJetMode R a b => p.jet ε Ω S hR hab))

/-- Section 5.4, (5.40) and Section 5.6. The signed estimate and its energy comparison extend from
finite smooth compatible sums to the closure of their solution graph. Taking `B` to be the full
compatible form with its perturbation gives the a priori estimate for the frozen inverse whenever
its weak solutions belong to this closure. -/
theorem joined_basic_B_on_compatible_of_graph_closure
    (_hε : ε ∈ Ioo 0 ε₀)
    (B : Compatible →L[ℝ] Compatible →L[ℝ] ℝ)
    (rhs : Src →L[ℝ] Compatible →L[ℝ] ℝ)
    (localPair : Src →L[ℝ] Energy →L[ℝ] ℝ)
    (Wf : Src →L[ℝ] Hx) (Wu Pi S₀ : Hx →L[ℝ] Hx) (hPi : ‖Pi‖ ≤ 1)
    (E₀ : Energy → ℝ) (hE₀ : Continuous E₀) {κ : ℝ} (hκ : 0 < κ)
    (hcore : ∀ (f : Src) (u : Compatible), (u : Energy) ∈ SmoothJets → B u = rhs f →
      κ * ‖u‖ ^ 2 ≤ (1 / 32) * E₀ u ∧
        (1 / 32) * E₀ u ≤ shiftedJoinedPairing (ε := ε) localPair Wf Wu Pi S₀ f u)
    {f : Src} {u : Compatible}
    (hu : (f, u) ∈ closure
      {q : Src × Compatible | (q.2 : Energy) ∈ SmoothJets ∧ B q.2 = rhs q.1}) :
    (1 / 32) * E₀ u ≤ shiftedJoinedPairing (ε := ε) localPair Wf Wu Pi S₀ f u ∧
      ‖u‖ ≤ ((‖localPair‖ + |ε| * (‖Wf‖ * (‖S₀‖ * ‖Wu‖))) / κ) * ‖f‖ := by
  let D : Set (Src × Compatible) :=
    {q | (q.2 : Energy) ∈ SmoothJets ∧ B q.2 = rhs q.1}
  let A : Set (Src × Compatible) :=
    {q | κ * ‖q.2‖ ^ 2 ≤ (1 / 32) * E₀ q.2 ∧
      (1 / 32) * E₀ q.2 ≤ shiftedJoinedPairing (ε := ε) localPair Wf Wu Pi S₀ q.1 q.2}
  have hcoe : Continuous (fun q : Src × Compatible => (q.2 : Energy)) :=
    continuous_subtypeVal.comp continuous_snd
  have henergy : Continuous (fun q : Src × Compatible => (1 / 32) * E₀ q.2) :=
    continuous_const.mul (hE₀.comp hcoe)
  have hpair : Continuous (fun q : Src × Compatible =>
      shiftedJoinedPairing (ε := ε) localPair Wf Wu Pi S₀ q.1 q.2) :=
    (continuous_shiftedJoinedPairing (ε := ε) localPair Wf Wu Pi S₀).comp
      (continuous_fst.prodMk hcoe)
  have hleft : Continuous (fun q : Src × Compatible => κ * ‖q.2‖ ^ 2) :=
    continuous_const.mul (continuous_snd.norm.pow 2)
  have hclosed : IsClosed A :=
    (isClosed_le hleft henergy).inter (isClosed_le henergy hpair)
  have hsub : D ⊆ A := by
    intro q hq
    change (q.2 : Energy) ∈ SmoothJets ∧ B q.2 = rhs q.1 at hq
    exact hcore q.1 q.2 hq.1 hq.2
  have hlimit : (f, u) ∈ A := closure_minimal hsub hclosed hu
  change κ * ‖u‖ ^ 2 ≤ (1 / 32) * E₀ u ∧
    (1 / 32) * E₀ u ≤ shiftedJoinedPairing (ε := ε) localPair Wf Wu Pi S₀ f u at hlimit
  exact ⟨hlimit.2, norm_le_of_joinedBasicB_pairing localPair Wf Wu Pi S₀ hPi hκ
    f (u : Energy) (hlimit.1.trans hlimit.2)⟩

/-- Section 5.4, (5.40) on the range of the shifted radial solver. A dense source set whose radial
solutions are finite smooth compatible sums gives the source-space bound for every regularization
index. -/
theorem joined_basic_B_bound_on_shifted_solver
    {ι J : Type*} (_hε : ε ∈ Ioo 0 ε₀)
    (test : J → Energy →L[ℝ] ℝ)
    (G : Src →L[ℝ] joinedDirichletEnergy test (joinedPhysicalModalTrace hab))
    (B : ι → Energy →L[ℝ] Src)
    (localPair : Src →L[ℝ] Energy →L[ℝ] ℝ)
    (Wf : Src →L[ℝ] Hx) (Wu S₀ : Hx →L[ℝ] Hx)
    (Pi : ι → Hx →L[ℝ] Hx) (hPi : ∀ i, ‖Pi i‖ ≤ 1)
    {Dsrc : Set Src} (hDsrc : Dense Dsrc)
    (hjet : ∀ g ∈ Dsrc, (G g : Energy) ∈ SmoothJets)
    {κ : ℝ} (hκ : 0 < κ)
    (hcore : ∀ i g, (G g : Energy) ∈ SmoothJets →
      κ * ‖(G g : Energy)‖ ^ 2 ≤ shiftedJoinedPairing (ε := ε)
        localPair Wf Wu (Pi i) S₀ (g + B i (G g)) (G g)) :
    ∀ i g, ‖(G g : Energy)‖ ≤
      ((‖localPair‖ + |ε| * (‖Wf‖ * (‖S₀‖ * ‖Wu‖))) / κ) * ‖g + B i (G g)‖ := by
  intro i g
  let K := (‖localPair‖ + |ε| * (‖Wf‖ * (‖S₀‖ * ‖Wu‖))) / κ
  have hG : Continuous (fun f : Src => (G f : Energy)) :=
    continuous_subtypeVal.comp G.continuous
  have hclosed : IsClosed {f : Src | ‖(G f : Energy)‖ ≤ K * ‖f + B i (G f)‖} :=
    isClosed_le hG.norm
      (continuous_const.mul (continuous_id.add ((B i).continuous.comp hG)).norm)
  exact closure_minimal
    (fun f hf => norm_le_of_joinedBasicB_pairing localPair Wf Wu (Pi i) S₀
      (hPi i) hκ (f + B i (G f)) (G f) (hcore i f (hjet f hf)))
    hclosed (hDsrc g)

end Completion

end NLW
