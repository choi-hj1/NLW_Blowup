module

public import NLW.Radial.DirectionalBasicLine
public import NLW.Radial.WavePacketActualTest

import all NLW.Radial.JoinedLinearBasicWave
import all NLW.Radial.WavePacketActualTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The wave test for coefficients with bounded derivatives in the direction of time

Lemma 5.5: in the estimate of order zero the commutator of the additional test with a coefficient
uses only spatial derivatives of the coefficient. The operator `S₀` of Lemma 5.5 acts at each phase
of the torus. Hence `[S₀, c] ∂ₓ` is bounded by the derivatives of `c` along `∂ₓ` and the scaled
rotations, and no derivative on the torus enters. The coefficients here are bounded with their
derivatives of order at most ten along `∂ₓ` and the scaled rotations and with one derivative along
`∂_Ω`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Line[" J "]" => Lp ℝ 2 (smallLineMeasure J)

/-- A test operator for the flows of the averages over both torus directions is a test operator for
the flows of the directional average. -/
theorem SmallTestOperator.directionalBasic {S : ℝ} {ι : Type*}
    {Y : SmallFrame ι (Lp ℝ 2 (smallLineMeasure S))}
    {A : Lp ℝ 2 (smallLineMeasure S) →L[ℝ] Lp ℝ 2 (smallLineMeasure S)} {P : ℝ}
    (h : SmallTestOperator Y (fun j => (smallUnitFlow S j).lpFlow) A P) :
    SmallTestOperator Y (fun j => (smallAuxFlow S 0 j).lpFlow) A P where
  toSmallMultiplier := h.toSmallMultiplier
  lip_aux j := by
    rcases j with _ | v
    · intro t u
      have h₀ (w : Lp ℝ 2 (smallLineMeasure S)) : (smallAuxFlow S 0 none).lpFlow.act t w = w := by
        apply Lp.ext
        filter_upwards [(smallAuxFlow S 0 none).lpFlow_ae t w] with z hz
        rw [hz]
        refine congrArg w (Prod.ext rfl (Prod.ext ?_ rfl))
        change z.2.1 + outerPhaseShift 0 t = z.2.1
        simp [outerPhaseShift]
      rw [h₀, h₀, sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg ((norm_nonneg _).trans h.norm_le) (abs_nonneg t)) (norm_nonneg u)
    · exact h.lip_aux (Sum.inr v)

namespace JoinedParams

variable (q : JoinedParams)

/-- The coefficient `c` has period one, and its derivatives of order at most ten along `∂ₓ` and the
scaled rotations, and its derivative along `∂_Ω`, are at most `b` at the points of the unit sphere.
No derivative transverse to `Ω` is bounded. -/
structure DirectionalBasicTame (c : Smooth) (b : ℝ) : Prop where
  periodic : c ∈ smallPeriodic
  space : ∀ (a : List (Fin 3)) (n : ℕ), a.length + n ≤ 10 → ∀ z : Outer, ‖z.2.2‖ = 1 →
    |(derivationPower joinedSmoothRadial n
      (derivationWord (joinedSmoothLetter q.S) (a.map Sum.inr) c) : Outer → ℝ) z| ≤ b
  time : ∀ z : Outer, ‖z.2.2‖ = 1 → |(q.outerField (some none) c : Outer → ℝ) z| ≤ b

/-- The properties of the operator `S₀` of Lemma 5.5 with the bound of the commutator with a
coefficient by its spatial derivatives: the operator `[S₀, c] ∂ₓ` is at most `s` times the bound of
the derivatives of `c` of order one to ten along `∂ₓ` and the scaled rotations. -/
structure DirectionalWaveOperator (s : ℝ) (S₀ : Line[q.S] →L[ℝ] Line[q.S]) : Prop extends
    q.BasicWaveOperator s S₀ where
  gain_space : ∀ ⦃c : Smooth⦄ ⦃C b : ℝ⦄ (hc : SmallBounded (smallLineFun c) C), 0 ≤ b →
    WavePacketWordBound q.S 10 b c → SmallGain (flowDeriv (smallOuterFlow q.S q.Ω none).lpFlow 0) S₀
      (smallMul (smallLineMeasure q.S) hc) (s * b)

variable {q} {c : Smooth} {b : ℝ}

namespace DirectionalBasicTame

theorem value (h : q.DirectionalBasicTame c b) {z : Outer} (hz : ‖z.2.2‖ = 1) :
    |(c : Outer → ℝ) z| ≤ b := h.space [] 0 (by norm_num) z hz

theorem radial (h : q.DirectionalBasicTame c b) {z : Outer} (hz : ‖z.2.2‖ = 1) :
    |(joinedSmoothRadial c : Outer → ℝ) z| ≤ b := h.space [] 1 (by norm_num) z hz

theorem rotation (h : q.DirectionalBasicTame c b) (k : Fin 3) {z : Outer} (hz : ‖z.2.2‖ = 1) :
    |(joinedSmoothLetter q.S (Sum.inr k) c : Outer → ℝ) z| ≤ b := h.space [k] 0 (by norm_num) z hz

theorem outerField (h : q.DirectionalBasicTame c b) (l : SmallDirection) {z : Outer}
    (hz : ‖z.2.2‖ = 1) : |(q.outerField l c : Outer → ℝ) z| ≤ b := by
  rcases l with _ | _ | k
  · exact h.radial hz
  · exact h.time z hz
  · exact h.rotation k hz

theorem nonneg (h : q.DirectionalBasicTame c b) : 0 ≤ b := by
  obtain ⟨y⟩ : Nonempty UnitSphere :=
    (NormedSpace.sphere_nonempty (E := Space) (x := 0).2 zero_le_one).to_subtype
  exact (abs_nonneg _).trans (h.value (z := (0, 0, (y : Space))) (mem_sphere_zero_iff_norm.1 y.2))

theorem wordBound (h : q.DirectionalBasicTame c b) : WavePacketWordBound q.S 10 b c :=
  fun a _ ha z hz => h.space a.2 a.1 (by rwa [add_comm]) z hz

private theorem lipschitz_vector (h : q.DirectionalBasicTame c b) (v : SmallVector) (t : ℝ)
    (z : SmallLine) : |smallLineFun c ((smallAuxFlow q.S 0 (some v)).map t z) - smallLineFun c z| ≤
      3 * b * |t| := by
  have hd := hasDerivAt_smallExpFlow q.S (contDiff_joinedLinearDescent c z.1 z.2.1) v z.2.2
  have h₁ := lipschitz_of_deriv hd (C := 3 * b) (fun s => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun k _ => ?_)
      ((Finset.sum_const (s := (Finset.univ : Finset (Fin 3))) b).trans_le ?_))
    · rw [scaledAngularWord_joinedLinearDescent, joinedLinearAngular_succ, abs_mul]
      have h₅ : |(v : Space) (k + 2)| ≤ 1 := (Real.norm_eq_abs _ ▸
        PiLp.norm_apply_le (v : Space) (k + 2)).trans (mem_closedBall_zero_iff.1 v.2)
      exact (mul_le_mul h₅ (h.rotation k (z := (_, _, (_ : Space)))
        (mem_sphere_zero_iff_norm.1 (Subtype.property _))) (abs_nonneg _)
          zero_le_one).trans_eq (one_mul b)
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num) t
  rw [(smallExpFlow q.S v).map_zero] at h₁
  exact h₁

/-- A coefficient with bounded derivatives along `∂ₓ`, `∂_Ω` and the rotations is a test operator
for the flows of the directional average. -/
theorem smallTestOperator (h : q.DirectionalBasicTame c b)
    (hc : SmallBounded (smallLineFun c) (q.basicFlowSize * b)) :
    SmallTestOperator (joinedBasicGeometry q.S q.Ω).frame (fun j => (smallAuxFlow q.S 0 j).lpFlow)
      (smallMul (smallLineMeasure q.S) hc) (q.basicFlowSize * b) := by
  have hb := h.nonneg
  have h₁ : b ≤ q.basicFlowSize * b := le_mul_of_one_le_left hb one_le_basicFlowSize
  have h₃ : 3 * b ≤ q.basicFlowSize * b :=
    mul_le_mul_of_nonneg_right (by
      unfold basicFlowSize
      linarith [abs_nonneg q.Ω.1, abs_nonneg q.Ω.2]) hb
  refine smallTestOperator_smallMul (joinedBasicGeometry q.S q.Ω) (smallAuxFlow q.S 0)
    (hb.trans h₁) hc (fun l t z => ?_) fun l t z => ?_
  · exact q.small_lipschitz h.periodic l (fun w hw => (h.outerField l hw).trans h₁) t z
  · rcases l with _ | v
    · have h₄ : (smallAuxFlow q.S 0 none).map t z = z := by
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        change z.2.1 + outerPhaseShift 0 t = z.2.1
        simp [outerPhaseShift]
      rw [h₄, sub_self, abs_zero]
      exact mul_nonneg (hb.trans h₁) (abs_nonneg t)
    · exact (lipschitz_vector h v t z).trans (mul_le_mul_of_nonneg_right h₃ (abs_nonneg t))

end DirectionalBasicTame

/-- A bounded multiple of the operator of the wave test. -/
private theorem DirectionalWaveOperator.smul {s σ σ₀ : ℝ} {S₀ : Line[q.S] →L[ℝ] Line[q.S]}
    (h : q.DirectionalWaveOperator s S₀) (hσ : |σ| ≤ σ₀) :
    q.DirectionalWaveOperator (σ₀ * s) (σ • S₀) where
  toBasicWaveOperator := h.toBasicWaveOperator.smul hσ
  gain_space _ _ _ hc hb hcb u u' hu := by
    rw [smul_apply, smul_apply, map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc σ₀,
      mul_assoc σ₀]
    exact mul_le_mul hσ (h.gain_space hc hb hcb hu) (norm_nonneg _) ((abs_nonneg σ).trans hσ)

end JoinedParams

/-- Section 5.3, Lemma 5.5, for the joined operator: the operator `S₀` of `exists_basicWaveOperator`
with the bound of `[S₀, c] ∂ₓ` by the spatial derivatives of `c`. -/
private theorem exists_directionalWaveOperator {N : ℕ} (hN : 1 ≤ N) (m : ℕ) {cW : ℝ} (hcW : 0 ≤ cW)
    (w : JoinedWaveClass N) : ∃ s ≥ (0 : ℝ), ∃ R₁ ≥ (0 : ℝ), ∀ (q : JoinedParams) {P₁ : Smooth},
      JoinedLinearOrderRange q → q.ε ≤ 1 / 73728 → q.IsWave m cW w P₁ →
      ∃ S₀ : Line[q.S] →L[ℝ] Line[q.S], q.DirectionalWaveOperator s S₀ ∧
        ∀ {F : Smooth}, F ∈ smallPeriodic → ∀ u l : Line[q.S],
          (∀ᵐ z ∂smallLineMeasure q.S, z.1 ∈ q.waveInterval →
            u z = smallLineFun (joinedSmoothRadial F) z) →
          (∀ᵐ z ∂smallLineMeasure q.S, z.1 ∈ q.waveInterval →
            l z = smallLineFun (wavePacketOuterLoad q.Ω q.S F) z) →
          |q.ε * ⟪l, S₀ u⟫_ℝ +
              ∫ z, smallLineFun (joinedSmoothRadial P₁) z * u z ^ 2 ∂smallLineMeasure q.S| ≤
            q.ε * (5 * cW / Real.sqrt N + R₁ * q.ε ^ (1 / 2 : ℝ)) * ‖u‖ ^ 2 := by
  obtain ⟨A, hA₁, hext⟩ := exists_wavePacketExtension
  have hA : ∀ {p : UnitSphere} {R δ : ℝ} {K : Set Space} {e : Smooth}, 1 ≤ R → 0 ≤ δ →
      IsCompact K → (∀ y ∈ K, 2 * ‖wavePacketAngular y‖ ≤ R) → WavePacketWordBound R 10 δ e →
      ∀ θ : OuterTorus, ∃ g, IsWavePacketExtension p R (A * δ) K
        (fun z => smallLineFun e (wavePacketLinePoint θ z)) g := fun hR hδ hK hKR he θ =>
    hext (Θ := joinedLinearTorusRep θ) hR hδ hK hKR he fun _ => rfl
  obtain ⟨P, hP, R₁, hR₁, hop⟩ := exists_joinedWaveOperator hN m hcW w
  let Ω : ℝ × ℝ := (2 * Real.pi)⁻¹ • angularTime N
  have hA₀ : 0 ≤ A := zero_le_one.trans hA₁
  have h₁ : 0 ≤ P * (2 + |Ω.1| + |Ω.2|) := by positivity
  have h₂ : 0 ≤ P * A := by positivity
  refine ⟨P * (2 + |Ω.1| + |Ω.2|) + P * A, by positivity, R₁, hR₁, fun q P₁ hq hε hw => ?_⟩
  have hd := q.one_le_chartRadius
  have hdS := hq.chart_le_S hε
  obtain ⟨n, X, κ, S₀, hS, hform⟩ := hop q hw hd hdS (hq.chart_metric_le hε)
  have h₃ : P * A ≤ P * (2 + |Ω.1| + |Ω.2|) + P * A := le_add_of_nonneg_left h₁
  refine ⟨S₀, ⟨hS.basicWaveOperator hP hA hA₀ hd hdS ?_ h₃, fun c C b hc hb hcb u u' hu =>
    (hS.gain_outer hA hA₀ hd hdS q.Ω hc hb hcb hu).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₃ hb) (norm_nonneg _))⟩, hform⟩
  rw [hw.velocity]
  exact le_add_of_nonneg_right h₂

open JoinedParams in
/-- Section 5.3, Lemma 5.5, with the numbers of the basic estimate. For `|σ| ≤ σ₀` and `|r| ≤ 1`
there is a test operator for the coefficient `r P₁` whose commutators with coefficients are bounded
by spatial derivatives only. The number `s` depends only on `m`, `N`, on the class `w`, on `cW` and
on `σ₀`. The form of `σ r ∂ₓ P₁` is cancelled up to `ε σ₀ (5 cW / √N + R₁ √ε)`. The hypotheses are
the range of the parameters, `ε ≤ 1 / 73728` and the properties `IsWave` of `P₁`, which are not
proved here for a given `P₁`. -/
theorem exists_directionalWaveTest {N : ℕ} (hN : 1 ≤ N) (m : ℕ) {cW : ℝ} (hcW : 0 ≤ cW)
    (w : JoinedWaveClass N) {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) :
    ∃ s ≥ (0 : ℝ), ∃ R₁ ≥ (0 : ℝ), ∀ (q : JoinedParams) {P₁ : Smooth},
      JoinedLinearOrderRange q → q.ε ≤ 1 / 73728 → q.IsWave m cW w P₁ →
      ∀ {σ r : ℝ}, |σ| ≤ σ₀ → |r| ≤ 1 → ∃ S₀ : Line[q.S] →L[ℝ] Line[q.S],
        q.DirectionalWaveOperator s S₀ ∧
        ∀ {p : ℝ} (hb : SmallBounded (smallLineFun (joinedSmoothRadial (r • P₁))) p),
          q.BasicWaveForm hb σ (σ₀ * (5 * cW / Real.sqrt N + R₁ * q.ε ^ (1 / 2 : ℝ))) S₀ := by
  obtain ⟨s, hs, R₁, hR₁, h⟩ := exists_directionalWaveOperator hN m hcW w
  refine ⟨σ₀ * s, mul_nonneg hσ₀ hs, R₁, hR₁, fun q P₁ hq hε hw σ r hσ hr => ?_⟩
  obtain ⟨S₀, hS, hform⟩ := h q hq hε hw
  have hσr : |σ * r| ≤ σ₀ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg σ) hr).trans hσ
  refine ⟨(σ * r) • S₀, hS.smul hσr, fun {p} hb g hg => ?_⟩
  intro U
  have h₁ := hform hg.1 U (testLoad q hg)
    ((lineVec_none_ae _).mono fun z hz _ => hz) ((testLoad_ae hg).mono fun z hz _ => hz)
  have h₂ : ⟪smallMul (smallLineMeasure q.S) hb U, U⟫_ℝ =
      r * ∫ z, smallLineFun (joinedSmoothRadial P₁) z * U z ^ 2 ∂smallLineMeasure q.S := by
    rw [L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [smallMul_ae hb U] with z hz
    rw [hz, Derivation.map_smul]
    change U z * (r * smallLineFun (joinedSmoothRadial P₁) z * U z) = _
    ring
  have h₃ : ⟪testLoad q hg, S₀ U⟫_ℝ = ⟪q.lineVec none (q.small_outerField_inside
      (q.small_outerField_inside hg none) (some none)), S₀ U⟫_ℝ +
        1 / 4 * ∑ k, ⟪q.lineVec none (smallInside_angular q hg k), S₀ U⟫_ℝ := by
    rw [testLoad, inner_add_left, real_inner_smul_left, sum_inner]
  rw [h₃] at h₁
  rw [h₂]
  simp only [smul_apply, real_inner_smul_right, ← Finset.mul_sum]
  set A := ⟪q.lineVec none (q.small_outerField_inside
    (q.small_outerField_inside hg none) (some none)), S₀ U⟫_ℝ
  set B := ∑ k, ⟪q.lineVec none (smallInside_angular q hg k), S₀ U⟫_ℝ
  set I := ∫ z, smallLineFun (joinedSmoothRadial P₁) z * U z ^ 2 ∂smallLineMeasure q.S
  have h₄ : q.ε * (σ * r * A + 1 / 4 * (σ * r * B)) + σ * (r * I) =
      σ * r * (q.ε * (A + 1 / 4 * B) + I) := by ring
  rw [h₄, abs_mul]
  refine (mul_le_mul hσr h₁ (abs_nonneg _) hσ₀).trans_eq ?_
  ring

end NLW
