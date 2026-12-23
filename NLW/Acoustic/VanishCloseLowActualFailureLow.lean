module

public import NLW.Acoustic.FinalAssemblySequences
public import NLW.Acoustic.VanishCloseBasicNullFailure
public import NLW.Acoustic.VanishCloseLowActualFailureTests
public import NLW.Acoustic.VanishCloseLowActualMembers
public import NLW.Acoustic.VanishCloseMeasureTransportFailure

import NLW.Acoustic.VanishCloseLowActualAssemble
import NLW.Acoustic.VanishCloseLowActualFailureMatch
import NLW.Acoustic.VanishCloseLowActualFailureNull
import NLW.Acoustic.VanishCloseLowActualLow
import NLW.Acoustic.VanishCloseLowActualShiftPair
import NLW.Acoustic.VanishCloseLowActualSlowCompare
import NLW.Acoustic.VanishCloseLowActualSlowNull
import NLW.Acoustic.VanishCloseLowActualSlowPair
import NLW.Acoustic.VanishCloseSymbolsSupport
import all NLW.Scalar.AdjointCoercivity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The low system along a failure sequence

Lemma 8.7, Lemma 8.11 and (7.1), and Section 8.11, Corollary 7.2. The measures of a failure sequence
belong to the metric root of the displacement and to the velocity with the cutoff at `H Λ ≈ 1`. The
low system is used for the displacement and the velocity with the cutoff at a lower level, along a
further subsequence. Both families have the same limits above a small bound of the covectors, and no
position mass below it, since the low norm of the sequence tends to zero.

* `exists_lowActual_failure`: the input `FinalAssemblyFailureLow`, if the tests of the sequence, translated to the later of the
  two origins of time, are actual members.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace NNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "PS" => ℝ × WeylPhaseAmbient × Space
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Metric₃" => (WeylPhaseAmbient × Space → Space →L[ℝ] Space)
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- Two translations in time. -/
private theorem rebase_comp (s a c : ℝ) (hc : c = s + a) :
    (adjointTimeRebase s : CT → CT) ∘ adjointTimeRebase a = adjointTimeRebase c := by
  funext x
  simp only [comp_apply, adjointTimeRebase_apply]
  exact Prod.ext (by change x.1 + a + s = x.1 + c; rw [hc]; ring) rfl

/-- A level of the slot below the bound of the low norm. -/
private theorem exists_slot_level {q₀ : ℝ} (hq₀ : 0 < q₀) : ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ < 1 ∧ s₀ / (1 - s₀) < q₀ := by
  have h2q : 0 < 2 + q₀ := by linarith only [hq₀]
  refine ⟨q₀ / (2 + q₀), div_pos hq₀ h2q, (div_lt_one h2q).mpr (by linarith only), ?_⟩
  have h₁ : 1 - q₀ / (2 + q₀) = 2 / (2 + q₀) := by
    rw [eq_div_iff h2q.ne', sub_mul, div_mul_cancel₀ _ h2q.ne']
    ring
  rw [h₁, div_div_div_cancel_right₀ h2q.ne']
  exact half_lt_self hq₀

/-- A level of the cutoff of the velocity. -/
private theorem exists_cutoff_level {β β' M : ℝ} (hβ : 0 < β) (hβ' : 0 < β') (hM : 0 < M) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ 4 * η ≤ β ∧ η * M ≤ β' := by
  refine ⟨min (min 1 (β / 4)) (β' / M), lt_min (lt_min one_pos (by linarith only [hβ])) (div_pos hβ' hM),
    (min_le_left _ _).trans (min_le_left _ _), ?_, (le_div_iff₀ hM).1 (min_le_right _ _)⟩
  linarith only [show min (min 1 (β / 4)) (β' / M) ≤ β / 4 from (min_le_left _ _).trans (min_le_right _ _)]

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ} {Bcomp : Metric₃}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)} {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer ho rate L₁ L₂ Bcomp F g)

include S

/-- The slow pairings of a member do not change if the origin of time is moved to the later of the two times. -/
private theorem slowPairing_start {Bd : ℕ → Fin 3 → CT → ℝ}
    (hBd : ∀ m i x, Bd m i x = (F (S.h m)).B δ 0 1 (S.k m) 0 i
      (adjointTimeRebase (S.lowActualStart m - S.s m) x)) (η : ℝ) (σ : ℕ → ℕ) (j : Fin 4)
    (q : WeylTestAmbient → ℝ) (n : ℕ) :
    vanishCloseLowSlowPairing ho Bcomp (fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (σ n)))
      (fun n ↦ carrierScale (S.k (σ n)) δ) (fun n ↦ weylLpPolarization (rowsBracketField (S.v (σ n)))
        (vanishClosePositiveTransport η (carrierScale (S.k (σ n)) δ) ((F (S.h (σ n))).B δ 0 1 (S.k (σ n)) 0)
          (S.v (σ n))) j) q n =
    vanishCloseLowSlowPairing ho Bcomp (fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (S.lowActualStart (σ n)))
      (fun n ↦ carrierScale (carrierScale (S.h (σ n)) δ (S.lowActualStart (σ n))) δ)
      (fun n ↦ weylLpPolarization
        (rowsBracketField (levelCoordinateTest (S.u (σ n)) ∘ adjointTimeRebase (S.lowActualStart (σ n))))
        (vanishClosePositiveTransport η (carrierScale (carrierScale (S.h (σ n)) δ (S.lowActualStart (σ n))) δ)
          (Bd (σ n)) (levelCoordinateTest (S.u (σ n)) ∘ adjointTimeRebase (S.lowActualStart (σ n)))) j) q n := by
  have e₀ (m : ℕ) : S.lowActualStart m = S.s m + (S.lowActualStart m - S.s m) := (add_sub_cancel _ _).symm
  have e₁ (m : ℕ) : carrierScale (S.k m) δ (S.lowActualStart m - S.s m) =
      carrierScale (S.h m) δ (S.lowActualStart m) := by
    unfold GraphJoinFailureSequence.k carrierScale
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have e₂ (m : ℕ) : S.v m ∘ adjointTimeRebase (S.lowActualStart m - S.s m) =
      levelCoordinateTest (S.u m) ∘ adjointTimeRebase (S.lowActualStart m) := by
    change (levelCoordinateTest (S.u m) ∘ adjointTimeRebase (S.s m)) ∘ _ = _
    rw [comp_assoc, rebase_comp _ _ _ (e₀ m)]
  have e₃ (m : ℕ) : (fun i ↦ (F (S.h m)).B δ 0 1 (S.k m) 0 i ∘
      adjointTimeRebase (S.lowActualStart m - S.s m)) = Bd m :=
    funext fun i ↦ funext fun x ↦ (hBd m i x).symm
  have h := vanishCloseLowSlowPairing_basic_shift ho Bcomp rate L₁ L₂ δ η (s := fun n ↦ S.s (σ n))
    (a := fun n ↦ S.lowActualStart (σ n) - S.s (σ n)) (c := fun n ↦ S.lowActualStart (σ n))
    (fun n ↦ e₀ _) (fun n ↦ S.k (σ n)) (fun n ↦ (F (S.h (σ n))).B δ 0 1 (S.k (σ n)) 0)
    (fun n ↦ S.v (σ n)) j q n
  simp only [e₁, e₂, e₃] at h
  exact h.symm

/-- The measures of the sequence are carried by unit directions, by the closed ball of the sources and by the faces. -/
private theorem ae_sign_limits (hball : ∀ᵐ x ∂(S.μPlus + S.μMinus), ‖x.val.2.1‖ ≤ outer) :
    (∀ᵐ x ∂S.μPlus, (‖x.val.2.2.1‖ = 1 ∧ ‖x.val.2.1‖ ≤ outer) ∧ (x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1)) ∧
      ∀ᵐ x ∂S.μMinus, (‖x.val.2.2.1‖ = 1 ∧ ‖x.val.2.1‖ ≤ outer) ∧
        (x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1) := by
  have hs (j : Fin 4) : ∀ᵐ x ∂S.μ j, ‖x.val.2.2.1‖ = 1 ∧ ‖x.val.2.1‖ ≤ outer :=
    (S.vanishClose_ae_unit_direction_limit j).and (S.ae_ball_limits hball j)
  refine ae_add_measure_iff.mp (Eventually.and ?_ S.ae_faces_sign)
  rw [S.plus_add_minus]
  exact Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨hs 0, hs 1⟩) _

/-- The current is the third polarization minus half of the total mass. -/
private theorem sign_sum : S.μPlus + (1 / 2 : ℝ≥0) • (S.μ 0 + S.μ 1) = S.μMinus + (1 / 2 : ℝ≥0) • S.μ 3 := by
  have h₃ : (1 / 2 : ℝ≥0) • S.μ 3 = S.μPlus + S.μPlus := by
    rw [S.plus_eq, ← add_smul]
    congr 1
    rw [← NNReal.coe_inj]
    push_cast
    norm_num
  rw [← S.plus_add_minus, h₃]
  abel

end GraphJoinFailureSequence

/-- Lemma 8.11, for a failure sequence. The hypotheses on the sequence are its form
`MeasureTransportRootData` with the comparison metric and the limiting metric, the uniform bounds
`BasicNullFamily` of the metrics, the support of the sign measures, and that its tests, translated
to the later of the two origins of time, are actual members with the drift `Bd` of the sequence. The
exponent is odd and above a numerical bound. -/
theorem exists_lowActual_failure :
    ∃ p₀ : ℕ, 2 ≤ p₀ ∧ ∀ {p : ℕ} {P g : ℝ → ℝ}, p₀ ≤ p → Odd p → (hPc : Continuous P) → (hgc : Continuous g) →
      (∀ θ, HasDerivAt P (g θ) θ) → (∀ θ, HasDerivAt g (-(P θ ^ p)) θ) →
      0 < P 0 → Function.Even P → Function.Antiperiodic P Real.pi →
      ∀ {δ h₀ c₀ c₁ a outer r r₁ κ κ₂ κ₃ β₀ B₀ J D C₁ L₁ L₂ K₀ K₁ : ℝ} {K K₂ : Set Space} {y₀ : Space} {n₀ : ℕ}
        {ho : 0 < outer} {rate : ℝ × ℝ} {Bcomp : Metric₃} {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
        {g' : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ} (L : GraphJoinPlateauLimitSymbols (outer + 1))
        (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer ho rate L₁ L₂ Bcomp F g')
        {E E' : ℕ → ℝ → Space → Mat} {e e' : ℕ → ℝ → Space → Space} {Θ : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle}
        {Bd : ℕ → Fin 3 → CT → ℝ} {G : ℕ → Fin 3 → Fin 3 → CT → ℝ} {W : ℕ → CT → ℝ} {T : ℕ → Set ℝ}
        {M : ℕ → Fin 3 → Fin 3 → CT → ℝ},
        0 < δ → 0 ≤ c₀ →
        MeasureTransportRootData outer κ β₀ r δ Bcomp (fun x ↦ L.b (L.p₀, graphJoinChartPhase x.1, x.2))
          (fun n ↦ S.k (S.σ (n + n₀))) (fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (S.σ (n + n₀)))) T
          (fun n ↦ (F (S.h (S.σ (n + n₀)))).B δ 0 1 (S.k (S.σ (n + n₀))) 0) M
          (fun n ↦ S.v (S.σ (n + n₀))) K₀ K₁ S.μ →
        BasicNullFamily δ h₀ J κ₂ B₀ K₂ F g' → (∀ᵐ x ∂(S.μPlus + S.μMinus), ‖x.val.2.1‖ ≤ outer) →
        IsCompact K → y₀ ∉ K → closedBall (0 : Space) (outer + 1) ⊆ K → 0 < κ₃ →
        (∀ θ ∈ torusPhaseSet, ∀ y v, 2 * κ₃ * ‖v‖ ^ 2 ≤ ⟪v, L.b (0, (θ, y)) v⟫_ℝ) →
        (∀ m i x, Bd m i x = (F (S.h m)).B δ 0 1 (S.k m) 0 i
          (adjointTimeRebase (S.lowActualStart m - S.s m) x)) →
        VanishCloseLowActualMembers (L.mono (le_add_of_nonneg_right zero_le_one) :
          GraphJoinPlateauLimitSymbols outer) outer r₁ K y₀ κ₃ D δ S.cStar C₁ p P
          (fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (S.lowActualStart n)) E E' e e'
          (fun n ↦ carrierScale (S.h n) δ (S.lowActualStart n)) Θ θ Bd G W
          (fun n ↦ levelCoordinateTest (S.u n) ∘ adjointTimeRebase (S.lowActualStart n)) →
        FinalAssemblyFailureLow ho L Bcomp p hPc hgc S := by
  obtain ⟨p₀, hp₀, hmain⟩ := exists_lowActual_assemble
  refine ⟨p₀, hp₀, ?_⟩
  intro p P g hp hodd hPc hgc hP hg hP₀ heven hanti δ h₀ c₀ c₁ a outer r r₁ κ κ₂ κ₃ β₀ B₀ J D C₁ L₁ L₂ K₀ K₁ K K₂
    y₀ n₀ ho rate Bcomp F g' L S E E' e e' Θ θ Bd G W T M hδ hc₀ A hfam hball hK hy₀ hKo hκ₃ hEll hBd Q₀
  have hκ := A.frame.pos
  have hB := A.frame.smooth
  have hell := A.frame.lower
  -- the constants
  obtain ⟨s₀, hs₀, hs₁, hsq⟩ := exists_slot_level (q₀ := √(min 1 κ) * (1 / (4 * Real.pi)) / 2) (by
    have h₁ : 0 < √(min 1 κ) := Real.sqrt_pos.mpr (lt_min one_pos hκ)
    have h₂ : 0 < 1 / (4 * Real.pi) := by positivity
    exact half_pos (mul_pos h₁ h₂))
  obtain ⟨β, hβ, hcov⟩ := exists_lowActual_slot_bounds L hκ hB.continuous hell hs₀ hs₁
    (b := 1 / 100) (by norm_num)
  have hβ' : 0 < 2 * Real.pi * (1 / 100) := by positivity
  obtain ⟨η, hη, hη₁, hη₄, hηβ⟩ := exists_cutoff_level hβ hβ'
    (show 0 < 4 * Real.pi * √(1 + |D|) by positivity)
  refine ⟨1 / 100, by norm_num, ?_, fun N hN ↦ ?_⟩
  · unfold classTwoThreshold
    linarith only [Real.pi_lt_four]
  -- the basic pair along a further subsequence
  have hbr (n : ℕ) : adjointBracketNorm (S.v n) ≤ 1 := by
    have h : adjointLargeNorm (carrierScale (S.k n) δ) (S.v n) = 1 := (S.mem n).2.2.2
    unfold adjointLargeNorm at h
    linarith only [h, scalarL2Norm_nonneg (scalarTimeDeriv (S.v n)),
      show 0 ≤ adjointInverseScaleNorm (carrierScale (S.k n) δ) (S.v n) from scalarL2Norm_nonneg _]
  obtain ⟨τ, K', μ', hτ, A'⟩ := A.exists_lowActual_slow ho (fun n ↦ hbr _) hη hη₁
  have hσ' : Tendsto (fun n ↦ S.σ (τ n + n₀)) atTop atTop :=
    S.strictMono.tendsto_atTop.comp ((tendsto_add_atTop_nat n₀).comp hτ.tendsto_atTop)
  have Q := Q₀.comp hσ'
  obtain ⟨Fl, hFl⟩ := hmain hp hodd hP hg hP₀ heven hanti ho L hK hy₀ hKo hκ₃ hδ.le hEll hκ hB hell
    hβ' hη hη₁ hηβ hN Q A'.finite fun j _ q hq ↦
      (A'.limit j hq).congr fun n ↦ S.slowPairing_start hBd η (fun n ↦ S.σ (τ n + n₀)) j q n
  -- the weights
  let ρ : C(Carrier outer, ℝ) := ⟨vanishCloseGapMetricRatio L, continuous_vanishCloseGapMetricRatio L⟩
  have hρ (x : Carrier outer) : 0 < ρ x := vanishCloseGapMetricRatio_pos L x
  let w (m : ℕ) : C(Carrier outer, ℝ) :=
    ⟨fun x ↦ (ρ x)⁻¹ ^ m, (ρ.continuous.inv₀ fun x ↦ (hρ x).ne').pow m⟩
  have hfin := S.isFiniteMeasure
  have hpf := S.isFiniteMeasure_plus
  have hmf := S.isFiniteMeasure_minus
  have hμ'f := A'.finite
  obtain ⟨hsp, hsm⟩ := S.ae_sign_limits hball
  have hcmp {F : PS × Space → ℝ} (hF : AssembleTest F) (hFr : tsupport F ⊆ measureTransportRegion ho β) :=
    A.lowActual_compare ho hβ hη hη₄ hτ.tendsto_atTop A' w (fun m x ↦ rfl) hpf hmf
      (hsp.mono fun x hx ↦ hx.1.1) (hsm.mono fun x hx ↦ hx.1.1) S.sign_sum hF hFr
  -- the position measure
  have hz := S.lowActual_slots_eq_zero hfam hδ hc₀ hκ hB hell hs₁ hsq
  have hz' := A.lowActual_slow_slots_eq_zero ho (fun n ↦ hbr _) hτ.tendsto_atTop A' hs₁ hsq
  obtain ⟨F', hF'⟩ := Fl.exists_change_position fun f hf _ _ ↦
    integral_lowActual_position_eq L ho hκ hB.continuous hell hβ.le w (fun m x ↦ rfl) (s := s₀)
      (fun x hx hxf hxs ↦ hcov x hx hxf (.inl hxs))
      ((S.vanishClose_ae_unit_direction_limit 0).and (S.ae_ball_limits hball 0))
      ((A'.direction 0).and (A'.ball 0)) hz hz' (fun _ hF hFr ↦ (hcmp hF hFr).1) hf.continuous.measurable
  -- the current
  refine ⟨F', fun f hf hfc hfs ↦ ?_⟩
  rw [hF']
  refine Eq.trans ?_ (hFl f hf hfc fun x hx ↦ ⟨mul_lt_mul_of_pos_left (hfs hx).1 Real.two_pi_pos, (hfs hx).2⟩)
  exact integral_lowActual_current_eq L ho hκ hB.continuous hell hβ.le w (fun m x ↦ rfl)
    Q.symbolic.frozen Q.symbolic.smooth (fun x hx hxf hxb ↦ hcov x hx hxf (.inr hxb)) hμ'f hsp hsm
    (fun j ↦ ((A'.direction j).and (A'.ball j)).and (A'.faces j)) (fun _ hF hFr ↦ (hcmp hF hFr).2) hf hfs

end NLW
