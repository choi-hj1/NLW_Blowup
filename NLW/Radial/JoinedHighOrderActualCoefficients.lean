module

public import NLW.Radial.JoinedHighOrderActualJets
public import NLW.Radial.OuterCoefficientExtension
public import NLW.Radial.BasicBCloseConnectActualClock
import NLW.Radial.CutScale
import NLW.Radial.RatioExpansion
import NLW.Radial.ScaleLimit
import NLW.Radial.PrincipalDerivative
import NLW.Angular.InwardRadialReplacement
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # All derivatives of the actual outer coefficients

Section 5.5 and (5.4). The coefficients `P_b, b_J, q_b` of the outer operator are extended smoothly
to the whole line by a second cutoff beyond the interface. Every fixed derivative of the extension
is bounded. For the actual regular solution and all small `ε` the derivatives of order `i` in `x` of
`P_b` are at most `s ε^i` for any prescribed `s > 0`, and those of `b_J - 1` and `q_b` are smaller
than any prescribed power of `ε`. The extension agrees with `radialOuterCoefficients` up to the
interface.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

/-- The cutoff in `κ` which vanishes below `1/4` and above `3 K`, and equals the
cutoff of the outer coefficients below `2 K`. -/
@[expose] noncomputable def joinedOuterCutoff (K κ : ℝ) : ℝ :=
  outerCoefficientCutoff κ * Real.smoothTransition (3 - κ / K)

/-- Smooth interpolation between a physical coefficient and a constant on both
sides of the physical interval. -/
@[expose] noncomputable def joinedOuterBlend (K a : ℝ) (f : ℝ → ℝ) (κ : ℝ) : ℝ :=
  a + joinedOuterCutoff K κ * (f κ - a)

/-- The coefficient `P_b` in `x`, extended to the line. -/
@[expose] noncomputable def joinedOuterP (ε ℓ α : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  joinedOuterBlend (radialCut ε) (ε ^ 2) (outerPrincipal α (ε ^ 2 * ℓ) v) (ε * x + 1)

/-- The coefficient `b_J` in `x`, extended to the line. -/
@[expose] noncomputable def joinedOuterB (ε ℓ α : ℝ) (x : ℝ) : ℝ :=
  joinedOuterBlend (radialCut ε) 1 (outerAngular α (ε ^ 2 * ℓ)) (ε * x + 1)

/-- The coefficient `q_b` in `x`, extended to the line. -/
@[expose] noncomputable def joinedOuterQ (ε ℓ α : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  joinedOuterBlend (radialCut ε) 0 (outerPotential ε α (ε ^ 2 * ℓ) v) (ε * x + 1)

theorem joinedOuterCutoff_mem_Icc (K κ : ℝ) : joinedOuterCutoff K κ ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)⟩

theorem joinedOuterCutoff_eq_zero {K κ : ℝ} (hK : 0 < K) (h : κ ≤ 1 / 4 ∨ 3 * K ≤ κ) :
    joinedOuterCutoff K κ = 0 := by
  rcases h with h | h
  · rw [joinedOuterCutoff, outerCoefficientCutoff,
      Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [joinedOuterCutoff, Real.smoothTransition.zero_of_nonpos (x := 3 - κ / K), mul_zero]
    rw [sub_nonpos, le_div_iff₀ hK]
    exact h

theorem joinedOuterBlend_eq_outerBlend {K a κ : ℝ} {f : ℝ → ℝ} (hK : 0 < K) (h : κ ≤ 2 * K) :
    joinedOuterBlend K a f κ = outerBlend a f κ := by
  have h₁ : (1 : ℝ) ≤ 3 - κ / K := by
    have h₂ : κ / K ≤ 2 := (div_le_iff₀ hK).2 h
    linarith
  rw [joinedOuterBlend, outerBlend, joinedOuterCutoff, Real.smoothTransition.one_of_one_le h₁,
    mul_one]

/-- The cutoff has uniformly bounded jets when `K ≥ 1`. -/
theorem exists_joinedOuterCutoff_jetLe (m : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ K κ : ℝ, 1 ≤ K → JoinedJetLe m (joinedOuterCutoff K) κ D := by
  obtain ⟨D, hD₁, hD⟩ := exists_smoothTransition_affine_jetLe m
  refine ⟨2 ^ m * ((4 ^ m * D) * (1 ^ m * D)), ?_, fun K κ hK => ?_⟩
  · have h₄ : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    have h₂ : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    rw [one_pow, one_mul]
    exact one_le_mul_of_one_le_of_one_le h₂ (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le h₄ hD₁) hD₁)
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have h₁ := hD 4 (-1) κ 4 (by norm_num) (by norm_num)
  have h₂ := hD (-(1 / K)) 3 κ 1 (by
    rw [abs_neg, abs_of_nonneg (by positivity), div_le_one hK₀]
    exact hK) le_rfl
  refine (h₁.mul h₂).congr (Eventually.of_forall fun t => ?_)
  change Real.smoothTransition (4 * t - 1) * Real.smoothTransition (3 - t / K) = _
  congr 2
  ring

/-- Jets of the extension from the jets on the physical interval. -/
theorem JoinedJetLe.joinedOuterBlend {m : ℕ} {K a D s : ℝ} {f : ℝ → ℝ} (hK : 1 ≤ K)
    (hD : ∀ κ, JoinedJetLe m (joinedOuterCutoff K) κ D)
    (hf : ∀ κ ∈ Icc (1 / 4) (8 * K), JoinedJetLe m (fun t => f t - a) κ s) (hs : 0 ≤ s) (κ : ℝ) :
    JoinedJetLe m (fun t => joinedOuterBlend K a f t - a) κ (2 ^ m * (D * s)) := by
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  by_cases hκ : κ ∈ Icc (1 / 4) (8 * K)
  · refine ((hD κ).mul (hf κ hκ)).congr (Eventually.of_forall fun t => ?_)
    change a + joinedOuterCutoff K t * (f t - a) - a = _
    ring
  have hzero : (fun t => NLW.joinedOuterBlend K a f t - a) =ᶠ[𝓝 κ] fun _ => 0 := by
    have h₁ : ∀ᶠ t in 𝓝 κ, t ≤ 1 / 4 ∨ 3 * K ≤ t := by
      rcases not_and_or.1 hκ with h | h
      · exact (gt_mem_nhds (lt_of_not_ge h)).mono fun t ht => Or.inl (le_of_lt ht)
      · exact (lt_mem_nhds (show 3 * K < κ by linarith [lt_of_not_ge h])).mono
          fun t ht => Or.inr (le_of_lt ht)
    filter_upwards [h₁] with t ht
    rw [NLW.joinedOuterBlend, joinedOuterCutoff_eq_zero hK₀ ht]
    ring
  have hD₀ := (hD κ).nonneg
  exact (JoinedJetLe.const (by rw [abs_zero]; positivity)).congr hzero

private theorem contDiffAt_outerPrincipal {α L κ : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hκ : 0 < κ) (hξ : 0 < radialXi α L κ)
    (hv : IsActualRadialSlope α v) : ContDiffAt ℝ ∞ (outerPrincipal α L v) κ := by
  have hval (s : ℝ) (hs : 0 < s) : 0 < v s ∧ v s < 1 :=
    ⟨(hv.bounds s hs).1, (hv.bounds s hs).2.trans (sub_lt_self _ hα)⟩
  have hxi := contDiffAt_radial_xi hα hL hκ
  have hvx := hv.smooth.contDiffAt.comp κ hxi
  have hd : 1 - v (radialXi α L κ) ^ 2 ≠ 0 := by
    obtain ⟨h₀, h₁⟩ := hval _ hξ
    nlinarith
  have hs : ContDiffAt ℝ ∞ (fun t => t * radialA α (v (radialXi α L t))) κ := by
    unfold radialA
    exact contDiffAt_id.mul
      ((contDiffAt_const.sub (contDiffAt_const.mul (hvx.pow 2))).div
        (contDiffAt_const.sub (hvx.pow 2)) hd)
  apply hs.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hκ, hxi.continuousAt (Ioi_mem_nhds hξ)] with s hs₀ hsξ
  exact outerPrincipal_eq_mul_radialA hα hL hs₀ (hval _ hsξ).1 (hval _ hsξ).2

/-- (5.4): every fixed jet of `P_b` in the scaled coordinate is small on the physical interval, and
`P_b` is bounded below by a multiple of `ε²`. -/
theorem eventually_outerPrincipal_jetLe (m : ℕ) {ℓ s : ℝ} (hℓ : 0 < ℓ) (hs : 0 < s) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, 0 < α → α < 1 / 2 →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
      |Real.log (1 / (α * (ε ^ 2 * ℓ))) - 1 / ε| ≤ α →
      ∀ v : ℝ → ℝ, IsActualRadialSlope α v → ∀ κ ∈ Icc (1 / 4) (8 * radialCut ε),
        JoinedJetLe m (outerPrincipal α (ε ^ 2 * ℓ) v) κ s ∧
          ℓ / 16 * ε ^ 2 ≤ outerPrincipal α (ε ^ 2 * ℓ) v κ := by
  choose C hC hlog using exists_eventually_radial_principal_logDeriv_bound
  set B := ∑ i ∈ range (m + 1), C i with hB
  have hB₀ : 0 ≤ B := sum_nonneg fun i _ => hC i
  set R : ℝ := (4 * 2 ^ m) ^ m with hR
  have hall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i ∈ range (m + 1), _ :=
    (Filter.eventually_all_finset (range (m + 1))).2 fun i _ =>
      hlog i ℓ (1 / 4) hℓ (by norm_num)
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hsmall : Tendsto (fun ε : ℝ => R * (B * 512 * ℓ ^ 2) * (ε * (ε * radialCut ε) ^ 3) +
      2 * ℓ * 2 ^ m * 64 * (ε * radialCut ε) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((he.mul (tendsto_mul_radialCut_zero.pow 3)).const_mul
      (R * (B * 512 * ℓ ^ 2))).add ((tendsto_mul_radialCut_zero.pow 2).const_mul
        (2 * ℓ * 2 ^ m * 64))
  filter_upwards [self_mem_nhdsWithin, tendsto_radialCut_atTop.eventually_ge_atTop 1, hall,
    hsmall.eventually (gt_mem_nhds hs), eventually_radial_principal hℓ (c := 1 / 4) (by norm_num)]
    with ε hε hK hall hsmall hprin
  intro α hα hα₂ hround hrlog v hv κ hκ
  have hε : 0 < ε := hε
  set L := ε ^ 2 * ℓ with hL
  set K := radialCut ε with hKdef
  have hL₀ : 0 < L := by positivity
  have hκ₀ : 0 < κ := lt_of_lt_of_le (by norm_num) hκ.1
  obtain ⟨hξ, -, -, -, -, -, hlow, -⟩ :=
    hprin α hα hα₂ hround hrlog v hv.equation hv.compare κ hκ
  have hsmooth := contDiffAt_outerPrincipal hα hL₀ hκ₀ hξ hv
  have hquad : ContDiffAt ℝ ∞ (fun t : ℝ => 2 * L * t ^ 2) κ :=
    contDiffAt_const.mul (contDiffAt_id.pow 2)
  have hlogj (i : ℕ) (hi : i ≤ m) :
      |radialLogDeriv i (fun t => outerPrincipal α L v t - 2 * L * t ^ 2) κ| ≤
        B * L ^ 2 * (8 * K) ^ 3 := by
    have hi' : i ∈ range (m + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hi)
    refine (hall i hi' α hα hα₂ hround hrlog v hv.smooth hv.equation hv.compare κ hκ).trans ?_
    have h₁ : C i ≤ B := single_le_sum (f := C) (fun i _ => hC i) hi'
    have h₂ : κ ^ 3 ≤ (8 * K) ^ 3 := pow_le_pow_left₀ hκ₀.le hκ.2 3
    have h₃ : C i * L ^ 2 ≤ B * L ^ 2 := mul_le_mul_of_nonneg_right h₁ (by positivity)
    exact mul_le_mul h₃ h₂ (by positivity) (by positivity)
  have hdiff : JoinedJetLe m (fun t => outerPrincipal α L v t - 2 * L * t ^ 2) κ
      (R * (B * L ^ 2 * (8 * K) ^ 3)) := by
    refine ⟨hsmooth.sub hquad, fun i hi => ?_⟩
    refine (abs_iteratedDeriv_le_of_radialLogDeriv m i hi hκ₀ (hsmooth.sub hquad) hlogj).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h₁ : (2 : ℝ) ^ m / κ ≤ 4 * 2 ^ m := by
      rw [div_le_iff₀ hκ₀]
      have h₂ : (1 : ℝ) ≤ 4 * κ := by linarith [hκ.1]
      calc
        (2 : ℝ) ^ m = 2 ^ m * 1 := (mul_one _).symm
        _ ≤ 2 ^ m * (4 * κ) := mul_le_mul_of_nonneg_left h₂ (by positivity)
        _ = _ := by ring
    have h₃ : (1 : ℝ) ≤ 4 * 2 ^ m := by
      have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
      linarith
    exact (pow_le_pow_left₀ (by positivity) h₁ i).trans (pow_le_pow_right₀ h₃ hi)
  have hid : JoinedJetLe m (fun t : ℝ => t) κ (8 * K) :=
    JoinedJetLe.id (by rw [abs_of_pos hκ₀]; exact hκ.2) (by linarith)
  have hsq := (hid.mul hid).const_mul (c := 2 * L) (C := 2 * L)
    (abs_of_nonneg (by positivity)).le
  have hsum := hdiff.add hsq
  refine ⟨(hsum.congr (Eventually.of_forall fun t => by ring)).mono ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) hsmall.le
    rw [hL]
    ring
  · have h₁ : (1 / 4 : ℝ) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (by norm_num) hκ.1 2
    calc
      ℓ / 16 * ε ^ 2 = L * (1 / 4) ^ 2 := by rw [hL]; ring
      _ ≤ L * κ ^ 2 := mul_le_mul_of_nonneg_left h₁ hL₀.le
      _ ≤ _ := hlow

private theorem affine_jetLe {m : ℕ} {α L κ : ℝ} (hα : 0 < α) (hL : 0 < L) (hL₁ : L ≤ 1)
    (hκ : 0 ≤ κ) (hLκ : L * κ ≤ 1) : JoinedJetLe m (fun t => α * L * t) κ α := by
  have h₁ : JoinedJetLe m (fun t : ℝ => t) κ (max κ 1) :=
    JoinedJetLe.id (by rw [abs_of_nonneg hκ]; exact le_max_left _ _) (le_max_right _ _)
  refine (h₁.const_mul (c := α * L) (C := α * L) (abs_of_nonneg (by positivity)).le).mono ?_
  rw [mul_assoc]
  refine mul_le_of_le_one_right hα.le ?_
  rw [mul_max_of_nonneg _ _ hL.le, mul_one]
  exact max_le hLκ hL₁

private noncomputable def invLoss (m : ℕ) : ℝ := (1 / 2 : ℝ)⁻¹ * (2 ^ m * 2 / (1 / 2)) ^ m

private theorem invLoss_nonneg (m : ℕ) : 0 ≤ invLoss m := by
  unfold invLoss
  positivity

private theorem denominator_jetLe {m : ℕ} {α L κ : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1 / 2)
    (hL : 0 < L) (hL₁ : L ≤ 1) (hκ : 0 ≤ κ) (hLκ : L * κ ≤ 1) :
    1 / 2 ≤ 1 - α * L * κ ∧ JoinedJetLe m (fun t => 1 - α * L * t) κ 2 ∧
      JoinedJetLe m (fun t => (1 - α * L * t)⁻¹) κ (invLoss m) := by
  have h₁ : α * L * κ ≤ α := by
    rw [mul_assoc]
    exact mul_le_of_le_one_right hα.le hLκ
  have h₂ : 1 / 2 ≤ 1 - α * L * κ := by linarith
  have h₃ : JoinedJetLe m (fun t => 1 - α * L * t) κ 2 :=
    ((JoinedJetLe.const (c := 1) (A := 1) (by norm_num)).sub
      (affine_jetLe hα hL hL₁ hκ hLκ)).mono (by linarith)
  exact ⟨h₂, h₃, h₃.inv (by norm_num) (by norm_num) (h₂.trans (le_abs_self _))⟩

/-- The angular coefficient `b_J` differs from one by `O(α)` with all fixed
derivatives. -/
theorem exists_outerAngular_jetLe (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α L κ : ℝ, 0 < α → α ≤ 1 / 2 → 0 < L → L ≤ 1 → 0 ≤ κ → L * κ ≤ 1 →
      JoinedJetLe m (fun t => outerAngular α L t - 1) κ (C * α) := by
  have hI := invLoss_nonneg m
  refine ⟨2 ^ m * ((2 ^ m * 8) * (2 ^ m * (invLoss m * invLoss m))), by positivity, ?_⟩
  intro α L κ hα hα₁ hL hL₁ hκ hLκ
  obtain ⟨hlow, hg, hinv⟩ := denominator_jetLe (m := m) hα hα₁ hL hL₁ hκ hLκ
  have ha : α * L ≤ α := mul_le_of_le_one_right hα.le hL₁
  have ha₀ : 0 < α * L := by positivity
  have h₁ := (affine_jetLe (m := m) hα hL hL₁ hκ hLκ).sub
    (JoinedJetLe.const (m := m) (x := κ) (c := α * L) (A := α) (by rwa [abs_of_pos ha₀]))
  have h₂ := (JoinedJetLe.const (m := m) (x := κ) (c := 1 - α * L) (A := 2) (by
    rw [abs_of_nonneg (by linarith)]
    linarith)).add hg
  refine (((h₁.mul h₂).mul (hinv.mul hinv)).congr ?_).mono (le_of_eq (by ring))
  have hcont : ContinuousAt (fun t : ℝ => 1 - α * L * t) κ := by fun_prop
  filter_upwards [hcont.eventually_ne (show 1 - α * L * κ ≠ 0 by linarith)] with t ht
  rw [outerAngular]
  field_simp
  ring

/-- The potential `q_b` is `O(α)` with all fixed derivatives, up to a power of
the lower bound of `P_b`. -/
theorem exists_outerPotential_jetLe (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε α L κ c : ℝ) (v : ℝ → ℝ), 0 ≤ ε → ε ≤ 1 → 0 < α → α ≤ 1 / 2 → 0 < L →
      L ≤ 1 → 0 ≤ κ → L * κ ≤ 1 → 0 < c → c ≤ 1 → c ≤ outerPrincipal α L v κ →
      JoinedJetLe m (outerPrincipal α L v) κ 1 →
      JoinedJetLe m (outerPotential ε α L v) κ (C * α * c⁻¹ ^ (m + 1)) := by
  have hI := invLoss_nonneg m
  set A := 2 ^ m * (8 * (2 ^ m * (invLoss m * invLoss m))) + 3 with hA
  refine ⟨2 ^ m * (A * (2 ^ m) ^ m), by positivity, ?_⟩
  intro ε α L κ c v hε hε₁ hα hα₁ hL hL₁ hκ hLκ hc hc₁ hcP hP
  obtain ⟨hlow, hg, hinv⟩ := denominator_jetLe (m := m) hα hα₁ hL hL₁ hκ hLκ
  have ha : α * L ≤ α := mul_le_of_le_one_right hα.le hL₁
  have ha₀ : 0 < α * L := by positivity
  have h₁ := ((affine_jetLe (m := m) hα hL hL₁ hκ hLκ).sub
    (hP.const_mul (c := α * L) (C := α) (by rwa [abs_of_pos ha₀]))).const_mul
      (c := 4) (C := 4) (by norm_num)
  have h₂ : |α ^ 2 * (3 - 2 * α)| ≤ 3 * α := by
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (by linarith))]
    nlinarith [mul_nonneg hα.le hα.le, mul_nonneg hα.le (mul_nonneg hα.le hα.le)]
  have h₃ := (h₁.mul (hinv.mul hinv)).add (JoinedJetLe.const (m := m) (x := κ) h₂)
  have h₄ := hP.inv hc hc₁ (hcP.trans (le_abs_self _))
  have h₅ : |ε ^ 2 / 4| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  refine (((h₃.mul h₄).const_mul h₅).congr ?_).mono (le_of_eq ?_)
  · have hcont : ContinuousAt (fun t : ℝ => 1 - α * L * t) κ := by fun_prop
    filter_upwards [hcont.eventually_ne (show 1 - α * L * κ ≠ 0 by linarith)] with t ht
    rw [outerPotential, div_eq_mul_inv _ (outerPrincipal α L v t)]
    congr 2
    field_simp
  · rw [hA, pow_succ, div_eq_mul_inv]
    ring

/-- The global bounds of the extended coefficients of the outer operator. The
derivatives of `b_J` and `q_b` are smaller than `ε^N`. -/
structure JoinedOuterCoefficientBounds (m N : ℕ) (s ε ℓ α : ℝ) (v : ℝ → ℝ) : Prop where
  P_smooth : ContDiff ℝ ∞ (joinedOuterP ε ℓ α v)
  b_smooth : ContDiff ℝ ∞ (joinedOuterB ε ℓ α)
  q_smooth : ContDiff ℝ ∞ (joinedOuterQ ε ℓ α v)
  P_le : ∀ x, ∀ i ≤ m, |iteratedDeriv i (joinedOuterP ε ℓ α v) x| ≤ s * ε ^ i
  b_le : ∀ x, |joinedOuterB ε ℓ α x - 1| ≤ ε ^ N
  b_deriv_le : ∀ x, ∀ i, 1 ≤ i → i ≤ m → |iteratedDeriv i (joinedOuterB ε ℓ α) x| ≤ ε ^ N
  q_le : ∀ x, ∀ i ≤ m, |iteratedDeriv i (joinedOuterQ ε ℓ α v) x| ≤ ε ^ N
  P_lower : ∀ x, min 1 (ℓ / 16) * ε ^ 2 ≤ joinedOuterP ε ℓ α v x
  eq_radial : ∀ x ≤ (radialOuterCoefficients ε ℓ α v).xc,
    joinedOuterP ε ℓ α v x = (radialOuterCoefficients ε ℓ α v).P x ∧
    joinedOuterB ε ℓ α x = (radialOuterCoefficients ε ℓ α v).b x ∧
    joinedOuterQ ε ℓ α v x = (radialOuterCoefficients ε ℓ α v).q x

private theorem affine_blend {m : ℕ} {ε K a A : ℝ} {f : ℝ → ℝ} (hε : 0 ≤ ε)
    (h : ∀ κ, JoinedJetLe m (fun t => joinedOuterBlend K a f t - a) κ A) :
    ContDiff ℝ ∞ (fun x => joinedOuterBlend K a f (ε * x + 1)) ∧
      ∀ x, ∀ i ≤ m, |iteratedDeriv i (fun x => joinedOuterBlend K a f (ε * x + 1) - a) x| ≤
        A * ε ^ i := by
  have h₁ : ContDiff ℝ ∞ (fun t => joinedOuterBlend K a f t - a) :=
    contDiff_iff_contDiffAt.2 fun κ => (h κ).smooth
  have h₂ : ContDiff ℝ ∞ (fun t => joinedOuterBlend K a f t) := by
    simpa only [sub_add_cancel] using h₁.add (contDiff_const (c := a))
  refine ⟨h₂.comp ((contDiff_const.mul contDiff_id).add contDiff_const), fun x i hi => ?_⟩
  rw [iteratedDeriv_comp_affine h₁, abs_mul, abs_of_nonneg (pow_nonneg hε i), mul_comm]
  exact mul_le_mul_of_nonneg_right ((h _).le i hi) (pow_nonneg hε i)

/-- (5.4) for all fixed derivatives: for every order `m`, every power `N` and every `s > 0`, the
extended coefficients satisfy the global bounds for all small `ε`, every rounded parameter `α` and
the actual regular solution. -/
theorem eventually_joinedOuterCoefficientBounds (m N : ℕ) {ℓ s : ℝ} (hℓ : 0 < ℓ) (hs : 0 < s) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, 0 < α → α < 1 / 2 →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
      |Real.log (1 / (α * (ε ^ 2 * ℓ))) - 1 / ε| ≤ α →
      ∀ v : ℝ → ℝ, IsActualRadialSlope α v → JoinedOuterCoefficientBounds m N s ε ℓ α v := by
  obtain ⟨D, hD₁, hD⟩ := exists_joinedOuterCutoff_jetLe m
  obtain ⟨Cb, hCb₀, hCb⟩ := exists_outerAngular_jetLe m
  obtain ⟨Cq, hCq₀, hCq⟩ := exists_outerPotential_jetLe m
  have hD₀ : 0 < D := zero_lt_one.trans_le hD₁
  set T := 2 ^ m * D with hT
  have hT₀ : 0 < T := by positivity
  set c₀ := min 1 (ℓ / 16) with hc₀
  have hc₀p : 0 < c₀ := lt_min one_pos (by positivity)
  set s₁ := min 1 (s / (4 * T)) with hs₁
  have hs₁p : 0 < s₁ := lt_min one_pos (by positivity)
  set G := T * Cb + T * (Cq * c₀⁻¹ ^ (m + 1)) with hG
  have hG₀ : 0 ≤ G := by positivity
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hsq : Tendsto (fun ε : ℝ => T * ε ^ 2 + ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((he.pow 2).const_mul T).add (he.pow 2)
  have hGε : Tendsto (fun ε : ℝ => G * ε) (𝓝[>] 0) (𝓝 0) := by simpa using he.const_mul G
  have hLK : Tendsto (fun ε : ℝ => ε ^ 2 * ℓ * radialCut ε * 8) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_sq_mul_radialCut_zero ℓ).mul_const 8
  filter_upwards [self_mem_nhdsWithin, he.eventually (gt_mem_nhds one_pos),
    tendsto_radialCut_atTop.eventually_ge_atTop 1, eventually_outerPrincipal_jetLe m hℓ hs₁p,
    hsq.eventually (gt_mem_nhds (half_pos hs)), hGε.eventually (gt_mem_nhds one_pos),
    hLK.eventually (gt_mem_nhds one_pos),
    eventually_rounded_radial_scale_le_pow hℓ (N + 1 + 2 * (m + 1))]
    with ε hε hε₁ hK hprin hsq hGε hLK hαpow
  intro α hα hα₂ hround hlog v hv
  have hε : 0 < ε := hε
  set L := ε ^ 2 * ℓ with hL
  set K := radialCut ε with hKdef
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hL₀ : 0 < L := by positivity
  have hLK' : L * K * 8 ≤ 1 := hLK.le
  have hL₁ : L ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hK hL₀.le]
  have hα' : α ≤ ε ^ (N + 1 + 2 * (m + 1)) := hαpow α hα hround
  have hLκ (κ : ℝ) (hκ : κ ∈ Icc (1 / 4) (8 * K)) : 0 ≤ κ ∧ L * κ ≤ 1 := by
    refine ⟨le_trans (by norm_num) hκ.1, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hκ.2 hL₀.le]
  have hεN : ε ^ (N + 1 + 2 * (m + 1)) ≤ ε ^ (N + 1) :=
    pow_le_pow_of_le_one hε.le hε₁.le (by omega)
  -- the principal coefficient
  have hP := affine_blend hε.le (JoinedJetLe.joinedOuterBlend (m := m) (a := ε ^ 2)
    (f := outerPrincipal α L v) (s := s₁ + ε ^ 2) hK (fun κ => hD K κ hK)
    (fun κ hκ => (hprin α hα hα₂ hround hlog v hv κ hκ).1.sub
      (JoinedJetLe.const (abs_of_nonneg (sq_nonneg ε)).le)) (by positivity))
  -- the angular coefficient
  have hb := affine_blend hε.le (JoinedJetLe.joinedOuterBlend (m := m) (a := 1)
    (f := outerAngular α L) (s := Cb * α) hK (fun κ => hD K κ hK)
    (fun κ hκ => hCb α L κ hα hα₂.le hL₀ hL₁ (hLκ κ hκ).1 (hLκ κ hκ).2) (by positivity))
  -- the potential
  have hc : 0 < c₀ * ε ^ 2 := by positivity
  have hc₁ : c₀ * ε ^ 2 ≤ 1 :=
    (mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _)).trans (pow_le_one₀ hε.le hε₁.le)
  have hq := affine_blend hε.le (JoinedJetLe.joinedOuterBlend (m := m) (a := 0)
    (f := outerPotential ε α L v) (s := Cq * α * (c₀ * ε ^ 2)⁻¹ ^ (m + 1)) hK
    (fun κ => hD K κ hK)
    (fun κ hκ => by
      obtain ⟨hj, hl⟩ := hprin α hα hα₂ hround hlog v hv κ hκ
      refine (hCq ε α L κ (c₀ * ε ^ 2) v hε.le hε₁.le hα hα₂.le hL₀ hL₁ (hLκ κ hκ).1 (hLκ κ hκ).2
        hc hc₁ ((mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans hl)
        (hj.mono (min_le_left _ _))).congr (Eventually.of_forall fun t => sub_zero _))
    (by positivity))
  have hbsmall : 2 ^ m * (D * (Cb * α)) ≤ ε ^ N := by
    calc
      _ = T * Cb * α := by rw [hT]; ring
      _ ≤ G * ε ^ (N + 1) := mul_le_mul (le_add_of_nonneg_right (by positivity))
          (hα'.trans hεN) hα.le hG₀
      _ = G * ε * ε ^ N := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hGε.le
  have hqsmall : 2 ^ m * (D * (Cq * α * (c₀ * ε ^ 2)⁻¹ ^ (m + 1))) ≤ ε ^ N := by
    have h₁ : α * (ε ^ 2)⁻¹ ^ (m + 1) ≤ ε ^ (N + 1) := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      refine hα'.trans (le_of_eq ?_)
      ring
    calc
      _ = T * (Cq * c₀⁻¹ ^ (m + 1)) * (α * (ε ^ 2)⁻¹ ^ (m + 1)) := by
        rw [hT, mul_inv, mul_pow]
        ring
      _ ≤ G * ε ^ (N + 1) := mul_le_mul (le_add_of_nonneg_left (by positivity)) h₁
          (by positivity) hG₀
      _ = G * ε * ε ^ N := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hGε.le
  have hpow (i : ℕ) : ε ^ i ≤ 1 := pow_le_one₀ hε.le hε₁.le
  have hεN₀ : 0 ≤ ε ^ N := by positivity
  refine ⟨hP.1, hb.1, hq.1, fun x i hi => ?_, fun x => ?_, fun x i hi₁ hi => ?_, fun x i hi => ?_,
    fun x => ?_, fun x hx => ?_⟩
  · have h₂ := hP.2 x i hi
    have h₃ : 2 ^ m * (D * (s₁ + ε ^ 2)) + ε ^ 2 ≤ s := by
      have h₄ : T * s₁ ≤ s / 4 := by
        calc
          _ ≤ T * (s / (4 * T)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hT₀.le
          _ = _ := by field_simp
      have h₅ : 2 ^ m * (D * (s₁ + ε ^ 2)) = T * s₁ + T * ε ^ 2 := by rw [hT]; ring
      rw [h₅]
      linarith
    rcases i with _ | i
    · rw [iteratedDeriv_zero] at h₂ ⊢
      rw [pow_zero, mul_one] at h₂ ⊢
      have h₆ := abs_add_le (joinedOuterP ε ℓ α v x - ε ^ 2) (ε ^ 2)
      rw [sub_add_cancel, abs_of_nonneg (sq_nonneg ε)] at h₆
      exact h₆.trans ((add_le_add_left h₂ _).trans h₃)
    · have h₆ : iteratedDeriv (i + 1) (fun x => joinedOuterBlend K (ε ^ 2)
          (outerPrincipal α L v) (ε * x + 1) - ε ^ 2) x =
          iteratedDeriv (i + 1) (joinedOuterP ε ℓ α v) x := by
        rw [iteratedDeriv_succ', iteratedDeriv_succ']
        congr 1
        funext y
        exact deriv_sub_const _
      rw [h₆] at h₂
      exact h₂.trans (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg ε]) (by positivity))
  · have h₁ := hb.2 x 0 (Nat.zero_le _)
    rw [iteratedDeriv_zero, pow_zero, mul_one] at h₁
    exact h₁.trans hbsmall
  · have h₂ := hb.2 x i hi
    obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have h₆ : iteratedDeriv (i + 1) (fun x => joinedOuterBlend K 1
        (outerAngular α L) (ε * x + 1) - 1) x =
        iteratedDeriv (i + 1) (joinedOuterB ε ℓ α) x := by
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      congr 1
      funext y
      exact deriv_sub_const _
    rw [h₆] at h₂
    exact h₂.trans ((mul_le_mul hbsmall (hpow _) (by positivity) hεN₀).trans_eq (mul_one _))
  · have h₂ := hq.2 x i hi
    simp only [sub_zero] at h₂
    exact h₂.trans ((mul_le_mul hqsmall (hpow _) (by positivity) hεN₀).trans_eq (mul_one _))
  · set κ := ε * x + 1 with hκ
    have hcut := joinedOuterCutoff_mem_Icc K κ
    change c₀ * ε ^ 2 ≤ ε ^ 2 + joinedOuterCutoff K κ * (outerPrincipal α L v κ - ε ^ 2)
    have h₁ : c₀ * ε ^ 2 ≤ ε ^ 2 := mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _)
    by_cases h : κ ∈ Icc (1 / 4) (8 * K)
    · have h₂ := (mul_le_mul_of_nonneg_right (min_le_right 1 (ℓ / 16)) (sq_nonneg ε)).trans
        (hprin α hα hα₂ hround hlog v hv κ h).2
      have h₃ := mul_le_mul_of_nonneg_left h₂ hcut.1
      have h₄ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 hcut.2)
      linarith
    · rw [joinedOuterCutoff_eq_zero hK₀, zero_mul, add_zero]
      · exact h₁
      · rcases not_and_or.1 h with h | h
        · exact Or.inl (le_of_not_ge h)
        · right
          linarith [lt_of_not_ge h]
  · have h₁ : ε * x + 1 ≤ 2 * K := by
      have h₂ : x ≤ (K - 1) / ε := hx
      rw [le_div_iff₀ hε] at h₂
      linarith
    have h₂ : ε * x + 1 = 1 + ε * x := add_comm _ _
    refine ⟨(joinedOuterBlend_eq_outerBlend hK₀ h₁).trans ?_,
      (joinedOuterBlend_eq_outerBlend hK₀ h₁).trans ?_,
      (joinedOuterBlend_eq_outerBlend hK₀ h₁).trans ?_⟩ <;> rw [h₂] <;> rfl

end NLW
