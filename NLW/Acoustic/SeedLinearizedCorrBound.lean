module

public import NLW.Acoustic.SeedLinearizedCorrection
public import NLW.Acoustic.SeedTrialOpFarHat
import NLW.Acoustic.SeedTrialOpFarDamp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The correction of the coefficients of first order: bounds at a point

Section 6.5. In the outer variables the coefficients of the true linearization of order one and
zero, minus those of the operator of the trial field, are bounded by the derivatives of the trial
field through one more order than those of the operator of the trial field, by the damping and by
the shift. The same holds for their change with the trial field, the damping and the shift.
-/

public section

open Filter Finset Set
open scoped BigOperators ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Frame" => Option (Option (Fin 3))

/-- Two trial fields with their dampings and shifts at a point of the region of the outer prescription. The
number `η` bounds the derivatives of the first derivatives of `V - V'` through the order `m + 1`, and the
differences of the dampings and of the shifts. -/
structure SeedLinearizedTwoAt (m a M : ℕ) (q : JoinedParams) (A V V' : Smooth) (δ δ' γ γ' η : ℝ)
    (z : Outer) : Prop where
  place : SeedTrialOpFarPlace m a q A z
  alpha_le : q.α * q.ε⁻¹ ^ M ≤ 1
  left : seedTrialOpFarJet (m + 1) q V z * q.ε⁻¹ ^ M ≤ 1
  right : seedTrialOpFarJet (m + 1) q V' z * q.ε⁻¹ ^ M ≤ 1
  nonneg : 0 ≤ η
  sub : seedTrialOpFarJet (m + 1) q (V - V') z ≤ η
  delta : |δ| ≤ 1
  delta' : |δ'| ≤ 1
  gamma : |γ| ≤ 1
  gamma' : |γ'| ≤ 1
  delta_sub : |δ - δ'| ≤ η
  gamma_sub : |γ - γ'| ≤ η

section Second

/-- The second derivatives of the trial part along the fields of the equation. -/
private noncomputable def trialSecond (q : JoinedParams) (V : Smooth) (k n : Frame) : Smooth :=
  q.ε⁻¹ • seedTrialOpHat q k (seedTrialOpShellTrial q V n)

private theorem trialSecond_sub (q : JoinedParams) (V V' : Smooth) (k n : Frame) :
    trialSecond q (V - V') k n = trialSecond q V k n - trialSecond q V' k n := by
  rw [trialSecond, seedTrialOpShellTrial_sub, map_sub, smul_sub]
  rfl

/-- The second jet of the seed. -/
private theorem base_secondAt (q : JoinedParams) (A V : Smooth) (z : Outer) (k n : Frame) :
    seedTrialOpSecondAt q (seedLinearizedBase q A V) z k n =
      seedTrialOpSecondAt q A z k n + (trialSecond q V k n : Outer → ℝ) z := by
  change (seedTrialOpShellSecond q (seedLinearizedBase q A V) k n : Outer → ℝ) z = _
  rw [seedTrialOpShellSecond, seedLinearizedBase_first, map_add, smul_add]
  rfl

/-- The jets of the second derivatives of the trial part near a point. -/
private theorem exists_trialSecond_jet (m a : ℕ) : ∃ c : ℕ, ∀ k n q A V z, SeedTrialOpFarPlace m a q A z →
    SeedTrialOpJet m (fun w => (trialSecond q V k n : Outer → ℝ)
      (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w))) (seedTrialOpZoomPoint z)
        (q.ε⁻¹ ^ c * seedTrialOpFarJet (m + 1) q V z) := by
  let P (q : JoinedParams) (x : Smooth × Smooth) (z : Outer) : Prop := SeedTrialOpFarPlace m a q x.1 z
  let s (q : JoinedParams) (x : Smooth × Smooth) (z : Outer) : ℝ := seedTrialOpFarJet (m + 1) q x.2 z
  have hP (q : JoinedParams) (x : Smooth × Smooth) (z : Outer) (h : P q x z) : SeedTrialOpSpot q z := h.spot
  have hF (q : JoinedParams) (x : Smooth × Smooth) (z : Outer) (h : P q x z) :
      SeedTrialOpFarIn (m + 1) q z.1 := h.far.of_le (Nat.le_succ _)
  have hs (q : JoinedParams) (x : Smooth × Smooth) (z : Outer) (_ : P q x z) : 0 ≤ s q x z :=
    seedTrialOpFarJet_nonneg _ _ _ _
  have h₀ (n : Frame) : SeedTrialOpMild P (m + 1) s fun q x => seedTrialOpShellTrial q x.2 n :=
    ⟨0, fun q x z _ => by
      rw [pow_zero, one_mul]
      exact orderJet_shellTrial_le (m + 1) q x.2 z n⟩
  have h₁ (k n : Frame) : SeedTrialOpMild P m s fun q x => trialSecond q x.2 k n :=
    .smul hP (seedTrialOpMild_hat hP hF hs (h₀ n) k) (a := 1) fun q x z h => by
      rw [pow_one, abs_of_nonneg h.spot.inv_nonneg]
  have h₂ (k n : Frame) := (h₁ k n).jet hP
  have hup {q : JoinedParams} {x : Smooth × Smooth} {z : Outer} (h : P q x z) {b b' : ℕ} (hb : b ≤ b') :
      q.ε⁻¹ ^ b * s q x z ≤ q.ε⁻¹ ^ b' * s q x z :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.spot.one_le hb) (hs q x z h)
  obtain ⟨c, hc⟩ := seedTrialOp_exists_uniform (ι := Frame × Frame) (p := fun i c => ∀ q x z, P q x z →
      SeedTrialOpJet m (fun w => (trialSecond q x.2 i.1 i.2 : Outer → ℝ)
        (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w))) (seedTrialOpZoomPoint z) (q.ε⁻¹ ^ c * s q x z))
    (fun i b b' hb h q x z hz => (h q x z hz).mono (hup hz hb)) fun i => h₂ i.1 i.2
  exact ⟨c, fun k n q A V z h => hc (k, n) q (A, V) z h⟩

end Second

/-- The coefficients of the damping term at one base are the averages on a segment of length zero. -/
private theorem dampAt_eq (q : JoinedParams) (A V : Smooth) (k : Frame) (z : Outer) :
    seedLinearizedDampAt q A V k z = seedTrialOpDamp₁ q.α q.L (1 + q.ε * z.1)
      (seedTrialOpFirstAt q A z + seedTrialOpTrialAt q V z) 0 k := by
  rw [seedLinearizedDampAt, seedLinearizedBase_firstAt, seedTrialOpDamp₁]
  simp only [smul_zero, add_zero, intervalIntegral.integral_const, sub_zero, one_smul]
  rfl

private theorem trialAt_zero (q : JoinedParams) (z : Outer) : seedTrialOpTrialAt q 0 z = 0 := by
  funext n
  rw [seedTrialOpTrialAt, seedTrialOpShellTrial_zero]
  rfl

/-- The coefficients of first order at the seed. -/
private theorem C₁_eq (q : JoinedParams) (A V : Smooth) (k : Frame) (z : Outer) :
    seedTrialOpFarC₁ q q.α (seedLinearizedBase q A V) 0 k z = seedTrialOpC₁ q.α q.L (1 + q.ε * z.1)
      (seedTrialOpFirstAt q A z + seedTrialOpTrialAt q V z) 0
        (fun k n => seedTrialOpSecondAt q A z k n + (trialSecond q V k n : Outer → ℝ) z) k := by
  rw [seedTrialOpFarC₁, trialAt_zero, seedLinearizedBase_firstAt]
  congr 1
  funext k n
  exact base_secondAt q A V z k n

/-- Section 6.5: the coefficients of the correction for two trial fields with their dampings and
shifts, in the coordinates near a point. The derivatives through order `m` are polynomially bounded,
and those of the differences are at most `ε ^ (-N) η`. The coefficients are smooth functions of `(x,
Θ, y / |y|)`. -/
theorem exists_seedLinearizedCorr_pair (m a : ℕ) : ∃ N M : ℕ, ∀ q A V V' δ δ' γ γ' η z,
    SeedLinearizedTwoAt m a M q A V V' δ δ' γ γ' η z →
    (∀ k, SeedTrialOpPair m q.ε⁻¹ η N
      (fun w => seedLinearizedCorr₁ q A V δ γ k (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)))
      (fun w => seedLinearizedCorr₁ q A V' δ' γ' k (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)))
        (seedTrialOpZoomPoint z)) ∧
    SeedTrialOpPair m q.ε⁻¹ η N
      (fun w => seedLinearizedCorr₀ q A V δ γ (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)))
      (fun w => seedLinearizedCorr₀ q A V' δ' γ' (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)))
        (seedTrialOpZoomPoint z) ∧
    (∀ k, ContDiffAt ℝ ∞ (fun z => seedLinearizedCorr₁ q A V δ γ k (seedTrialOpProj z)) z) ∧
    ContDiffAt ℝ ∞ (fun z => seedLinearizedCorr₀ q A V δ γ (seedTrialOpProj z)) z := by
  obtain ⟨c, M₁, hL⟩ := exists_seedTrialOpFar_letters m a
  obtain ⟨N₂, M₂, hC⟩ := exists_seedTrialOpFar_pair m a
  obtain ⟨c₃, hT⟩ := exists_trialSecond_jet m a
  let k₀ := 2 * c + c₃ + 2
  obtain ⟨N₁, hN₁⟩ := exists_seedTrialOpC₁_pair (E := Outer) m a k₀
  obtain ⟨N₃, hN₃⟩ := exists_seedTrialOpDamp₁_pair (E := Outer) m a k₀
  refine ⟨20 * (N₁ + N₂ + N₃) + 60, M₁ + M₂, fun q A V V' δ δ' γ γ' η z h => ?_⟩
  have hs := h.place.spot
  have h1 := hs.one_le
  have h0 := hs.inv_nonneg
  have h2 : 2 ≤ q.ε⁻¹ := (by norm_num : (2 : ℝ) ≤ 4).trans hs.four_le
  have hη := h.nonneg
  have hle {l l' : ℕ} (hl : l ≤ l') : q.ε⁻¹ ^ l ≤ q.ε⁻¹ ^ l' := pow_le_pow_right₀ h1 hl
  have hα : 0 ≤ q.α ∧ q.α ≤ q.α := ⟨q.alpha_pos.le, le_rfl⟩
  -- the conditions of the trial operator
  have hjet {U : Smooth} (n : Frame) {i : ℕ} (hi : i ≤ m) :
      q.orderJet z i (seedTrialOpShellTrial q U n) ≤ seedTrialOpFarJet (m + 1) q U z :=
    (orderJet_shellTrial_le i q U z n).trans (seedTrialOpFarJet_mono q U z (hi.trans (Nat.le_succ m)))
  have hsmall {U : Smooth} (hU : seedTrialOpFarJet (m + 1) q U z * q.ε⁻¹ ^ (M₁ + M₂) ≤ 1) {M : ℕ}
      (hM : M ≤ M₁ + M₂) (n : Frame) (i : ℕ) (hi : i ≤ m) :
      q.orderJet z i (seedTrialOpShellTrial q U n) * q.ε⁻¹ ^ M ≤ 1 :=
    (mul_le_mul (hjet n hi) (hle hM) (pow_nonneg h0 _) (seedTrialOpFarJet_nonneg _ _ _ _)).trans hU
  have htwo {M : ℕ} (hM : M ≤ M₁ + M₂) : SeedTrialOpFarTwo m a M q A V V' q.α q.α η z :=
    ⟨h.place, hα, hα, (mul_le_mul_of_nonneg_left (hle hM) q.alpha_pos.le).trans h.alpha_le, by
      rw [sub_self, abs_zero]
      exact hη, hsmall h.left hM, hsmall h.right hM,
      fun n i hi => ((hjet n hi).trans h.sub).trans_eq (mul_one η).symm⟩
  obtain ⟨hsc, b₀, hp, hw, hH, hgap, hgap'⟩ := hL q A V V' q.α q.α η z (htwo (by omega))
  obtain ⟨p₂, p₁, s₂, s₁⟩ := hC q A V V' q.α q.α η z (htwo (by omega))
  let near : Outer → Outer := fun w => seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)
  let x₀ : Outer := seedTrialOpZoomPoint z
  have hpt : near x₀ = z := by
    change seedTrialOpProj (seedTrialOpZoom q.S z.2.2 (seedTrialOpZoomPoint z)) = z
    rw [seedTrialOpZoom_point, seedTrialOpProj_eq hs.norm]
  have hthr : seedTrialOpThreshold m ≤ q.ε⁻¹ := h.place.threshold
  -- the second derivatives of the seed
  have hone {U : Smooth} (hU : seedTrialOpFarJet (m + 1) q U z * q.ε⁻¹ ^ (M₁ + M₂) ≤ 1) :
      seedTrialOpFarJet (m + 1) q U z ≤ 1 :=
    (le_mul_of_one_le_right (seedTrialOpFarJet_nonneg _ _ _ _) (one_le_pow₀ h1)).trans hU
  have hsecond (k n : Frame) : SeedTrialOpPair m q.ε⁻¹ η c₃
      (fun w => (trialSecond q V k n : Outer → ℝ) (near w))
      (fun w => (trialSecond q V' k n : Outer → ℝ) (near w)) x₀ := by
    refine ⟨(hT k n q A V z h.place).mono (mul_le_of_le_one_right (pow_nonneg h0 _) (hone h.left)),
      (hT k n q A V' z h.place).mono (mul_le_of_le_one_right (pow_nonneg h0 _) (hone h.right)), ?_⟩
    refine ((hT k n q A (V - V') z h.place).mono
      (mul_le_mul_of_nonneg_left h.sub (pow_nonneg h0 _))).congr (Eventually.of_forall fun w => ?_)
    rw [trialSecond_sub]
    rfl
  have hP (n : Frame) : SeedTrialOpPair m q.ε⁻¹ η k₀
      (fun w => (seedTrialOpFirstAt q A (near w) + seedTrialOpTrialAt q V (near w)) n)
      (fun w => (seedTrialOpFirstAt q A (near w) + seedTrialOpTrialAt q V' (near w)) n) x₀ :=
    ((hp n).add (hw n) h2 hη).mono h1 hη (by omega)
  have hH' (k n : Frame) : SeedTrialOpPair m q.ε⁻¹ η k₀
      (fun w => seedTrialOpSecondAt q A (near w) k n + (trialSecond q V k n : Outer → ℝ) (near w))
      (fun w => seedTrialOpSecondAt q A (near w) k n + (trialSecond q V' k n : Outer → ℝ) (near w)) x₀ :=
    ((hH k n).add (hsecond k n) h2 hη).mono h1 hη (by omega)
  have hzero (n : Frame) : SeedTrialOpPair m q.ε⁻¹ η k₀ (fun _ : Outer => (0 : Frame → ℝ) n)
      (fun _ => (0 : Frame → ℝ) n) x₀ := .const (by simpa using pow_nonneg h0 k₀) h0 hη
  have b₀' : SeedTrialOpJet m (fun w : Outer => 1 + q.ε * (near w).1) x₀ (q.ε⁻¹ ^ k₀) :=
    b₀.mono (hle (by omega))
  have g₁ (H : Frame → Frame → ℝ) (t : ℝ) : SeedTrialOpInvGap a q.ε⁻¹ q.α q.L (1 + q.ε * (near x₀).1)
      (seedTrialOpInvOf ((seedTrialOpFirstAt q A (near x₀) + seedTrialOpTrialAt q V (near x₀)) +
        t • (0 : Frame → ℝ)) H) := by
    rw [hpt, smul_zero, add_zero]
    have h₄ := hgap H 1 ⟨zero_le_one, le_rfl⟩
    rwa [one_smul] at h₄
  have g₂ (H : Frame → Frame → ℝ) (t : ℝ) : SeedTrialOpInvGap a q.ε⁻¹ q.α q.L (1 + q.ε * (near x₀).1)
      (seedTrialOpInvOf ((seedTrialOpFirstAt q A (near x₀) + seedTrialOpTrialAt q V' (near x₀)) +
        t • (0 : Frame → ℝ)) H) := by
    rw [hpt, smul_zero, add_zero]
    have h₄ := hgap' H 1 ⟨zero_le_one, le_rfl⟩
    rwa [one_smul] at h₄
  -- the three coefficients at the seed
  have e₁ (k : Frame) : SeedTrialOpPair m q.ε⁻¹ η N₁
      (fun w => seedTrialOpFarC₁ q q.α (seedLinearizedBase q A V) 0 k (near w))
      (fun w => seedTrialOpFarC₁ q q.α (seedLinearizedBase q A V') 0 k (near w)) x₀ := by
    simp only [C₁_eq]
    exact hN₁ (κ := fun w : Outer => 1 + q.ε * (near w).1)
      (p := fun w => seedTrialOpFirstAt q A (near w) + seedTrialOpTrialAt q V (near w))
      (p' := fun w => seedTrialOpFirstAt q A (near w) + seedTrialOpTrialAt q V' (near w))
      (w := fun _ => 0) (w' := fun _ => 0)
      (H := fun w k n => seedTrialOpSecondAt q A (near w) k n + (trialSecond q V k n : Outer → ℝ) (near w))
      (H' := fun w k n => seedTrialOpSecondAt q A (near w) k n +
        (trialSecond q V' k n : Outer → ℝ) (near w))
      hsc b₀' hP hzero hH' (fun t _ => g₁ _ t) (fun t _ => g₂ _ t) k
  have e₃ (k : Frame) : SeedTrialOpPair m q.ε⁻¹ η N₃ (fun w => seedLinearizedDampAt q A V k (near w))
      (fun w => seedLinearizedDampAt q A V' k (near w)) x₀ := by
    simp only [dampAt_eq]
    exact hN₃ (κ := fun w : Outer => 1 + q.ε * (near w).1)
      (p := fun w => seedTrialOpFirstAt q A (near w) + seedTrialOpTrialAt q V (near w))
      (p' := fun w => seedTrialOpFirstAt q A (near w) + seedTrialOpTrialAt q V' (near w))
      (w := fun _ => 0) (w' := fun _ => 0) hsc b₀' hP hzero (fun t _ => g₁ _ t) (fun t _ => g₂ _ t) k
  have num {b b' : ℝ} (hb : |b| ≤ 1) (hb' : |b'| ≤ 1) (hbb : |b - b'| ≤ η) :
      SeedTrialOpPair m q.ε⁻¹ η 0 (fun _ : Outer => b) (fun _ => b') x₀ :=
    ⟨.const (by rwa [pow_zero]), .const (by rwa [pow_zero]), .const (by rwa [pow_zero, one_mul])⟩
  have hε : |q.ε / 2| ≤ 1 := by
    rw [abs_of_pos (half_pos q.eps_pos)]
    linarith only [q.eps_lt_one]
  have hε' : |q.ε| ≤ 1 := by
    rw [abs_of_pos q.eps_pos]
    exact q.eps_lt_one.le
  have same {b : ℝ} (hb : |b| ≤ 1) := num hb hb (by rw [sub_self, abs_zero]; exact hη)
  have hδ := num h.delta h.delta' h.delta_sub
  have hγ := num h.gamma h.gamma' h.gamma_sub
  have hεγ := (same hε').mul hγ hthr hη
  have hD (k : Frame) := (e₁ k).add (hδ.mul (e₃ k) hthr hη) h2 hη
  -- smoothness
  have hsm (u : Smooth) : ContDiffAt ℝ ∞ (fun z => (u : Outer → ℝ) (seedTrialOpProj z)) z :=
    (joinedSmoothAlgebra_contDiff u).contDiffAt.comp z
      (contDiffAt_seedTrialOpProj (mem_seedTrialOpPunctured hs.norm))
  have hκs : ContDiffAt ℝ ∞ (fun z : Outer => 1 + q.ε * (seedTrialOpProj z).1) z :=
    contDiffAt_const.add (contDiffAt_const.mul contDiffAt_fst)
  have hpz : seedTrialOpProj z = z := seedTrialOpProj_eq hs.norm
  have hgz (H : Frame → Frame → ℝ) (t : ℝ) : SeedTrialOpInvGap a q.ε⁻¹ q.α q.L
      (1 + q.ε * (seedTrialOpProj z).1) (seedTrialOpInvOf ((seedTrialOpFirstAt q A (seedTrialOpProj z) +
        seedTrialOpTrialAt q V (seedTrialOpProj z)) + t • (0 : Frame → ℝ)) H) := by
    rw [hpz, ← hpt]
    exact g₁ H t
  have d₁ (k : Frame) : ContDiffAt ℝ ∞ (fun z =>
      seedTrialOpFarC₁ q q.α (seedLinearizedBase q A V) 0 k (seedTrialOpProj z)) z := by
    simp only [C₁_eq]
    exact contDiffAt_seedTrialOpC₁ (κ := fun z : Outer => 1 + q.ε * (seedTrialOpProj z).1)
      (p := fun z => seedTrialOpFirstAt q A (seedTrialOpProj z) + seedTrialOpTrialAt q V (seedTrialOpProj z))
      (w := fun _ => 0) (H := fun z k n => seedTrialOpSecondAt q A (seedTrialOpProj z) k n +
        (trialSecond q V k n : Outer → ℝ) (seedTrialOpProj z)) (j := a) hsc.alpha hsc.scale h0 hκs
      (fun n => (hsm _).add (hsm _)) (fun n => contDiffAt_const) (fun n l => (hsm _).add (hsm _))
      (fun t _ => hgz _ t) k
  have d₃ (k : Frame) : ContDiffAt ℝ ∞ (fun z => seedLinearizedDampAt q A V k (seedTrialOpProj z)) z := by
    simp only [dampAt_eq]
    exact contDiffAt_seedTrialOpDamp₁ (κ := fun z : Outer => 1 + q.ε * (seedTrialOpProj z).1)
      (p := fun z => seedTrialOpFirstAt q A (seedTrialOpProj z) + seedTrialOpTrialAt q V (seedTrialOpProj z))
      (w := fun _ => 0) (j := a) hsc.alpha hsc.scale h0 hκs
      (fun n => (hsm _).add (hsm _)) (fun n => contDiffAt_const) (fun t _ => hgz _ t) k
  refine ⟨fun k => ?_, ?_, fun k => ?_, ?_⟩
  · have h₁ := ((e₁ k).sub (p₁ k) h2 hη).add (hδ.mul (e₃ k) hthr hη) h2 hη
    exact (((same hε).mul h₁ hthr hη).sub (hεγ.mul (p₂ (some none) k) hthr hη) h2 hη).mono h1 hη (by omega)
  · have h₁ := ((same (b := 1 / 2) (by norm_num [abs_of_pos])).mul (hεγ.mul hεγ hthr hη) hthr hη).mul
      (p₂ (some none) (some none)) hthr hη
    have h₃ := ((same hε).mul hεγ hthr hη).mul (hD (some none)) hthr hη
    refine ((h₁.sub h₃ h2 hη).mono h1 hη (by omega)).congr (Eventually.of_forall fun w => ?_)
      (Eventually.of_forall fun w => ?_)
    all_goals
      simp only [seedLinearizedCorr₀, pow_two]
      rfl
  · exact (contDiffAt_const.mul (((d₁ k).sub (s₁ k)).add (contDiffAt_const.mul (d₃ k)))).sub
      (contDiffAt_const.mul (s₂ (some none) k))
  · exact (contDiffAt_const.mul (s₂ (some none) (some none))).sub
      (contDiffAt_const.mul ((d₁ (some none)).add (contDiffAt_const.mul (d₃ (some none)))))

end NLW
