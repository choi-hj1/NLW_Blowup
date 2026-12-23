module

public import NLW.Acoustic.FiniteFlowCharts
public import NLW.Acoustic.FinitePhysicalMixedTame
import NLW.Acoustic.OutwardFoliationEvolution
import all NLW.Acoustic.FiniteFlowCharts
import all NLW.Acoustic.OutwardFoliationEvolution
import all NLW.Acoustic.FinitePhysicalMixedTame
import all NLW.Acoustic.FiniteNonlinearTrace
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Joint derivatives of a path of sections from its mixed words

Section 6.2, regularity of the phase in all variables. The derivatives of a path of sections along
the time and along the five tangential flows are given as paths of sections. Then the lift of the
path to the variables `(t, Θ, ω)` has joint derivatives of the same order, and they are bounded by
the words with one constant for all paths.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "X" => OuterTorus × UnitSphere
local notation "E" => (ℝ × ℝ) × Space
local notation "P" => ℝ × ((ℝ × ℝ) × Space)
local notation "L" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "MixedLetter" => AcousticMixedLetter

local instance instCompactSpaceUnitSphereOuterDampingLift : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- Paths of sections indexed by words. The letter `none` is the time
derivative, the letter `some j` the derivative along the flow `j`, both in the
uniform norm. -/
structure DampingSections (J a b : ℝ) (r : ℕ) (S : List MixedLetter → ℝ → C(X, Vec)) : Prop where
  cont : ∀ p, p.length ≤ r → ContinuousOn (S p) (Ioo a b)
  time : ∀ p, p.length < r → ∀ t ∈ Ioo a b, HasDerivAt (S p) (S (none :: p) t) t
  space : ∀ p, p.length < r → ∀ t ∈ Ioo a b, ∀ j,
    HasDerivAt (fun u ↦ (S p t).comp (finiteAcousticTangentialFlow J j u)) (S (some j :: p) t) 0

/-- The lift of a path of sections to the time, the real angles and the
directions, homogeneous of degree zero in the direction. -/
@[expose] def dampingLift (S : ℝ → C(X, Vec)) (q : P) : Vec := finiteAcousticAmbientLift (S q.1) q.2

/-- The coefficient of the word derivative with a given first letter in the
joint derivative. -/
private def dampingCoeff (J : ℝ) (j : MixedLetter) (q : P) : P →L[ℝ] ℝ :=
  match j with
  | none => ContinuousLinearMap.fst ℝ ℝ E
  | some j => (finiteAcousticFlowCoeff J q.2 j).comp (ContinuousLinearMap.snd ℝ ℝ E)

private theorem contDiffOn_dampingCoeff (J : ℝ) (j : MixedLetter) (n : ℕ∞ω) :
    ContDiffOn ℝ n (dampingCoeff J j) {q : P | q.2.2 ≠ 0} := by
  cases j with
  | none => exact contDiffOn_const
  | some j =>
    have h := (contDiffOn_flowCoeff J j n).comp (s := {q : P | q.2.2 ≠ 0})
      (show ContDiff ℝ n (fun q : P ↦ q.2) from contDiff_snd).contDiffOn fun _ hq ↦ hq
    exact h.clm_comp contDiffOn_const

private theorem dampingCoeff_translate (J : ℝ) (j : MixedLetter) (q : P) :
    (fun z : P ↦ dampingCoeff J j (z + (q.1, (q.2.1, 0)))) = dampingCoeff J j := by
  funext z
  cases j with
  | none => rfl
  | some j =>
    have h : finiteAcousticFlowCoeff J (z + (q.1, (q.2.1, 0))).2 j =
        finiteAcousticFlowCoeff J z.2 j := by
      have hz : (z + (q.1, (q.2.1, 0))).2.2 = z.2.2 := add_zero _
      cases j with
      | inl i => rfl
      | inr i =>
        unfold finiteAcousticFlowCoeff
        simp only [hz]
    simp only [dampingCoeff]
    rw [h]

private theorem exists_dampingCoeff_bound (J : ℝ) (n : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ j : MixedLetter, ∀ q : P, 1 / 2 < ‖q.2.2‖ → ‖q.2.2‖ < 2 → ∀ i ≤ n,
      ‖iteratedFDeriv ℝ i (dampingCoeff J j) q‖ ≤ K := by
  let T : Set P := {q | q.1 = 0 ∧ q.2.1 = 0 ∧ 1 / 2 ≤ ‖q.2.2‖ ∧ ‖q.2.2‖ ≤ 2}
  have hT : IsCompact T := by
    have h : IsCompact (({0} : Set ℝ) ×ˢ (({0} : Set (ℝ × ℝ)) ×ˢ closedBall (0 : Space) 2)) :=
      isCompact_singleton.prod (isCompact_singleton.prod (isCompact_closedBall _ _))
    refine h.of_isClosed_subset ?_ fun q hq ↦ ⟨hq.1, hq.2.1, mem_closedBall_zero_iff.mpr hq.2.2.2⟩
    have hn : Continuous fun q : P ↦ ‖q.2.2‖ := continuous_snd.snd.norm
    exact (isClosed_eq continuous_fst continuous_const).inter
      ((isClosed_eq continuous_snd.fst continuous_const).inter
        ((isClosed_le continuous_const hn).inter (isClosed_le hn continuous_const)))
  have ho : IsOpen {q : P | q.2.2 ≠ 0} := isOpen_ne_fun continuous_snd.snd continuous_const
  have hb (j : MixedLetter) (i : ℕ) :
      ∃ D, ∀ q ∈ T, ‖iteratedFDeriv ℝ i (dampingCoeff J j) q‖ ≤ D := by
    refine hT.exists_bound_of_continuousOn fun q hq ↦ ?_
    have hq0 : q.2.2 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hq.2.2.1)
    have h := ((contDiffOn_dampingCoeff J j i).contDiffAt (ho.mem_nhds hq0))
    exact (h.continuousAt_iteratedFDeriv le_rfl).continuousWithinAt
  choose D hD using hb
  refine ⟨∑ j : MixedLetter, ∑ i ∈ Finset.range (n + 1), |D j i|,
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
    fun j q h₁ h₂ i hi ↦ ?_⟩
  let q₀ : P := (0, (0, q.2.2))
  have hq : q₀ + (q.1, (q.2.1, 0)) = q := by simp [q₀]
  have he : iteratedFDeriv ℝ i (dampingCoeff J j) q =
      iteratedFDeriv ℝ i (dampingCoeff J j) q₀ := by
    have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := dampingCoeff J j) i
      ((q.1, (q.2.1, 0)) : P) q₀
    rw [dampingCoeff_translate, hq] at h
    exact h.symm
  rw [he]
  refine (hD j i q₀ ⟨rfl, rfl, h₁.le, h₂.le⟩).trans ((le_abs_self _).trans ?_)
  refine (Finset.single_le_sum (f := fun i ↦ |D j i|) (fun i _ ↦ abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans ?_
  exact Finset.single_le_sum (f := fun j ↦ ∑ i ∈ Finset.range (n + 1), |D j i|)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)

/-- Bounds of the derivatives of a bilinear product of two fields. -/
private theorem exists_iteratedFDeriv_bilinear_bound {V A' Y G : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup A'] [NormedSpace ℝ A'] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup G] [NormedSpace ℝ G] (Λ : A' →L[ℝ] Y →L[ℝ] G) (n : ℕ) :
    ∃ M ≥ (0 : ℝ), ∀ {c : V → A'} {u : V → Y} {Z : Set V}, IsOpen Z →
      ContDiffOn ℝ n c Z → ContDiffOn ℝ n u Z → ∀ q ∈ Z, ∀ {A B : ℝ}, 0 ≤ A →
      (∀ i ≤ n, ‖iteratedFDeriv ℝ i c q‖ ≤ A) → (∀ i ≤ n, ‖iteratedFDeriv ℝ i u q‖ ≤ B) →
        ‖iteratedFDeriv ℝ n (fun z ↦ Λ (c z) (u z)) q‖ ≤ M * (A * B) := by
  refine ⟨‖Λ‖ * 2 ^ n, by positivity, fun {c u Z} hZ hc hu q hq {A B} hA hcA huB ↦ ?_⟩
  have hle := Λ.norm_iteratedFDerivWithin_le_of_bilinear hc hu hZ.uniqueDiffOn hq (n := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen n hZ hq] at hle
  refine hle.trans ?_
  have hsum : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i c Z q‖ *
      ‖iteratedFDerivWithin ℝ (n - i) u Z q‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (A * B) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hin' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [iteratedFDerivWithin_of_isOpen i hZ hq, iteratedFDerivWithin_of_isOpen (n - i) hZ hq,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hcA i hin') (huB _ (Nat.sub_le _ _))
      (norm_nonneg _) hA) (Nat.cast_nonneg _)
  have hchoose : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [← Finset.sum_mul, hchoose] at hsum
  calc
    _ ≤ ‖Λ‖ * (2 ^ n * (A * B)) := mul_le_mul_of_nonneg_left hsum Λ.opNorm_nonneg
    _ = _ := by ring

variable {J a b : ℝ} {r : ℕ} {S : List MixedLetter → ℝ → C(X, Vec)}

/-- The joint derivative of the lift of a word. -/
private theorem DampingSections.hasFDerivAt_lift (h : DampingSections J a b r S) (hJ : J ≠ 0)
    {p : List MixedLetter} (hp : p.length < r) {q : P} (ht : q.1 ∈ Ioo a b) (hq : q.2.2 ≠ 0) :
    HasFDerivAt (dampingLift (S p))
      (∑ j : MixedLetter, (dampingCoeff J j q).smulRight (dampingLift (S (j :: p)) q)) q := by
  have hD := hasFDerivAt_finiteAcousticAmbientLift hJ hq (h.space p hp q.1 ht)
  have h₁ := hasFDerivAt_section_eval (h.time p hp q.1 ht) (π := ambientProjection)
    (continuousAt_ambientProjection hq) hD
  have h₂ : HasFDerivAt (dampingLift (S p)) _ q := h₁
  refine h₂.congr_fderiv ?_
  rw [Fintype.sum_option]
  congr 1
/-- Joint regularity of the lift of a word. -/
theorem DampingSections.contDiffOn_lift (h : DampingSections J a b r S) (hJ : J ≠ 0) :
    ∀ (n : ℕ) (p : List MixedLetter), p.length + n ≤ r →
      ContDiffOn ℝ n (dampingLift (S p)) (Ioo a b ×ˢ {e : E | e.2 ≠ 0}) := by
  have ho : IsOpen (Ioo a b ×ˢ {e : E | e.2 ≠ 0}) := isOpen_Ioo.prod isOpen_ambientDomain
  intro n
  induction n with
  | zero =>
    intro p hp
    exact contDiffOn_zero.mpr (continuousOn_section_lift (h.cont p hp))
  | succ n ih =>
    intro p hp
    have hD (q : P) (hq : q ∈ Ioo a b ×ˢ {e : E | e.2 ≠ 0}) :=
      h.hasFDerivAt_lift hJ (p := p) (by omega) hq.1 hq.2
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨fun q hq ↦ (hD q hq).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine (ContDiffOn.sum (s := Finset.univ) fun j _ ↦
      ((contDiffOn_dampingCoeff J j n).mono
        (show Ioo a b ×ˢ {e : E | e.2 ≠ 0} ⊆ {q : P | q.2.2 ≠ 0} from fun q hq ↦ hq.2)).smulRight
        (ih (j :: p) (by simp only [List.length_cons]; omega))).congr fun q hq ↦ ?_
    exact (hD q hq).fderiv

/-- The joint derivatives of the lift are bounded by the words, at directions of
length between `1 / 2` and `2`. The constant depends on `J` and the order only. -/
theorem exists_dampingLift_bound (J : ℝ) (hJ : J ≠ 0) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {a b : ℝ} {r : ℕ} {S : List MixedLetter → ℝ → C(X, Vec)},
      DampingSections J a b r S → ∀ p : List MixedLetter, p.length + n ≤ r → ∀ {B : ℝ}, 0 ≤ B →
      (∀ w : List MixedLetter, w.length ≤ p.length + n → ∀ t ∈ Ioo a b, ∀ x, ‖S w t x‖ ≤ B) →
      ∀ i ≤ n, ∀ q : P, q.1 ∈ Ioo a b → 1 / 2 < ‖q.2.2‖ → ‖q.2.2‖ < 2 →
        ‖iteratedFDeriv ℝ i (dampingLift (S p)) q‖ ≤ C * B := by
  induction n with
  | zero =>
    refine ⟨1, zero_le_one, fun {a b r S} h p hp {B} hB hS i hi q ht _ _ ↦ ?_⟩
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    rw [norm_iteratedFDeriv_zero, one_mul]
    exact hS p (by omega) q.1 ht _
  | succ n ih =>
    obtain ⟨C, hC, hb⟩ := ih
    obtain ⟨K, hK, hKb⟩ := exists_dampingCoeff_bound J n
    obtain ⟨M, hM, hMb⟩ := exists_iteratedFDeriv_bilinear_bound (V := P)
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ P Vec) n
    let N : ℝ := (Fintype.card MixedLetter : ℝ) * (M * (K * C))
    have hN : 0 ≤ N := by positivity
    refine ⟨max C N, hC.trans (le_max_left _ _), fun {a b r S} h p hp {B} hB hS i hi q ht h₁ h₂ ↦ ?_⟩
    rcases Nat.lt_or_ge i (n + 1) with hin | hin
    · refine (hb h p (by omega) hB (fun w hw ↦ hS w (by omega)) i (by omega) q ht h₁ h₂).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hB
    obtain rfl : i = n + 1 := le_antisymm hi hin
    let Z : Set P := {q | q.1 ∈ Ioo a b ∧ 1 / 2 < ‖q.2.2‖ ∧ ‖q.2.2‖ < 2}
    have hn : Continuous fun q : P ↦ ‖q.2.2‖ := continuous_snd.snd.norm
    have hZ : IsOpen Z := (isOpen_Ioo.preimage continuous_fst).inter
      ((isOpen_lt continuous_const hn).inter (isOpen_lt hn continuous_const))
    have hZ0 (z : P) (hz : z ∈ Z) : z.2.2 ≠ 0 :=
      norm_pos_iff.mp (lt_trans (by norm_num) hz.2.1)
    have hq : q ∈ Z := ⟨ht, h₁, h₂⟩
    have hev : fderiv ℝ (dampingLift (S p)) =ᶠ[𝓝 q] fun z ↦
        ∑ j : MixedLetter, (dampingCoeff J j z).smulRight (dampingLift (S (j :: p)) z) := by
      filter_upwards [hZ.mem_nhds hq] with z hz
      exact (h.hasFDerivAt_lift hJ (p := p) (by omega) hz.1 (hZ0 z hz)).fderiv
    have hl (j : MixedLetter) : (j :: p).length + n ≤ r := by
      simp only [List.length_cons]
      omega
    have hc₁ (j : MixedLetter) : ContDiffOn ℝ n (dampingCoeff J j) Z :=
      (contDiffOn_dampingCoeff J j n).mono fun z hz ↦ hZ0 z hz
    have hc₂ (j : MixedLetter) : ContDiffOn ℝ n (dampingLift (S (j :: p))) Z :=
      (h.contDiffOn_lift hJ n (j :: p) (hl j)).mono fun z hz ↦ ⟨hz.1, hZ0 z hz⟩
    have hterm (j : MixedLetter) : ‖iteratedFDeriv ℝ n (fun z ↦
        (dampingCoeff J j z).smulRight (dampingLift (S (j :: p)) z)) q‖ ≤ M * (K * (C * B)) :=
      hMb hZ (hc₁ j) (hc₂ j) q hq hK (fun i hi ↦ hKb j q h₁ h₂ i hi)
        fun i hi ↦ hb h (j :: p) (hl j) hB (fun w hw ↦ hS w (by
          simp only [List.length_cons] at hw
          omega)) i hi q ht h₁ h₂
    have hsmooth (j : MixedLetter) : ContDiffAt ℝ n (fun z ↦
        (dampingCoeff J j z).smulRight (dampingLift (S (j :: p)) z)) q :=
      ((hc₁ j).contDiffAt (hZ.mem_nhds hq)).smulRight ((hc₂ j).contDiffAt (hZ.mem_nhds hq))
    rw [← norm_iteratedFDeriv_fderiv, (hev.iteratedFDeriv ℝ n).eq_of_nhds,
      iteratedFDeriv_fun_sum_apply fun j _ ↦ hsmooth j]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc
      _ = N * B := by
        simp only [N]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hB

end NLW
