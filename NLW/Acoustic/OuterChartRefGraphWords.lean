module

public import NLW.Acoustic.OuterChartRefGammaWords
public import NLW.Acoustic.OuterChartRefCap
public import NLW.Acoustic.OuterExactLocalize
import all NLW.Acoustic.OuterChartRefCap
import all NLW.Acoustic.OuterSlowRetract
import all NLW.Acoustic.OuterSlowFlatJet
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalTensorSolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The bounds of the derivatives of a height in a cap

Section 6.3, for the proof of (6.9), and Section 4.5. `OuterChartRefHeightWords` records bounds of
the first and second derivatives of a height at a point of the section. They give the bounds
`OuterChartRefHeightBounds` of the scalars of the height read in a cap. The difference of the
background to its flat part is estimated in `exists_outerChartRef_flatPart_words`. -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Angles" => ℝ × ℝ
local notation "Bg" => FiniteAcousticBackground
local notation "MixedLetter" => AcousticMixedLetter
local notation "ω" => mixedWordWeight

/-- The bounds of the derivatives of a height at a point `x` of the section, with the weight `lam`
for every derivative: `σ` bounds the words of the first derivatives along the angles and rotations,
of the rate plus one and of all second derivatives. -/
structure OuterChartRefHeightWords (J lam σ : ℝ) (M : ℕ) (h : Phys → ℝ) (x : Phys) : Prop where
  rate_lower : 1 / 2 ≤ |outerChartRefRate h x|
  rate : OuterChartRefTame J lam lam 1 M 2 (outerChartRefRate h) x
  rate_one : OuterChartRefTame J lam lam 1 M σ (fun z ↦ outerChartRefRate h z + 1) x
  first : ∀ l, OuterChartRefTame J lam lam 1 M σ (dampingAmbientWord J h [some l]) x
  second : ∀ l l', OuterChartRefTame J lam lam 1 M σ (dampingAmbientWord J h [l, l']) x

variable {J lam σ : ℝ} {Ω : Angles} {M : ℕ} {h : Phys → ℝ} {x : Phys}

/-- The derivatives along the generators from the letters. -/
private theorem gen_bound {f : Phys → ℝ} (hl : 0 < lam)
    (hf : ∀ l, OuterChartRefTame J lam lam 1 M σ (dampingAmbientWord J f [l]) x) (a : Fin 5) :
    OuterChartRefTame J lam lam 1 M ((1 + 2 * ‖Ω‖) * σ) (outerChartRefGen J Ω f a) x := by
  have hσ := (hf none).nonneg
  have hΩ := norm_nonneg Ω
  have h₀ : σ ≤ (1 + 2 * ‖Ω‖) * σ := le_mul_of_one_le_left hσ (by linarith only [hΩ])
  refine Fin.cases ?_ (fun a ↦ Fin.cases ?_ (fun j ↦ ?_) a) a
  · exact (hf none).mono zero_le_one h₀
  · have h₁ := ((hf (some (.inl 0))).const_mul Ω.1).add ((hf (some (.inl 1))).const_mul Ω.2) hl hl
    refine (h₁.mono zero_le_one ?_).congr (Eventually.of_forall fun z ↦ gen_clock f z)
    have k₁ := mul_le_mul_of_nonneg_right (norm_fst_le Ω) hσ
    have k₂ := mul_le_mul_of_nonneg_right (norm_snd_le Ω) hσ
    rw [Real.norm_eq_abs] at k₁ k₂
    linarith only [k₁, k₂, hσ]
  · exact (hf (some (.inr j))).mono zero_le_one h₀

/-- The first derivatives of the shears along the generators. -/
private theorem shear_gen_bound (hh : ContDiff ℝ ∞ h) (hl : 0 < lam)
    (H : ∀ l l', OuterChartRefTame J lam lam 1 M σ (dampingAmbientWord J h [l, l']) x) (k : Fin 4) (a : Fin 5) :
    OuterChartRefTame J lam lam 1 M ((1 + 2 * ‖Ω‖) * ((1 + 2 * ‖Ω‖) * σ))
      (outerChartRefGen J Ω (outerChartRefShear J Ω h k) a) x := by
  refine gen_bound hl (fun l ↦ ?_) a
  have hσ := (H l l).nonneg
  have hΩ := norm_nonneg Ω
  have h₀ : σ ≤ (1 + 2 * ‖Ω‖) * σ := le_mul_of_one_le_left hσ (by linarith only [hΩ])
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · have h₁ := ((H l (some (.inl 0))).const_mul Ω.1).add ((H l (some (.inl 1))).const_mul Ω.2) hl hl
    refine (h₁.mono zero_le_one ?_).congr (Eventually.of_forall fun z ↦ ?_)
    · have k₁ := mul_le_mul_of_nonneg_right (norm_fst_le Ω) hσ
      have k₂ := mul_le_mul_of_nonneg_right (norm_snd_le Ω) hσ
      rw [Real.norm_eq_abs] at k₁ k₂
      linarith only [k₁, k₂, hσ]
    · have e : outerChartRefShear J Ω h 0 = outerChartRefClock J Ω h := funext fun z ↦ gen_clock h z
      have hd (l : MixedLetter) : DifferentiableAt ℝ (dampingAmbientWord J h [l]) z :=
        (contDiff_outerExactWord hh [l]).contDiffAt.differentiableAt (by simp)
      change fderiv ℝ (outerChartRefShear J Ω h 0) z _ = _
      rw [e]
      exact congrArg (fun T : Phys →L[ℝ] ℝ ↦ T (dampingVelocity J l z))
        (((hd (some (.inl 0))).hasFDerivAt.const_mul Ω.1).add
          ((hd (some (.inl 1))).hasFDerivAt.const_mul Ω.2)).fderiv
  · exact (H l (some (.inr j))).mono zero_le_one h₀

/-- A bound at the retracted point gives one for the function read at the retraction. -/
private theorem retract_bound {ρ : Space → UnitSphere} {n : ℕ} {C a : ℝ}
    (hC : ∀ {J lam tau a : ℝ}, 1 ≤ J → 0 < lam → lam ≤ 1 → 0 < tau → tau ≤ 1 → ∀ {F : ℝ × E → ℝ},
      ContDiff ℝ ∞ F → ∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere), let q : ℝ × E := (t, (θ, (y : Space)))
      (∀ w, w.length ≤ n → ω lam tau w * |dampingAmbientWord J F w (outerSlowRetract ρ q)| ≤ a) →
      ∀ w, w.length ≤ n → ω lam tau w * |dampingAmbientWord J (fun z ↦ F (outerSlowRetract ρ z)) w q| ≤ C * a)
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) (hJ : 1 ≤ J) (hl : 0 < lam) (hl₁ : lam ≤ 1) {F : Phys → ℝ}
    (hF : ContDiff ℝ ∞ F) {t : ℝ} {θ : Angles} {y : UnitSphere}
    (h : OuterChartRefTame J lam lam 1 n a F (t, (θ, (ρ (y : Space) : Space)))) :
    OuterChartRefTame J lam lam 1 n (C * a) (fun z ↦ F (outerSlowRetract ρ z)) (t, (θ, (y : Space))) := by
  have h₁ := hC hJ hl hl₁ hl hl₁ hF t θ y fun w hw ↦ h.all le_rfl w hw
  refine ⟨Eventually.of_forall fun z ↦ (hF.comp (contDiff_outerSlowRetract hρ)).contDiffAt, ?_,
    fun w _ hw ↦ (h₁ w hw).trans_eq (mul_one _).symm⟩
  have h₂ := h₁ [] (Nat.zero_le _)
  change 1 * |_| ≤ _ at h₂
  rwa [one_mul] at h₂

/-- Functions of the direction read at the retraction. -/
private theorem direction_bound {c : Space → ℝ} (hc : ContDiff ℝ ∞ c) {n : ℕ} {K : ℝ}
    (hK : ∀ {J : ℝ}, 1 ≤ J → ∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere) (w : List MixedLetter),
      w.length ≤ n → |dampingAmbientWord J (fun z : ℝ × E ↦ c z.2.2) w (t, (θ, (y : Space)))| ≤ K)
    (hJ : 1 ≤ J) (hl : 0 < lam) (hl₁ : lam ≤ 1) (t : ℝ) (θ : Angles) (y : UnitSphere) :
    OuterChartRefTame J lam lam 1 n K (fun z : ℝ × E ↦ c z.2.2) (t, (θ, (y : Space))) := by
  refine ⟨Eventually.of_forall fun z ↦ (hc.comp contDiff_snd.snd).contDiffAt,
    hK hJ t θ y [] (Nat.zero_le _), fun w _ hw ↦ ?_⟩
  rw [mul_one]
  exact (mul_le_of_le_one_left (abs_nonneg _) (mixedWordWeight_le_one hl hl hl₁ hl₁ w)).trans (hK hJ t θ y w hw)

private theorem contDiff_direction {pole : UnitSphere} {ρ : Space → UnitSphere} {r : ℝ}
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap pole r)
    (i : Fin 4) : ContDiff ℝ ∞ (fun y ↦ (acousticCapPhysicalDirections pole (ρ y : Space) i).2) :=
  Fin.cases contDiff_const (fun i ↦ Fin.cases contDiff_const
    (fun k ↦ (contDiffOn_acousticCapFrame pole r k).comp_contDiff hρ hcap) i) i

/-- The scalars of a height read at a smooth retraction to a cap. The constant depends on the
retraction, on the frequencies and on the order. -/
theorem exists_outerChartRef_heightBounds {pole : UnitSphere} {ρ : Space → UnitSphere}
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) {r : ℝ}
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap pole r) (Ω : Angles) (M : ℕ) :
    ∃ c ≥ (1 : ℝ), ∀ {J lam σ : ℝ} {h : Phys → ℝ}, 1 ≤ J → 0 < lam → lam ≤ 1 → ContDiff ℝ ∞ h →
      (∀ x, fderiv ℝ h x (1, (0, 0), 0) ≠ 0) → ∀ (t : ℝ) (θ : Angles) (y : UnitSphere),
      OuterChartRefHeightWords J lam σ M h (t, (θ, (ρ (y : Space) : Space))) →
      OuterChartRefHeightBounds J lam c (c * σ) Ω M h pole (outerSlowRetract ρ) (t, (θ, (y : Space))) ∧
        OuterChartRefTame J lam lam 1 M (c * σ)
          (fun z ↦ outerChartRefRate h (outerSlowRetract ρ z) + 1) (t, (θ, (y : Space))) := by
  obtain ⟨C, hC₁, hC⟩ := exists_outerSlowWord_retract hρ M
  obtain ⟨Ki, hKi, hinv⟩ := exists_outerChartRefTame_inv M (C * 2)
  have ha (p : Fin 4 × Fin 3) : ContDiff ℝ ∞ (fun y ↦ outerChartRefAngle pole p.1 p.2 (ρ y : Space)) :=
    ((contDiff_rotation p.2).comp hρ).inner ℝ (contDiff_direction hρ hcap p.1)
  have ht (p : Fin 4 × Fin 4 × Fin 3) :
      ContDiff ℝ ∞ (fun y ↦ outerChartRefTurn pole p.1 p.2.1 p.2.2 (ρ y : Space)) :=
    ((contDiff_rotation p.2.2).comp (contDiff_direction hρ hcap p.1)).inner ℝ
      (contDiff_direction hρ hcap p.2.1)
  choose Ka hKa hKa' using fun p ↦ exists_coeff_bound (ha p) M
  choose Kt hKt hKt' using fun p ↦ exists_coeff_bound (ht p) M
  have hS₁ : 0 ≤ ∑ p, Ka p := Finset.sum_nonneg fun p _ ↦ hKa p
  have hS₂ : 0 ≤ ∑ p, Kt p := Finset.sum_nonneg fun p _ ↦ hKt p
  have hΩ := norm_nonneg Ω
  let W := 1 + 2 * ‖Ω‖
  have hW : 1 ≤ W := by
    change 1 ≤ 1 + 2 * ‖Ω‖
    linarith only [hΩ]
  have hC₀ := zero_le_one.trans hC₁
  have hWp : 0 ≤ C * (W * W) := by positivity
  refine ⟨1 + Ki + ∑ p, Ka p + ∑ p, Kt p + C * (W * W), by linarith only [hKi, hS₁, hS₂, hWp], ?_⟩
  set c := 1 + Ki + ∑ p, Ka p + ∑ p, Kt p + C * (W * W) with hc
  intro J lam σ h hJ hl hl₁ hh hrate t θ y H
  have hσ : 0 ≤ σ := H.rate_one.nonneg
  have hCW : C * (W * W) * σ ≤ c * σ := mul_le_mul_of_nonneg_right (by linarith only [hc, hKi, hS₁, hS₂]) hσ
  have hWW : W ≤ W * W := le_mul_of_one_le_left (zero_le_one.trans hW) hW
  have hCW₁ : C * (W * σ) ≤ c * σ := by
    refine le_trans ?_ hCW
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWW hC₀) hσ
  have hCW₀ : C * σ ≤ c * σ := by
    refine le_trans ?_ hCW₁
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hσ hW) hC₀
  have hR : ContDiff ℝ ∞ (outerChartRefRate h) := contDiff_outerChartRefRate hh
  have b₀ := retract_bound hC hρ hJ hl hl₁ hR H.rate
  have b₁ := retract_bound hC hρ hJ hl hl₁ (hR.add contDiff_const) H.rate_one
  refine ⟨⟨by linarith only [hc, hKi, hS₁, hS₂, hWp], mul_nonneg (by positivity) hσ, ?_, fun k ↦ ?_, fun a ↦ ?_,
    fun k a ↦ ?_, fun i l ↦ ?_, fun i j l ↦ ?_⟩, b₁.mono zero_le_one hCW₀⟩
  · exact (hinv hl hl zero_le_one le_rfl b₀ H.rate_lower).mono zero_le_one
      (by linarith only [hc, hS₁, hS₂, hWp])
  · have h₁ : OuterChartRefTame J lam lam 1 M (W * σ) (outerChartRefShear J Ω h k)
        (t, (θ, (ρ (y : Space) : Space))) := by
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · have h₂ := ((H.first (.inl 0)).const_mul Ω.1).add ((H.first (.inl 1)).const_mul Ω.2) hl hl
        refine (h₂.mono zero_le_one ?_).congr (Eventually.of_forall fun z ↦ gen_clock h z)
        have k₁ := mul_le_mul_of_nonneg_right (norm_fst_le Ω) hσ
        have k₂ := mul_le_mul_of_nonneg_right (norm_snd_le Ω) hσ
        rw [Real.norm_eq_abs] at k₁ k₂
        change _ ≤ (1 + 2 * ‖Ω‖) * σ
        linarith only [k₁, k₂, hσ]
      · exact (H.first (.inr j)).mono zero_le_one (le_mul_of_one_le_left hσ hW)
    exact (retract_bound hC hρ hJ hl hl₁ (contDiff_outerChartRefGen J Ω hh _) h₁).mono zero_le_one hCW₁
  · have h₁ := gen_bound (Ω := Ω) (f := outerChartRefRate h) hl (fun l ↦ H.second l none) a
    exact (retract_bound hC hρ hJ hl hl₁ (contDiff_outerChartRefGen J Ω hR a) h₁).mono zero_le_one hCW₁
  · have h₁ := shear_gen_bound (Ω := Ω) hh hl H.second k a
    refine (retract_bound hC hρ hJ hl hl₁ (contDiff_outerChartRefGen J Ω (contDiff_outerChartRefGen J Ω hh _) a)
      h₁).mono zero_le_one (le_trans (le_of_eq ?_) hCW)
    change C * (W * (W * σ)) = _
    ring
  · refine (direction_bound (ha (i, l)) (hKa' (i, l)) hJ hl hl₁ t θ y).mono zero_le_one ?_
    have := Finset.single_le_sum (fun p _ ↦ hKa p) (Finset.mem_univ (i, l))
    linarith only [this, hc, hKi, hS₂, hWp]
  · refine (direction_bound (ht (i, j, l)) (hKt' (i, j, l)) hJ hl hl₁ t θ y).mono zero_le_one ?_
    have := Finset.single_le_sum (fun p _ ↦ hKt p) (Finset.mem_univ (i, j, l))
    linarith only [this, hc, hKi, hS₁, hWp]

end NLW
