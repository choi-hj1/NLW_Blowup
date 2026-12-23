module

public import NLW.Acoustic.SeedInnerSlow
public import NLW.Acoustic.SeedInnerExtend
public import NLW.Acoustic.OuterChartRefClass
public import NLW.Acoustic.OuterSlowRetract
import all NLW.Acoustic.OuterDampingAmbient
import NLW.Acoustic.OuterSlowCoefWords
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted bounds on the section from the layer algebra

Proposition 4.3, and Section 6.3, (6.9) for the transition, with the weights `1` for the spatial
letters and `ε` for the evolution parameter. A function over the sphere which is read from a family
has the bounds of the family: a power of `1 + hi - r` for a general family, and a gain of `ε` for
the words of positive order on a family without angular dependence. The bounds are preserved by the
composition with a retraction to a cap.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "E" => (ℝ × ℝ) × Space
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter
local notation "ω" => mixedWordWeight

namespace SeedTaperAtlas

variable {ι K : Type*} {A : SeedTaperAtlas ι K} {F : K → Lift → ℝ} {i : ι} {I : Set ℝ} {f : Phys → ℝ} {J : ℝ}

/-- What is used about a function on the section which is read from a family over the interval `I`:
smoothness, unit periods, and the relation between the radii. -/
structure SeedInnerReading (A : SeedTaperAtlas ι K) (i : ι) (I : Set ℝ) (J : ℝ) (F : K → Lift → ℝ)
    (f : Phys → ℝ) : Prop where
  reads : A.SeedInnerReads i I F f
  smooth : ContDiff ℝ ∞ f
  periodic : AcousticPhysicalPeriodic f
  isOpen : IsOpen I
  subset : I ⊆ Ioo (A.left i + 1) (A.hi - 1)
  radius : A.eps i * J = A.radius i

/-- Every family of the algebra is read by a function on the section. -/
theorem exists_seedInnerReading (hF : A.Good F) (hI : IsOpen I) (hIs : I ⊆ Ioo (A.left i + 1) (A.hi - 1))
    (hJ : A.eps i * J = A.radius i) : ∃ f, A.SeedInnerReading i I J F f := by
  obtain ⟨f, hs, hp, hf⟩ := exists_seedInner_function hF i
  exact ⟨f, fun k hk z hz hz₁ ↦ hf k hk ⟨⟨hIs hz.1, hz.2⟩, by
    change 3 / 4 < ‖z.2.2‖
    rw [hz₁]
    norm_num⟩, hs, hp, hI, hIs, hJ⟩

namespace SeedInnerReading

variable (h : A.SeedInnerReading i I J F f)
include h

private theorem dom_subset {k : K} (hk : A.base k = i) : I ⊆ Ioo (A.lo k) A.hi := fun r hr ↦ by
  rw [A.lo_eq, hk]
  exact ⟨by linarith only [(h.subset hr).1], by linarith only [(h.subset hr).2]⟩

/-- The words of the function at a point over the sphere are values of the families of the words. -/
theorem exists_word_eq (hF : A.Good F) {r : ℝ} (hr : r ∈ I) (θ : Angles) (v : UnitSphere) :
    ∃ k, A.base k = i ∧ ∃ q ∈ A.dom k, q.1.1 = r ∧ ∀ w : List MixedLetter,
      dampingAmbientWord J f w (r, (θ, (v : Space))) = A.seedInnerWord F w k q := by
  have hv₁ := mem_sphere_zero_iff_norm.mp v.2
  have hv : (v : Space) ≠ 0 := norm_ne_zero_iff.mp (hv₁.trans_ne one_ne_zero)
  obtain ⟨k, hk, hz⟩ := exists_mem_seedInnerDom (A := A) i hr θ hv
  exact ⟨k, hk, _, seedInnerChart_mem (h.dom_subset hk) hz, rfl, fun w ↦
    h.reads.word h.smooth h.periodic hF h.isOpen h.subset h.radius w k hk _ hz hv₁⟩

/-- Bounds for the families of the words give the weighted bounds at a point over the sphere. -/
theorem tame_of_le (hF : A.Good F) {n : ℕ} {C η : ℝ} {r : ℝ} (hr : r ∈ I)
    (h₀ : ∀ k, A.base k = i → ∀ q ∈ A.dom k, q.1.1 = r → |F k q| ≤ C)
    (h₁ : ∀ w : List MixedLetter, 0 < w.length → w.length ≤ n → ∀ k, A.base k = i → ∀ q ∈ A.dom k, q.1.1 = r →
      ω 1 (A.eps i) w * |A.seedInnerWord F w k q| ≤ C * η) (θ : Angles) (v : UnitSphere) :
    OuterChartRefTame J 1 (A.eps i) η n C f (r, (θ, (v : Space))) := by
  obtain ⟨k, hk, q, hq, hqr, hw⟩ := h.exists_word_eq hF hr θ v
  refine ⟨Eventually.of_forall fun z ↦ h.smooth.contDiffAt, ?_, fun w hw₀ hwn ↦ ?_⟩
  · refine (congrArg abs (hw [])).trans_le ?_
    exact h₀ k hk q hq hqr
  · rw [hw w]
    exact h₁ w hw₀ hwn k hk q hq hqr

end SeedInnerReading

private theorem omega_le_one (A : SeedTaperAtlas ι K) (i : ι) (w : List MixedLetter) : ω 1 (A.eps i) w ≤ 1 :=
  mixedWordWeight_le_one one_pos (A.eps_pos i) le_rfl (A.eps_le_one i) w

/-- A function read from a family of the algebra has weighted words bounded by a power of the
weight. -/
theorem Good.exists_seedInner_tame (hF : A.Good F) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∃ b : ℕ, ∀ (i : ι) (I : Set ℝ) (J : ℝ) (f : Phys → ℝ), A.SeedInnerReading i I J F f →
      ∀ r ∈ I, ∀ (θ : Angles) (v : UnitSphere),
        OuterChartRefTame J 1 (A.eps i) 1 n (C * (1 + A.hi - r) ^ b) f (r, (θ, (v : Space))) := by
  obtain ⟨C, hC, b, hb⟩ := hF.exists_seedInner_word_le n
  refine ⟨C, hC, b, fun i I J f h r hr θ v ↦ ?_⟩
  have hw (w : List MixedLetter) (hw : w.length ≤ n) := hb i I f J h.reads h.smooth h.periodic h.isOpen h.subset
    h.radius w hw r hr θ v
  refine ⟨Eventually.of_forall fun z ↦ h.smooth.contDiffAt, hw [] (Nat.zero_le _), fun w _ hwn ↦ ?_⟩
  rw [mul_one]
  exact (mul_le_of_le_one_left (abs_nonneg _) (omega_le_one A i w)).trans (hw w hwn)

/-- A function read from a family of the algebra without angular dependence. The value and the first
derivatives in the radius and in the chart position are at most `C₀`. The words of positive order
gain a factor `ε`. -/
theorem exists_seedInner_tame_slow (hF : A.Good F) (hs : SeedTaperSlow A.toSeedTaperWindow F) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∃ b : ℕ, ∀ (i : ι) (I : Set ℝ) (J : ℝ) (f : Phys → ℝ), A.SeedInnerReading i I J F f →
      ∀ r ∈ I, ∀ C₀ : ℝ, (∀ k, A.base k = i → ∀ q ∈ A.dom k, q.1.1 = r → |F k q| ≤ C₀ ∧
        |seedTaperDir ((1, 0), 0) F k q| ≤ C₀ ∧ ∀ a, |A.slowRot a F k q| ≤ C₀) → ∀ (θ : Angles) (v : UnitSphere),
          OuterChartRefTame J 1 (A.eps i) (A.eps i) n (C₀ + A.eps i * (C * (1 + A.hi - r) ^ b)) f
            (r, (θ, (v : Space))) := by
  have hb (w : List MixedLetter) := ((seedInnerSlowWord_good hF hs w).1.1 0).exists_abs_le
  choose C hC b hb using hb
  have hfin : {w : List MixedLetter | w.length ≤ n}.Finite := List.finite_length_le MixedLetter n
  let s := hfin.toFinset
  have hCs : 0 ≤ ∑ w ∈ s, C w := Finset.sum_nonneg fun w _ ↦ hC w
  refine ⟨∑ w ∈ s, C w, hCs, ∑ w ∈ s, b w, ?_⟩
  intro i I J f h r hr C₀ hC₀ θ v
  have hε := A.eps_pos i
  obtain ⟨k₀, hk₀, q₀, hq₀, hqr₀, -⟩ := h.exists_word_eq hF hr θ v
  have hC₀' : 0 ≤ C₀ := (abs_nonneg _).trans (hC₀ k₀ hk₀ q₀ hq₀ hqr₀).1
  have hw₀ : (1 : ℝ) ≤ 1 + A.hi - r := by
    rw [← hqr₀]
    exact A.one_le_wt hq₀
  have hX : 0 ≤ A.eps i * ((∑ w ∈ s, C w) * (1 + A.hi - r) ^ ∑ w ∈ s, b w) :=
    mul_nonneg hε.le (mul_nonneg hCs (pow_nonneg (zero_le_one.trans hw₀) _))
  refine h.tame_of_le hF hr (fun k hk q hq hqr ↦ ((hC₀ k hk q hq hqr).1).trans (le_add_of_nonneg_right hX))
    (fun w hw hwn k hk q hq hqr ↦ ?_) θ v
  subst hk
  have h₁ := seedInner_word_slow hF hs w k q hq
  have hω := (mixedWordWeight_pos one_pos hε w).le
  have h₂ : ω 1 (A.eps (A.base k)) w * |A.seedInnerWord F w k q| =
      A.eps (A.base k) ^ w.length * |A.seedInnerSlowWord F w k q| := by
    rw [← abs_of_nonneg hω, ← abs_mul, h₁, abs_mul, abs_of_nonneg (pow_nonneg hε.le _)]
  rw [h₂]
  obtain ⟨m, hm⟩ : ∃ m, w.length = m + 1 := ⟨w.length - 1, by omega⟩
  have hbig : |A.seedInnerSlowWord F w k q| ≤ (∑ w ∈ s, C w) * (1 + A.hi - r) ^ ∑ w ∈ s, b w := by
    have hws : w ∈ s := hfin.mem_toFinset.mpr hwn
    refine (hb w k q hq).trans ?_
    change C w * (1 + A.hi - q.1.1) ^ b w ≤ _
    rw [hqr]
    exact mul_le_mul (Finset.single_le_sum (fun w _ ↦ hC w) hws)
      (pow_le_pow_right₀ hw₀ (Finset.single_le_sum (fun w _ ↦ Nat.zero_le (b w)) hws))
        (pow_nonneg (zero_le_one.trans hw₀) _) hCs
  rcases m with _ | m
  · -- One letter.
    have h₃ : |A.seedInnerSlowWord F w k q| ≤ C₀ := by
      obtain ⟨l, rfl⟩ : ∃ l, w = [l] := List.length_eq_one_iff.mp hm
      rcases l with _ | j | j
      · exact (hC₀ k rfl q hq hqr).2.1
      · change |(0 : ℝ)| ≤ C₀
        rwa [abs_zero]
      · exact (hC₀ k rfl q hq hqr).2.2 _
    rw [hm, zero_add, pow_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (h₃.trans (le_add_of_nonneg_right hX)) hε.le
  · rw [hm]
    have h₃ : A.eps (A.base k) ^ (m + 1 + 1) ≤ A.eps (A.base k) * A.eps (A.base k) := by
      rw [← sq]
      exact pow_le_pow_of_le_one hε.le (A.eps_le_one _) (by omega)
    calc _ ≤ A.eps (A.base k) * A.eps (A.base k) * ((∑ w ∈ s, C w) * (1 + A.hi - r) ^ ∑ w ∈ s, b w) :=
          mul_le_mul h₃ hbig (abs_nonneg _) (by positivity)
      _ = A.eps (A.base k) * ((∑ w ∈ s, C w) * (1 + A.hi - r) ^ ∑ w ∈ s, b w) * A.eps (A.base k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀') hε.le

end SeedTaperAtlas

/-- The weighted bounds at the retracted point give those of the function read at the retraction to
a cap, with the same gain for the words of positive order. -/
theorem exists_seedInner_tame_retract {ρ : Space → UnitSphere} (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space)))
    (n : ℕ) : ∃ K ≥ (1 : ℝ), ∀ {J ε η C : ℝ} {f : Phys → ℝ}, 1 ≤ J → 0 < ε → ε ≤ 1 → 0 ≤ η → ContDiff ℝ ∞ f →
      ∀ (t : ℝ) (θ : Angles) (y : UnitSphere),
      OuterChartRefTame J 1 ε η n C f (t, (θ, (ρ (y : Space) : Space))) →
      OuterChartRefTame J 1 ε η n (K * C) (fun z ↦ f (outerSlowRetract ρ z)) (t, (θ, (y : Space))) := by
  obtain ⟨K, hK, hw⟩ := exists_outerSlowWord_retract hρ n
  refine ⟨K, hK, fun {J ε η C f} hJ hε hε₁ hη hf t θ y h ↦ ?_⟩
  have hC := h.nonneg
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  let q : ℝ × E := (t, (θ, (y : Space)))
  let c := f (outerSlowRetract ρ q)
  have hfr : ContDiff ℝ ∞ fun z ↦ f (outerSlowRetract ρ z) := hf.comp (contDiff_outerSlowRetract hρ)
  -- The words of the difference to the value.
  have hsub {g : ℝ × E → ℝ} (hg : ContDiff ℝ ∞ g) (p : ℝ × E) (w : List MixedLetter) (hw₀ : 0 < w.length) :
      dampingAmbientWord J (fun z ↦ g z - c) w p = dampingAmbientWord J g w p := by
    have e : (fun z ↦ g z - c) = fun z ↦ -c + g z • (1 : ℝ) := funext fun z ↦ by
      rw [smul_eq_mul, mul_one]
      ring
    rw [e, outerSlowWord_affine (J := J) (q := p) (Eventually.of_forall fun z ↦ hg.contDiffAt) (-c) (1 : ℝ) w,
      ite_eq_right (List.ne_nil_of_length_pos hw₀), zero_add, smul_eq_mul, mul_one]
  have h₁ := hw (a := C * η) hJ one_pos le_rfl hε hε₁ (F := fun z ↦ f z - c) (hf.sub contDiff_const) t θ y
    fun w hwn ↦ by
      rcases List.eq_nil_or_concat w with rfl | ⟨v, l, rfl⟩
      · change 1 * |f (outerSlowRetract ρ q) - c| ≤ _
        rw [sub_self, abs_zero, mul_zero]
        exact mul_nonneg hC hη
      · have hl : 0 < (v.concat l).length := by simp
        rw [hsub hf _ _ hl]
        exact h.word _ hl hwn
  refine ⟨Eventually.of_forall fun z ↦ hfr.contDiffAt, ?_, fun w hw₀ hwn ↦ ?_⟩
  · exact (h.value).trans (le_mul_of_one_le_left hC hK)
  · have h₂ := h₁ w hwn
    rw [hsub hfr _ _ hw₀] at h₂
    rwa [mul_assoc]

end NLW
