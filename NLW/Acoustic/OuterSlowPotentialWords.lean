module

public import NLW.Acoustic.OuterExactSlowRead
import NLW.Acoustic.OuterExactGerm
import all NLW.Acoustic.OuterExactSlowRead
import all NLW.Acoustic.OuterExactSlowWord
import all NLW.Acoustic.OuterSlowCap
import all NLW.Acoustic.OuterSlowEntries
import all NLW.Acoustic.OuterDampingAmbient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Polynomial bounds of the words of the slow potential

Section 6.3, for the proof of (6.9). The potential of Lemma 4.7, as a function of the height, the
angles and the direction, has finite regularity. Its words with at least one derivative in the
height are words of the velocity, and those without are rotations of the potential. The words
through order `n` are at most `B + (C₀ + 1) ε ^ (-3 n)`, where `B` bounds the potential at the
point.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

/-- A derivative in the height can be moved past the rotations. -/
private theorem word_rotations_none {J : ℝ} {F : Phys → ℝ} {N : ℕ} (hF : ContDiff ℝ N F)
    (r : List (Fin 3)) (hr : r.length + 1 ≤ N) :
    dampingAmbientWord J F (outerSlowRotationLetters r ++ [none]) =
      dampingAmbientWord J F (none :: outerSlowRotationLetters r) := by
  induction r with
  | nil => rfl
  | cons i r ih =>
    simp only [List.length_cons] at hr
    have hlen : (outerSlowRotationLetters r).length = r.length := List.length_map _
    have h₁ := word_sort_finite (J := J) hF (.inr i) 1 (outerSlowRotationLetters r)
      (by rw [hlen]; omega)
    have h₂ : dampingAmbientWord J F (some (.inr i) :: (outerSlowRotationLetters r ++ [none])) =
        dampingAmbientWord J F (some (.inr i) :: none :: outerSlowRotationLetters r) := by
      funext q
      simp only [dampingAmbientWord] at ih ⊢
      rw [ih (by omega)]
    exact h₂.trans h₁

/-- A word with a derivative in the height is a word of the derivative in the height. -/
private theorem word_time_last {J : ℝ} {F : Phys → ℝ} {N : ℕ} (hF : ContDiff ℝ N F) (m : ℕ)
    (r : List (Fin 3)) (hr : r.length + 1 ≤ N) :
    dampingAmbientWord J F (List.replicate (m + 1) none ++ outerSlowRotationLetters r) =
      dampingAmbientWord J (dampingAmbientWord J F [none])
        (List.replicate m none ++ outerSlowRotationLetters r) := by
  have h₁ : List.replicate (m + 1) (none : MixedLetter) ++ outerSlowRotationLetters r =
      List.replicate m none ++ (none :: outerSlowRotationLetters r) := by
    rw [List.replicate_succ', List.append_assoc]
    rfl
  rw [h₁, outerExactWord_append, ← word_rotations_none hF r hr, ← outerExactWord_append,
    ← outerExactWord_append, List.append_assoc]

variable {ε c₀ ℓ J a b Γ C₀ R₀ : ℝ} {k n : ℕ} {D : Set UnitSphere} {Ri Gi : Space → ℝ}
  {V P : ℝ × Space → ℝ} {G : Phys → ℝ}

/-- The words of a function `G` of class `C ^ (n + 1)`, independent of the angles, which near the
point `(κ, 0, y)` of the sphere is the slow potential of Lemma 4.7. The set `D` is open, `y ∈ D`,
the slow time of `κ` is in `(a, b)`, `ε² ≤ a`, `0 < ε ≤ 1`, `J > 0`, `|V - 1| ≤ 1` at the point, and
the potential is at most `B` there. The words through order `n` are at most `B + (C₀ + 1) ε ^ (-3
n)`. -/
theorem OuterSlowSolution.potential_word_le (h : OuterSlowSolution ε c₀ ℓ (ε * J) a b k D Ri Gi V P)
    (hb : OuterSlowBounds ε Γ c₀ C₀ R₀ (ε * J) a b n D V P) (hD : IsOpen D) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hJ : 0 < J) (hC₀ : 0 ≤ C₀) (ha : ε ^ 2 ≤ a) (hG : ContDiff ℝ (n + 1 : ℕ) G)
    (hGa : ∀ (κ : ℝ) (θ θ' : ℝ × ℝ) (x : Space), G (κ, (θ, x)) = G (κ, (θ', x))) {κ B : ℝ}
    {y : UnitSphere} (hy : y ∈ D) (hκ : roundSlowPacketTime ε c₀ κ ∈ Ioo a b)
    (he : ∀ᶠ q : Phys in 𝓝 (κ, (0, (y : Space))), ‖q.2.2‖ = 1 →
      G q = P (roundSlowPacketTime ε c₀ q.1, q.2.2))
    (hV : |V (roundSlowPacketTime ε c₀ κ, (y : Space)) - 1| ≤ 1)
    (hB : |P (roundSlowPacketTime ε c₀ κ, (y : Space))| ≤ B) (θ : ℝ × ℝ) (w : List MixedLetter)
    (hw : w.length ≤ n) :
    |dampingAmbientWord J G w (κ, (θ, (y : Space)))| ≤ B + (C₀ + 1) * (ε ^ (3 * n))⁻¹ := by
  set s := roundSlowPacketTime ε c₀ κ with hs
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans hB
  have hone : 1 ≤ (ε ^ (3 * n))⁻¹ := (one_le_inv₀ (pow_pos hε _)).mpr (pow_le_one₀ hε.le hε₁)
  have hfin {x : ℝ} (hx : x ≤ (C₀ + 1) * (ε ^ (3 * n))⁻¹) : x ≤ B + (C₀ + 1) * (ε ^ (3 * n))⁻¹ :=
    hx.trans (le_add_of_nonneg_left hB₀)
  have hbig : C₀ + 1 ≤ (C₀ + 1) * (ε ^ (3 * n))⁻¹ := le_mul_of_one_le_right (by positivity) hone
  by_cases htor : ∃ i, some (.inl i) ∈ w
  · obtain ⟨i, hi⟩ := htor
    rw [word_torus_mem hGa hi, abs_zero]
    positivity
  obtain ⟨m, r, hmr, -, hsort⟩ := word_sorted_finite (J := J) hG w (by omega) (not_exists.mp htor)
  rw [hsort]
  have hlen : (outerSlowRotationPlanes r).length = r.length := List.length_map _
  have hlen' : (outerSlowRotationLetters r).length = r.length := List.length_map _
  rcases m with _ | m
  · -- No derivative in the height: rotations of the potential.
    change |dampingAmbientWord J G (outerSlowRotationLetters r) (κ, (θ, (y : Space)))| ≤ _
    rw [rotation_word_finite hJ hG hGa r (by omega) κ θ y]
    have hc : ContinuousAt (fun z : UnitSphere ↦ ((κ, (0, (z : Space))) : Phys)) y := by fun_prop
    have hev : (fun z : UnitSphere ↦ G (κ, (θ, (z : Space)))) =ᶠ[𝓝 y] fun z ↦ P (s, (z : Space)) := by
      filter_upwards [hc.eventually he] with z hz
      rw [hGa κ θ 0]
      exact hz (mem_sphere_zero_iff_norm.mp z.2)
    rw [word_scale hε.ne' J, (scaledSphereWord_congr_nhds hev _ _).eq_of_nhds, abs_mul,
      abs_of_nonneg (by positivity)]
    have hp : ε ^ (outerSlowRotationPlanes r).length ≤ 1 := pow_le_one₀ hε.le hε₁
    refine (mul_le_of_le_one_left (abs_nonneg _) hp).trans ?_
    by_cases hr : r = []
    · subst hr
      exact hB.trans (le_add_of_nonneg_right (by positivity))
    · have hr₀ : 0 < r.length := List.length_pos_iff.mpr hr
      refine hfin (le_trans ?_ hbig)
      refine (hb.potential_word_le _ (by rw [hlen]; exact hr₀) (by rw [hlen]; omega) s
        (Ioo_subset_Icc_self hκ) y hy).trans ?_
      have h₁ : ε ^ 2 * (ε ^ (-1 / 128 : ℝ)) ^ 2 ≤ 1 := by
        rw [← mul_pow]
        refine pow_le_one₀ (by positivity) ?_
        calc ε * ε ^ (-1 / 128 : ℝ) = ε ^ (1 + -1 / 128 : ℝ) := by
              rw [Real.rpow_add hε, Real.rpow_one]
          _ ≤ 1 := Real.rpow_le_one hε.le hε₁ (by norm_num)
      rw [mul_assoc]
      exact (mul_le_of_le_one_right hC₀ h₁).trans (le_add_of_nonneg_right zero_le_one)
  · -- At least one derivative in the height: words of the velocity.
    rw [word_time_last hG m r (by omega)]
    set u := List.replicate m (none : MixedLetter) ++ outerSlowRotationLetters r with hu
    have hul : u.length + 1 ≤ n := by
      rw [hu, List.length_append, List.length_replicate, hlen']
      omega
    obtain ⟨hval, hmix⟩ := mixedAt_velocity h hb hD (hG.differentiable (by simp)) hy hκ he
    have hvG : ContDiff ℝ n (outerExactSlowVelocity ε c₀ G) :=
      contDiff_outerExactSlowVelocity (by exact_mod_cast hG) ε c₀
    have hwG := hmix.outerExact_wordsAt hvG hε hε₁ hJ hC₀ (ha.trans hκ.1.le)
    have hG₁ : ContDiff ℝ n (dampingAmbientWord J G [none]) :=
      contDiff_dampingAmbientWord J hG [none] (by simp [Nat.add_comm])
    have hfun : (fun z : Phys ↦ outerExactSlowVelocity ε c₀ G (z.1, z.2.2)) =
        fun z ↦ 2 * dampingAmbientWord J G [none] (reflect ε c₀ z) := by
      funext z
      have h₁ : dampingAmbientWord J G [none] (reflect ε c₀ z) =
          dampingAmbientWord J G [none] (roundSlowPacketTime ε c₀ z.1, (0, z.2.2)) :=
        word_angle hGa [none] _ _ _ _
      rw [h₁]
      rfl
    have hr₁ : ContDiff ℝ n (fun z ↦ dampingAmbientWord J G [none] (reflect ε c₀ z)) :=
      hG₁.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
    obtain ⟨σ, hσ, hσw⟩ := word_reflect (J := J) (ε := ε) (c₀ := c₀) hG₁ u (by omega)
    have hback : reflect ε c₀ (s, (θ, (y : Space))) = (κ, (θ, (y : Space))) :=
      Prod.ext (time_time ε c₀ κ) rfl
    have hread : |dampingAmbientWord J (fun z : Phys ↦ outerExactSlowVelocity ε c₀ G (z.1, z.2.2)) u
        (s, (θ, (y : Space)))| = 2 * |dampingAmbientWord J (dampingAmbientWord J G [none]) u
          (κ, (θ, (y : Space)))| := by
      rw [hfun, congrFun (word_const_mul_finite hr₁ 2 u (by omega)) (s, (θ, (y : Space))), hσw, hback,
        abs_mul, abs_mul, abs_two, hσ, one_mul]
    refine hfin ?_
    have hnn := abs_nonneg (dampingAmbientWord J (dampingAmbientWord J G [none]) u (κ, (θ, (y : Space))))
    by_cases hu₀ : u = []
    · refine le_trans ?_ hbig
      rw [hu₀] at hread hnn ⊢
      change |outerExactSlowVelocity ε c₀ G (s, (y : Space))| = _ at hread
      rw [hval] at hread
      have h₂ : |V (s, (y : Space))| ≤ 2 := by
        have := abs_le.mp hV
        exact abs_le.mpr ⟨by linarith only [this.1], by linarith only [this.2]⟩
      linarith only [hread, h₂, hC₀]
    · have h₁ := hwG θ u (List.length_pos_iff.mpr hu₀) (by omega)
      rw [hread] at h₁
      have hτ : 0 < ε ^ (9 / 4 : ℝ) := Real.rpow_pos_of_pos hε _
      have hτ₁ : ε ^ (9 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hε.le hε₁ (by norm_num)
      have h₂ : (ε ^ (9 / 4 : ℝ)) ^ u.length ≤
          mixedWordWeight (ε ^ (1 / 2 : ℝ)) (ε ^ (9 / 4 : ℝ)) u :=
        pow_le_mixedWordWeight hτ hτ₁
          (Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)) le_rfl u le_rfl
      have h₃ : ε ^ (3 * n) ≤ (ε ^ (9 / 4 : ℝ)) ^ u.length := by
        calc ε ^ (3 * n) = (ε ^ 3) ^ n := pow_mul _ _ _
          _ ≤ (ε ^ (9 / 4 : ℝ)) ^ n := by
              refine pow_le_pow_left₀ (by positivity) ?_ n
              rw [← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
          _ ≤ _ := pow_le_pow_of_le_one hτ.le hτ₁ (by omega)
      set x := |dampingAmbientWord J (dampingAmbientWord J G [none]) u (κ, (θ, (y : Space)))|
      have h₄ : ε ^ (3 * n) * x ≤ C₀ := by
        have h₅ : ε ^ (3 * n) * (2 * x) ≤ C₀ * ε ^ (9 / 4 : ℝ) :=
          (mul_le_mul_of_nonneg_right (h₃.trans h₂) (by positivity)).trans h₁
        have h₆ : C₀ * ε ^ (9 / 4 : ℝ) ≤ C₀ := mul_le_of_le_one_right hC₀ hτ₁
        have h₇ : 0 ≤ ε ^ (3 * n) * x := mul_nonneg (pow_pos hε _).le hnn
        linarith only [h₅, h₆, h₇]
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hε _), mul_comm]
      exact h₄.trans (le_add_of_nonneg_right zero_le_one)

/-- The potential of the slow solution at a time of the interval, from its trace. -/
theorem OuterSlowSolution.abs_potential_le (h : OuterSlowSolution ε c₀ ℓ J a b k D Ri Gi V P)
    {y : UnitSphere} (hy : y ∈ D) (hV : ∀ t ∈ Icc a b, |V (t, (y : Space)) - 1| ≤ 1) {t : ℝ}
    (ht : t ∈ Icc a b) : |P (t, (y : Space))| ≤ |Gi y| + (t - a) := by
  have hbd : ∀ s ∈ Icc a b, ‖-(1 / 2 : ℝ) * V (s, (y : Space))‖ ≤ 1 := fun s hs ↦ by
    have h₁ := abs_le.mp (hV s hs)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [h₁.1, h₁.2]
  have h₁ := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ h.potential_rate s hs y hy) hbd ⟨le_rfl, ht.1.trans ht.2⟩ ht
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1),
    h.potential_initial y hy] at h₁
  have h₂ : P (t, (y : Space)) = Gi y + (P (t, (y : Space)) - Gi y) := by ring
  rw [h₂]
  exact (abs_add_le _ _).trans (add_le_add le_rfl h₁)

end NLW
