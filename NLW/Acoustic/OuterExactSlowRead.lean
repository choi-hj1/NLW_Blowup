module

public import NLW.Acoustic.OuterExactSlowWord
public import NLW.Acoustic.OuterSlowCap
import all NLW.Acoustic.OuterExactSlowWord
import all NLW.Acoustic.OuterSlowCap
import all NLW.Acoustic.OuterDampingAmbient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The velocity of a smooth reference near the slow solution

Section 6.3, (6.9) on the slow disks. The potential of Lemma 4.7 is a function `G` of finite
regularity. A smooth function `f` independent of the angles whose words are close to those of `G` at
a point has a velocity with the weighted bounds of the lemma there.

The results summarized here hold under the hypotheses of `OuterSlowSolution.outerExact_velocity`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter
local notation "ω" => mixedWordWeight

/-- The velocity read from a potential which does not depend on the angles, in the slow
time. -/
@[expose] noncomputable def outerExactSlowVelocity (ε c₀ : ℝ) (G : Phys → ℝ) (p : ℝ × Space) : ℝ :=
  2 * fderiv ℝ G (roundSlowPacketTime ε c₀ p.1, (0, p.2)) (1, 0)

/-- The reflection of the time. -/
private noncomputable def reflect (ε c₀ : ℝ) (z : Phys) : Phys := (roundSlowPacketTime ε c₀ z.1, z.2)

private noncomputable def reflectLinear : Phys →L[ℝ] Phys :=
  (-ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E)

private theorem hasFDerivAt_reflect (ε c₀ : ℝ) (z : Phys) :
    HasFDerivAt (reflect ε c₀) reflectLinear z :=
  (hasFDerivAt_fst.const_sub (1 + ε ^ 2 * c₀)).prodMk hasFDerivAt_snd

/-- The words of a function read at the reflected time agree up to signs. -/
private theorem word_reflect {J ε c₀ : ℝ} {H : Phys → ℝ} {N : ℕ} (hH : ContDiff ℝ N H) (w : List MixedLetter)
    (hw : w.length ≤ N) : ∃ s : ℝ, |s| = 1 ∧ ∀ z : Phys,
      dampingAmbientWord J (fun z ↦ H (reflect ε c₀ z)) w z = s * dampingAmbientWord J H w (reflect ε c₀ z) := by
  induction w with
  | nil => exact ⟨1, abs_one, fun z ↦ (one_mul _).symm⟩
  | cons j w ih =>
    simp only [List.length_cons] at hw
    obtain ⟨s, hs, h⟩ := ih (by omega)
    have hc : ContDiff ℝ 1 (dampingAmbientWord J H w) := contDiff_dampingAmbientWord J hH w (by omega)
    have hd (z : Phys) : fderiv ℝ (dampingAmbientWord J (fun z ↦ H (reflect ε c₀ z)) w) z
        (dampingVelocity J j z) = s * fderiv ℝ (dampingAmbientWord J H w) (reflect ε c₀ z)
          (reflectLinear (dampingVelocity J j z)) := by
      have h₁ := ((hc.differentiable (by simp) (reflect ε c₀ z)).hasFDerivAt.comp z
        (hasFDerivAt_reflect ε c₀ z)).const_mul s
      have h₂ : fderiv ℝ (fun z ↦ s * dampingAmbientWord J H w (reflect ε c₀ z)) z = _ := h₁.fderiv
      rw [show dampingAmbientWord J (fun z ↦ H (reflect ε c₀ z)) w = _ from funext h, h₂]
      rfl
    cases j with
    | none =>
      refine ⟨-s, by rw [abs_neg, hs], fun z ↦ (hd z).trans ?_⟩
      have hv : reflectLinear (dampingVelocity J none z) = -dampingVelocity J none (reflect ε c₀ z) := by
        change ((-(1 : ℝ), (0 : E)) : Phys) = -((1, 0) : Phys)
        simp
      rw [hv, map_neg]
      change s * -fderiv ℝ (dampingAmbientWord J H w) _ _ = -s * fderiv ℝ (dampingAmbientWord J H w) _ _
      ring
    | some l =>
      refine ⟨s, hs, fun z ↦ (hd z).trans ?_⟩
      have hv : reflectLinear (dampingVelocity J (some l) z) = dampingVelocity J (some l) (reflect ε c₀ z) := by
        change ((-(0 : ℝ), flowVelocity J z.2 l) : Phys) = (0, flowVelocity J z.2 l)
        rw [neg_zero]
      rw [hv]
      rfl

private theorem word_const_mul_finite {J : ℝ} {F : Phys → ℝ} {N : ℕ} (hF : ContDiff ℝ N F) (c : ℝ)
    (w : List MixedLetter) (hw : w.length ≤ N) :
    dampingAmbientWord J (fun z ↦ c * F z) w = fun z ↦ c * dampingAmbientWord J F w z := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    simp only [List.length_cons] at hw
    have hc : ContDiff ℝ 1 (dampingAmbientWord J F w) := contDiff_dampingAmbientWord J hF w (by omega)
    funext z
    change fderiv ℝ (dampingAmbientWord J (fun z ↦ c * F z) w) z _ = c * fderiv ℝ (dampingAmbientWord J F w) z _
    rw [ih (by omega), fderiv_const_mul (hc.differentiable (by simp) z)]
    rfl

variable {ε c₀ ℓ J a b Γ C₀ R₀ : ℝ} {k n : ℕ} {D : Set UnitSphere} {Ri Gi : Space → ℝ}
  {V P : ℝ × Space → ℝ} {G f : Phys → ℝ}

theorem contDiff_outerExactSlowVelocity {m : ℕ∞ω} {G : Phys → ℝ} (hG : ContDiff ℝ (m + 1) G) (ε c₀ : ℝ) :
    ContDiff ℝ m (outerExactSlowVelocity ε c₀ G) := by
  have h₁ : ContDiff ℝ m (fun p : ℝ × Space ↦ ((roundSlowPacketTime ε c₀ p.1, (0, p.2)) : Phys)) :=
    (contDiff_const.sub contDiff_fst).prodMk (contDiff_const.prodMk contDiff_snd)
  exact contDiff_const.mul (((hG.fderiv_right le_rfl).comp h₁).clm_apply contDiff_const)

/-- The mixed bounds of Lemma 4.7 for the velocity of a potential of class `C¹` which agrees with
the slow potential near the point. -/
private theorem mixedAt_velocity (h : OuterSlowSolution ε c₀ ℓ (ε * J) a b k D Ri Gi V P)
    (hb : OuterSlowBounds ε Γ c₀ C₀ R₀ (ε * J) a b n D V P) (hD : IsOpen D) (hG : Differentiable ℝ G) {κ : ℝ}
    {y : UnitSphere} (hy : y ∈ D) (hκ : roundSlowPacketTime ε c₀ κ ∈ Ioo a b)
    (he : ∀ᶠ q : Phys in 𝓝 (κ, (0, (y : Space))), ‖q.2.2‖ = 1 →
      G q = P (roundSlowPacketTime ε c₀ q.1, q.2.2)) :
    outerExactSlowVelocity ε c₀ G (roundSlowPacketTime ε c₀ κ, (y : Space)) =
        V (roundSlowPacketTime ε c₀ κ, (y : Space)) ∧
      OuterSlowMixedAt ε C₀ (ε * J) n (outerExactSlowVelocity ε c₀ G) (roundSlowPacketTime ε c₀ κ) y := by
  set s := roundSlowPacketTime ε c₀ κ with hs
  have hc : Continuous (roundSlowPacketTime ε c₀) := by
    unfold roundSlowPacketTime
    fun_prop
  have hread {s' : ℝ} {y' : UnitSphere} (hs' : s' ∈ Ioo a b) (hy' : y' ∈ D)
      (he' : ∀ᶠ q : Phys in 𝓝 (roundSlowPacketTime ε c₀ s', (0, (y' : Space))), ‖q.2.2‖ = 1 →
        G q = P (roundSlowPacketTime ε c₀ q.1, q.2.2)) :
      outerExactSlowVelocity ε c₀ G (s', (y' : Space)) = V (s', (y' : Space)) := by
    have h₁ := radial_eq h hy' hG (by rwa [time_time]) he'
    change 2 * fderiv ℝ G _ _ = _
    rw [h₁, time_time]
    ring
  have hbase : ((roundSlowPacketTime ε c₀ s, (0, (y : Space))) : Phys) = (κ, (0, (y : Space))) := by
    rw [hs, time_time]
  have hcont : ContinuousAt (fun p : ℝ × UnitSphere ↦
      ((roundSlowPacketTime ε c₀ p.1, (0, (p.2 : Space))) : Phys)) (s, y) :=
    ((hc.comp continuous_fst).prodMk (continuous_const.prodMk
      (continuous_subtypeVal.comp continuous_snd))).continuousAt
  have hev : ∀ᶠ p : ℝ × UnitSphere in 𝓝 (s, y),
      outerExactSlowVelocity ε c₀ G (p.1, (p.2 : Space)) = V (p.1, (p.2 : Space)) := by
    have h₁ : ∀ᶠ p : ℝ × UnitSphere in 𝓝 (s, y), p ∈ Ioo a b ×ˢ D :=
      (isOpen_Ioo.prod hD).mem_nhds ⟨hκ, hy⟩
    have h₂ := hcont.eventually (hbase ▸ he.eventually_nhds)
    filter_upwards [h₁, h₂] with p hp hp' using hread hp.1 hp.2 hp'
  refine ⟨hev.self_of_nhds, fun j w hw₀ hw ↦ ?_⟩
  have h₁ := hb.mixed_le j w hw₀ hw s (Ioo_subset_Icc_self hκ) y hy
  have h₂ : (fun t ↦ scaledSphereWord (ε * J) w (fun z ↦ outerExactSlowVelocity ε c₀ G (t, (z : Space))) y) =ᶠ[𝓝 s]
      fun t ↦ scaledSphereWord (ε * J) w (fun z ↦ V (t, (z : Space))) y := by
    filter_upwards [hev.curry_nhds] with t ht using (scaledSphereWord_congr_nhds ht (ε * J) w).eq_of_nhds
  have h₃ : iteratedDerivWithin j (fun t ↦ scaledSphereWord (ε * J) w (fun z ↦ V (t, (z : Space))) y)
      (Icc a b) s = iteratedDeriv j
        (fun t ↦ scaledSphereWord (ε * J) w (fun z ↦ V (t, (z : Space))) y) s := by
    have hset : Icc a b =ᶠ[𝓝 s] (univ : Set ℝ) :=
      Filter.eventuallyEqSet_univ.mpr (Icc_mem_nhds hκ.1 hκ.2)
    rw [iteratedDerivWithin, iteratedFDerivWithin_congr_set hset, iteratedFDerivWithin_univ]
    rfl
  rw [(h₂.iteratedDeriv_eq j), ← h₃]
  exact h₁

/-- Section 6.3, (6.9) on the slow disks. The velocity of a smooth function `f` independent of the
angles, whose words through order `n + 1` at the point `(κ, 0, y)` are within `η ≤ ε ^ (9 / 4) / 2`
of those of a potential `G` of class `C ^ (n + 1)` equal to the slow potential near the point. It is
within `2 η` of the slow velocity and has the weighted word bounds with the constant `C₀ + 1`. Here
`ε ≤ 1`, `ε² ≤ a`, `G` is independent of the angles, the set `D` is open, and the point has `y ∈ D`
and slow time in `(a, b)`. -/
theorem OuterSlowSolution.outerExact_velocity (h : OuterSlowSolution ε c₀ ℓ (ε * J) a b k D Ri Gi V P)
    (hb : OuterSlowBounds ε Γ c₀ C₀ R₀ (ε * J) a b n D V P) (hD : IsOpen D) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hJ : 0 < J) (hC₀ : 0 ≤ C₀) (ha : ε ^ 2 ≤ a) (hG : ContDiff ℝ (n + 1 : ℕ) G) (hf : ContDiff ℝ ∞ f)
    (hGa : ∀ (κ : ℝ) (θ θ' : ℝ × ℝ) (x : Space), G (κ, (θ, x)) = G (κ, (θ', x)))
    (hfa : ∀ (κ : ℝ) (θ θ' : ℝ × ℝ) (x : Space), f (κ, (θ, x)) = f (κ, (θ', x))) {κ η : ℝ}
    {y : UnitSphere} (hy : y ∈ D) (hκ : roundSlowPacketTime ε c₀ κ ∈ Ioo a b)
    (he : ∀ᶠ q : Phys in 𝓝 (κ, (0, (y : Space))), ‖q.2.2‖ = 1 →
      G q = P (roundSlowPacketTime ε c₀ q.1, q.2.2))
    (hclose : ∀ v : List MixedLetter, v.length ≤ n + 1 →
      ‖dampingAmbientWord J (fun x ↦ f x - G x) v (κ, (0, (y : Space)))‖ ≤ η)
    (hη : 2 * η ≤ ε ^ (9 / 4 : ℝ)) :
    |outerExactSlowVelocity ε c₀ f (roundSlowPacketTime ε c₀ κ, (y : Space)) -
        V (roundSlowPacketTime ε c₀ κ, (y : Space))| ≤ 2 * η ∧
      OuterSlowWordsAt ε (C₀ + 1) J n (outerExactSlowVelocity ε c₀ f) (roundSlowPacketTime ε c₀ κ) y := by
  have hGd : Differentiable ℝ G := hG.differentiable (by simp)
  obtain ⟨hval, hmix⟩ := mixedAt_velocity h hb hD hGd hy hκ he
  have hvG : ContDiff ℝ n (outerExactSlowVelocity ε c₀ G) :=
    contDiff_outerExactSlowVelocity (by exact_mod_cast hG) ε c₀
  have hwG := hmix.outerExact_wordsAt hvG hε hε₁ hJ hC₀ (ha.trans hκ.1.le)
  let d : Phys → ℝ := fun x ↦ f x - G x
  have hfn : ContDiff ℝ (n + 1 : ℕ) f := hf.of_le (WithTop.coe_le_coe.mpr le_top)
  have hd : ContDiff ℝ (n + 1 : ℕ) d := hfn.sub hG
  have hda : ∀ (κ : ℝ) (θ θ' : ℝ × ℝ) (x : Space), d (κ, (θ, x)) = d (κ, (θ', x)) := fun κ θ θ' x ↦
    congrArg₂ (· - ·) (hfa κ θ θ' x) (hGa κ θ θ' x)
  have hd₁ : ContDiff ℝ n (dampingAmbientWord J d [none]) :=
    contDiff_dampingAmbientWord J hd [none] (by simp [Nat.add_comm])
  -- The velocity of the difference as a word at the reflected time.
  have hvd (z : Phys) : outerExactSlowVelocity ε c₀ f (z.1, z.2.2) - outerExactSlowVelocity ε c₀ G (z.1, z.2.2) =
      2 * dampingAmbientWord J d [none] (reflect ε c₀ z) := by
    have h₁ : dampingAmbientWord J d [none] (reflect ε c₀ z) =
        dampingAmbientWord J d [none] (roundSlowPacketTime ε c₀ z.1, (0, z.2.2)) := word_angle hda [none] _ _ _ _
    have h₂ : fderiv ℝ d (roundSlowPacketTime ε c₀ z.1, (0, z.2.2)) =
        fderiv ℝ f _ - fderiv ℝ G _ :=
      fderiv_fun_sub (hf.differentiable (by simp) _) (hGd _)
    rw [h₁]
    change _ = 2 * fderiv ℝ d _ (1, 0)
    rw [h₂]
    simp only [outerExactSlowVelocity, sub_apply]
    ring
  have hback : reflect ε c₀ (roundSlowPacketTime ε c₀ κ, (0, (y : Space))) = (κ, (0, (y : Space))) :=
    Prod.ext (time_time ε c₀ κ) rfl
  constructor
  · rw [← hval]
    have h₁ := hvd (roundSlowPacketTime ε c₀ κ, (0, (y : Space)))
    simp only at h₁
    rw [h₁, hback, abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left (hclose [none] (by simp)) zero_le_two
  · intro θ w hw₀ hw
    have hvf : ContDiff ℝ n (outerExactSlowVelocity ε c₀ f) :=
      contDiff_outerExactSlowVelocity (by exact_mod_cast hfn) ε c₀
    have hproj : ContDiff ℝ n (fun z : Phys ↦ (z.1, z.2.2)) := contDiff_fst.prodMk contDiff_snd.snd
    have hsub := congrFun (dampingAmbientWord_sub J (hvf.comp hproj) (hvG.comp hproj) w hw)
      (roundSlowPacketTime ε c₀ κ, (θ, (y : Space)))
    obtain ⟨s, hs, hsw⟩ := word_reflect (J := J) (ε := ε) (c₀ := c₀) hd₁ w hw
    have hr : ContDiff ℝ n (fun z ↦ dampingAmbientWord J d [none] (reflect ε c₀ z)) :=
      hd₁.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
    have hword : dampingAmbientWord J (fun z : Phys ↦ outerExactSlowVelocity ε c₀ f (z.1, z.2.2) -
        outerExactSlowVelocity ε c₀ G (z.1, z.2.2)) w (roundSlowPacketTime ε c₀ κ, (θ, (y : Space))) =
          2 * (s * dampingAmbientWord J d (w ++ [none]) (κ, (0, (y : Space)))) := by
      rw [show (fun z : Phys ↦ outerExactSlowVelocity ε c₀ f (z.1, z.2.2) -
        outerExactSlowVelocity ε c₀ G (z.1, z.2.2)) = fun z ↦ 2 * dampingAmbientWord J d [none]
          (reflect ε c₀ z) from funext hvd, word_const_mul_finite hr 2 w hw]
      refine (congrArg (2 * ·) (hsw _)).trans ?_
      refine congrArg (fun x ↦ 2 * (s * x)) ?_
      rw [outerExactWord_append]
      have h₁ : reflect ε c₀ (roundSlowPacketTime ε c₀ κ, (θ, (y : Space))) = (κ, (θ, (y : Space))) :=
        Prod.ext (time_time ε c₀ κ) rfl
      rw [h₁]
      exact word_angle (word_angle hda [none]) w _ _ _ _
    have hsmall : |dampingAmbientWord J (fun z : Phys ↦ outerExactSlowVelocity ε c₀ f (z.1, z.2.2) -
        outerExactSlowVelocity ε c₀ G (z.1, z.2.2)) w (roundSlowPacketTime ε c₀ κ, (θ, (y : Space)))| ≤
          ε ^ (9 / 4 : ℝ) := by
      rw [hword, abs_mul, abs_two, abs_mul, hs, one_mul]
      exact (mul_le_mul_of_nonneg_left (hclose _ (by simp; omega)) zero_le_two).trans hη
    have hmain := hwG θ w hw₀ hw
    have hlam : 0 < ε ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hε _
    have htau : 0 < ε ^ (9 / 4 : ℝ) := Real.rpow_pos_of_pos hε _
    have hω₀ := (mixedWordWeight_pos hlam htau w).le
    have hω₁ : ω (ε ^ (1 / 2 : ℝ)) (ε ^ (9 / 4 : ℝ)) w ≤ 1 := mixedWordWeight_le_one hlam htau
      (Real.rpow_le_one hε.le hε₁ (by norm_num)) (Real.rpow_le_one hε.le hε₁ (by norm_num)) w
    have hsplit : dampingAmbientWord J (fun z : Phys ↦ outerExactSlowVelocity ε c₀ f (z.1, z.2.2)) w
        (roundSlowPacketTime ε c₀ κ, (θ, (y : Space))) =
        dampingAmbientWord J (fun z : Phys ↦ outerExactSlowVelocity ε c₀ G (z.1, z.2.2)) w
          (roundSlowPacketTime ε c₀ κ, (θ, (y : Space))) +
        dampingAmbientWord J (fun z : Phys ↦ outerExactSlowVelocity ε c₀ f (z.1, z.2.2) -
          outerExactSlowVelocity ε c₀ G (z.1, z.2.2)) w (roundSlowPacketTime ε c₀ κ, (θ, (y : Space))) := by
      rw [show dampingAmbientWord J (fun z : Phys ↦ outerExactSlowVelocity ε c₀ f (z.1, z.2.2) -
        outerExactSlowVelocity ε c₀ G (z.1, z.2.2)) w (roundSlowPacketTime ε c₀ κ, (θ, (y : Space))) = _ from hsub]
      exact (add_sub_cancel _ _).symm
    rw [hsplit]
    calc _ ≤ ω (ε ^ (1 / 2 : ℝ)) (ε ^ (9 / 4 : ℝ)) w * (|_| + |_|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) hω₀
      _ ≤ C₀ * ε ^ (9 / 4 : ℝ) + 1 * ε ^ (9 / 4 : ℝ) := by
        rw [mul_add]
        exact add_le_add hmain (mul_le_mul hω₁ hsmall (abs_nonneg _) zero_le_one)
      _ = _ := by ring

end NLW
