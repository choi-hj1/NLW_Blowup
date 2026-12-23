module

public import NLW.Acoustic.OuterDampingAmbient
public import NLW.Acoustic.OuterSlowVanish
public import NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.OuterSlowVanish
import all NLW.Acoustic.FinitePhysicalDiskEnergy
import all NLW.Acoustic.FinitePhysicalMixedTame
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.OuterExactField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Energy on shrinking slow disks with polynomial growth

Section 4.4, (4.22), and Section 6.2, Proposition 6.3. A density and its fluxes in the torus and
rotation directions satisfy a balance with the coefficient `C / s`. The radius of the disk decreases
with the speed `v s ^ (-1/2)`, which dominates the lateral flux. Then the integral of the density
over the disks grows at most by the factor `(s / a) ^ C`.

The results summarized here hold under the hypotheses of `outerExact_disk_energy`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Phys" => AcousticPhysicalSectionPoint
local notation "X" => OuterTorus × UnitSphere
local notation "μ" => outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "flow" => finiteAcousticTangentialFlow

local instance instCompactSpaceUnitSphereOuterExactDiskEnergy : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- The disk about `p` of initial radius `ρ` whose radius decreases with the speed
`v s ^ (-1/2)`, in the chord distance of the sphere of radius `Q`. -/
@[expose] def outerExactShrunk (Q a ρ v : ℝ) (p : UnitSphere) (t : ℝ) : Set UnitSphere :=
  {y | Q * ‖(y : Space) - p‖ < ρ - v * outerSlowReach a t}

theorem outerExactShrunk_anti {Q a ρ v : ℝ} (hv : 0 ≤ v) {p : UnitSphere} {s t : ℝ} (h : s ≤ t) :
    outerExactShrunk Q a ρ v p t ⊆ outerExactShrunk Q a ρ v p s := fun _ hy ↦
  lt_of_lt_of_le hy (sub_le_sub_left (mul_le_mul_of_nonneg_left (outerSlowReach_mono a h) hv) ρ)

/-- A level function for the shrinking disks. -/
private theorem exists_shrunk_level {Q a b ρ v : ℝ} (ha : 0 < a) (hab : a < b) (hv : 0 ≤ v)
    (hρ : v * outerSlowReach a b < ρ) (p : UnitSphere) :
    ∃ H : ℝ → ℝ, ContDiff ℝ 1 H ∧
      (∀ t ∈ Ioo a b, deriv H t = (ρ - v * outerSlowReach a t) * (v * (1 / √t))) ∧
      ∀ t ∈ Icc a b, ∀ x : X, 0 < Q →
        (H t < -outerExactHeight Q p x ↔ x.2 ∈ outerExactShrunk Q a ρ v p t) := by
  have hr : ContDiffOn ℝ ∞ (fun t => -(ρ - v * outerSlowReach a t) ^ 2 / 2) (Icc a b) := by
    have hs : ContDiffOn ℝ ∞ (fun t : ℝ => √t) (Icc a b) := fun t ht =>
      (Real.contDiffAt_sqrt (ha.trans_le ht.1).ne').contDiffWithinAt
    exact (((contDiffOn_const.sub (contDiffOn_const.mul
      (contDiffOn_const.mul (hs.sub contDiffOn_const)))).pow 2).neg).div_const 2
  obtain ⟨H, hH, he⟩ := exists_contDiff_eqOn_roundSlow_Icc hab hr
  refine ⟨H, hH.of_le (by simp), fun t ht => ?_, fun t ht x hQ => ?_⟩
  · have hd := ((((hasDerivAt_outerSlowReach a (ha.trans ht.1)).const_mul v).const_sub ρ).pow 2).neg.div_const 2
    have h := hd.congr_of_eventuallyEq (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) he)
    rw [h.deriv]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  · have hpos : 0 < ρ - v * outerSlowReach a t := by
      linarith only [hρ, mul_le_mul_of_nonneg_left (outerSlowReach_mono a ht.2) hv]
    rw [he ht, outerExactHeight_eq]
    change _ ↔ Q * ‖(x.2 : Space) - p‖ < ρ - v * outerSlowReach a t
    rw [← sq_lt_sq₀ (mul_nonneg hQ.le (norm_nonneg _)) hpos.le]
    constructor <;> intro h <;> linarith only [h]

/-- A function with `E' ≤ (C / t) E` grows at most like `t ^ C`. -/
private theorem power_gronwall {a b C : ℝ} {E : ℝ → ℝ} (ha : 0 < a) (hE : ContinuousOn E (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt E (deriv E t) t ∧ deriv E t ≤ C / t * E t) {t : ℝ}
    (ht : t ∈ Icc a b) : E t ≤ (t / a) ^ C * E a := by
  have hpos (s : ℝ) (hs : s ∈ Icc a b) : 0 < s := ha.trans_le hs.1
  let F (s : ℝ) := s ^ (-C) * E s
  have hF : ContinuousOn F (Icc a b) :=
    (continuousOn_id.rpow_const fun s hs ↦ Or.inl (hpos s hs).ne').mul hE
  have hFd (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt F
      (s ^ (-C) * (deriv E s - C / s * E s)) s := by
    have hs₀ := ha.trans hs.1
    refine ((Real.hasDerivAt_rpow_const (p := -C) (Or.inl hs₀.ne')).mul (hd s hs).1).congr_deriv ?_
    rw [Real.rpow_sub_one hs₀.ne']
    field_simp
    ring
  have hanti : AntitoneOn F (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hF (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs
      exact (hFd s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      rw [(hFd s hs).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (ha.trans hs.1).le _)
        (sub_nonpos.mpr (hd s hs).2)
  have h : t ^ (-C) * E t ≤ a ^ (-C) * E a := hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  have ht₀ := hpos t ht
  have h₁ : t ^ C * t ^ (-C) = 1 := by rw [← Real.rpow_add ht₀, add_neg_cancel, Real.rpow_zero]
  calc E t = t ^ C * (t ^ (-C) * E t) := by rw [← mul_assoc, h₁, one_mul]
    _ ≤ t ^ C * (a ^ (-C) * E a) := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ht₀.le _)
    _ = _ := by rw [Real.div_rpow ht₀.le ha.le, Real.rpow_neg ha.le]; ring

/-- The energy estimate on shrinking disks, for `0 < a < b` and `v * outerSlowReach a b < ρ`. The
density `e` and the fluxes `P` are of class `C¹` and periodic in the angles. On the disks
`outerExactShrunk`, for `a < t < b`, the balance holds with the coefficient `C / t`, and the flux
towards `p`, weighted as in `hspeed`, is at most `(ρ - v * outerSlowReach a t) v t ^ (-1/2)` times
the density. No sign of `e` is assumed. -/
theorem outerExact_disk_energy {Q a b ρ v C : ℝ} (hQ : 0 < Q) (ha : 0 < a) (hab : a < b)
    (hv : 0 ≤ v) (hρ : v * outerSlowReach a b < ρ) (p : UnitSphere) {e : Phys → ℝ}
    {P : Letter → Phys → ℝ} (he : ContDiff ℝ 1 e) (hP : ∀ j, ContDiff ℝ 1 (P j))
    (hep : DampingPeriodic e) (hPp : ∀ j, DampingPeriodic (P j))
    (hbal : ∀ t ∈ Ioo a b, ∀ (θ : ℝ × ℝ), ∀ y ∈ outerExactShrunk Q a ρ v p t,
      dampingAmbientWord Q e [none] (t, (θ, (y : Space))) +
        ∑ j, dampingAmbientWord Q (P j) [some j] (t, (θ, (y : Space))) ≤
          C / t * e (t, (θ, (y : Space))))
    (hspeed : ∀ t ∈ Ioo a b, ∀ (θ : ℝ × ℝ), ∀ y ∈ outerExactShrunk Q a ρ v p t,
      ∑ j, (Q ^ 2 * ⟪(y : Space), outerExactStep Q j (p : Space)⟫_ℝ) * P j (t, (θ, (y : Space))) ≤
        (ρ - v * outerSlowReach a t) * (v * (1 / √t)) * e (t, (θ, (y : Space)))) :
    ∀ t ∈ Icc a b, ∫ x in {x : X | x.2 ∈ outerExactShrunk Q a ρ v p t}, dampingDescend e t x ∂μ ≤
      (t / a) ^ C * ∫ x in {x : X | x.2 ∈ outerExactShrunk Q a ρ v p a}, dampingDescend e a x ∂μ := by
  obtain ⟨H, hH, hH', hreg⟩ := exists_shrunk_level (Q := Q) ha hab hv hρ p
  let height : X → ℝ := fun x => -outerExactHeight Q p x
  let hx : Letter → X → ℝ := fun j x => Q ^ 2 * ⟪(x.2 : Space), outerExactStep Q j (p : Space)⟫_ℝ
  have hhc : Continuous height := (continuous_outerExactHeight Q p).neg
  let e' := dampingDescend e
  let q := dampingDescend (dampingAmbientWord Q e [none])
  let P' (j : Letter) := dampingDescend (P j)
  let d (j : Letter) := dampingDescend (dampingAmbientWord Q (P j) [some j])
  let B : ℝ → X → ℝ := fun t x => q t x + ∑ j, d j t x
  have wc {f : Phys → ℝ} (hf : ContDiff ℝ 1 f) (hfp : DampingPeriodic f) (w : List AcousticMixedLetter)
      (hw : w.length ≤ 1) : Continuous (uncurry (dampingDescend (dampingAmbientWord Q f w))) :=
    continuous_dampingDescend_word Q (k := 1) (by exact_mod_cast hf) hfp w hw
  have hec : Continuous (uncurry e') := wc he hep [] zero_le_one
  have hqc : Continuous (uncurry q) := wc he hep [none] le_rfl
  have hPc (j : Letter) : Continuous (uncurry (P' j)) := wc (hP j) (hPp j) [] zero_le_one
  have hdc (j : Letter) : Continuous (uncurry (d j)) := wc (hP j) (hPp j) [some j] le_rfl
  have hBc : Continuous (uncurry B) := hqc.add (continuous_finsetSum _ fun j _ ↦ hdc j)
  -- Reading a descended function at real angles.
  have hlift (x : X) : ∃ (θ : ℝ × ℝ), ((((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x.2) : X) = x := by
    obtain ⟨⟨x₁, x₂⟩, z⟩ := x
    obtain ⟨r₁, rfl⟩ := QuotientAddGroup.mk_surjective x₁
    obtain ⟨r₂, rfl⟩ := QuotientAddGroup.mk_surjective x₂
    exact ⟨(r₁, r₂), rfl⟩
  have hBle (t : ℝ) (ht : t ∈ Ioo a b) (x : X) (hxt : H t < height x) : B t x ≤ C / t * e' t x := by
    have hy := (hreg t (Ioo_subset_Icc_self ht) x hQ).mp hxt
    obtain ⟨θ, hθ⟩ := hlift x
    have h := hbal t ht θ x.2 hy
    have hd (j : Letter) : d j t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x.2) =
        dampingAmbientWord Q (P j) [some j] (t, (θ, (x.2 : Space))) :=
      ((hPp j).word (J := Q) [some j]).descend_eq t θ x.2
    rw [← hθ]
    simp only [B, q, e', (hep.word (J := Q) _).descend_eq, hd, hep.descend_eq]
    exact h
  have hmain (k : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
      ∫ x, finiteAcousticDiskCutoff k H height t x * e' t x ∂μ ≤
        (t / a) ^ C * ∫ x, finiteAcousticDiskCutoff k H height a x * e' a x ∂μ := by
    let χ := finiteAcousticDiskCutoff k H height
    have hχc : Continuous (uncurry χ) := Real.smoothTransition.continuous.comp
      (continuous_const.mul ((hhc.comp continuous_snd).sub (hH.continuous.comp continuous_fst)))
    have hχ₀ (t : ℝ) (x : X) (h : ¬ H t < height x) : χ t x = 0 :=
      Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k)
        (sub_nonpos.mpr (le_of_not_gt h)))
    refine power_gronwall (E := fun s ↦ ∫ x, χ s x * e' s x ∂μ) ha
      (disk_cutoff_continuousOn hH.continuous hhc hec.continuousOn k) (fun s hs ↦ ?_) ht
    have h := finiteAcousticDisk_cutoff_energy (K := 0) (J := Q) hH hhc (hx := hx)
      (fun j => continuous_const.mul ((continuous_subtypeVal.comp continuous_snd).inner continuous_const))
      (fun j s x => (hasDerivAt_outerExactHeight Q p j s x).neg.congr_deriv (neg_neg _))
      (e := e') (q := q) (B := B) (p := P') (d := d) hec.continuousOn hqc.continuousOn
      (fun s _ x => ?_) (fun s _ j => (hPc j).uncurry_left s) (fun s _ j => (hdc j).uncurry_left s)
      (fun s _ j r x => ?_) (fun s _ x => ?_) (fun s _ => hBc.uncurry_left s)
      (fun s hs x hxs => ?_) k hs
    · refine ⟨h.1, h.2.trans ?_⟩
      rw [zero_mul, zero_add, ← integral_const_mul]
      refine integral_mono (disk_integrable ((hχc.uncurry_left s).mul (hBc.uncurry_left s)))
        (disk_integrable (continuous_const.mul ((hχc.uncurry_left s).mul (hec.uncurry_left s)))) fun x ↦ ?_
      by_cases hxt : H s < height x
      · have hn : 0 ≤ χ s x := Real.smoothTransition.nonneg _
        exact (mul_le_mul_of_nonneg_left (hBle s hs x hxt) hn).trans_eq (mul_left_comm _ _ _)
      · have h0 : χ s x = 0 := hχ₀ s x hxt
        change χ s x * B s x ≤ C / s * (χ s x * e' s x)
        rw [h0, zero_mul, zero_mul, mul_zero]
    · have h := hasMixedJets_dampingDescend Q (s - 1) (s + 1) (k := 1) (by exact_mod_cast he) hep []
        (by simp) none s ⟨by linarith, by linarith⟩ x
      have h' := HasDerivAt.comp_sub_const s s (by rw [sub_self]; exact h)
      refine h'.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
      simp [mixedCurve, e']
    · refine outerExact_hasDerivAt_flow (f := P' j s) (q := d j s) (fun x ↦ ?_) r x
      exact hasMixedJets_dampingDescend Q (s - 1) (s + 1) (k := 1) (by exact_mod_cast hP j) (hPp j) []
        (by simp) (some j) s ⟨by linarith, by linarith⟩ x
    · rw [zero_mul, zero_add]
    · have hy := (hreg s (Ioo_subset_Icc_self hs) x hQ).mp hxs
      obtain ⟨θ, hθ⟩ := hlift x
      have h := hspeed s hs θ x.2 hy
      rw [hH' s hs, ← hθ]
      simp only [hx, P', e', hep.descend_eq, (fun j ↦ (hPp j).descend_eq)]
      exact h
  intro t ht
  have haI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hset (s : ℝ) (hs : s ∈ Icc a b) : {x : X | H s < height x} =
      {x : X | x.2 ∈ outerExactShrunk Q a ρ v p s} := Set.ext fun x ↦ hreg s hs x hQ
  have hlim (s : ℝ) := tendsto_disk_cutoff_integral (H := H) hhc (disk_integrable (hec.uncurry_left s)) s
  have h := le_of_tendsto_of_tendsto' (hlim t) ((hlim a).const_mul ((t / a) ^ C)) fun k ↦ hmain k t ht
  rwa [hset t ht, hset a haI] at h

end NLW
