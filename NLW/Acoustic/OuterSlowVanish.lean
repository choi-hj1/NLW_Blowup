module

public import NLW.Acoustic.OuterSlowEnergy
import all NLW.Acoustic.FinitePhysicalDiskEnergy
import NLW.Angular.RoundSlowCommonLifespan
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniqueness for the linear slow system on shrinking disks

Lemma 4.7 (Section 4.5), domains of dependence. A solution of `A w_s + Δ_y g / 2 = c w`, `g_s = -w /
2` with `A ≥ s / 2`, `A_s + 2 c ≤ K A` for a finite `K ≥ 0`, and zero data on a disk about any
center vanishes on the disks whose radius is smaller by `outerSlowReach`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "X" => OuterTorus × UnitSphere
local notation "μ" => outerTransverseMeasure
local notation "L" => ShiftedAcousticTangentialLetter
local notation "flow" => finiteAcousticTangentialFlow

local instance instCompactSpaceUnitSphereOuterSlowVanish : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

local instance instIsOpenPosSphereOuterSlowVanish : sphereProb.IsOpenPosMeasure := by
  unfold sphereProb
  apply Measure.isOpenPosMeasure_smul
  exact ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)

local instance instIsOpenPosTransverseOuterSlowVanish : outerTransverseMeasure.IsOpenPosMeasure := by
  unfold outerTransverseMeasure outerTorusMeasure
  infer_instance

/-- The disk about `p` of initial radius `ρ` at the time `t`, in the chord distance
of the sphere of radius `J`. -/
@[expose] def outerSlowShrunk (J a ρ : ℝ) (p : UnitSphere) (t : ℝ) : Set UnitSphere :=
  {y | J * ‖(y : Space) - p‖ < ρ - outerSlowReach a t}

theorem outerSlowShrunk_anti {J a ρ : ℝ} {p : UnitSphere} {s t : ℝ} (h : s ≤ t) :
    outerSlowShrunk J a ρ p t ⊆ outerSlowShrunk J a ρ p s := fun _ hy =>
  lt_of_lt_of_le hy (sub_le_sub_left (outerSlowReach_mono a h) ρ)

theorem isOpen_outerSlowShrunk (J a ρ : ℝ) (p : UnitSphere) (t : ℝ) :
    IsOpen (outerSlowShrunk J a ρ p t) :=
  isOpen_lt (continuous_const.mul (continuous_subtypeVal.sub continuous_const).norm) continuous_const

/-- A smooth function whose superlevel sets for the height about `p` are the
shrinking disks. -/
private theorem exists_height_level {J a b ρ : ℝ} (ha : 0 < a) (hab : a < b)
    (hρ : outerSlowReach a b < ρ) (p : UnitSphere) :
    ∃ H : ℝ → ℝ, ContDiff ℝ 1 H ∧
      (∀ t ∈ Ioo a b, deriv H t = (ρ - outerSlowReach a t) * (1 / √t)) ∧
      ∀ t ∈ Icc a b, ∀ x : X, 0 < J →
        (H t < -outerExactHeight J p x ↔ x.2 ∈ outerSlowShrunk J a ρ p t) := by
  have hr : ContDiffOn ℝ ∞ (fun t => -(ρ - outerSlowReach a t) ^ 2 / 2) (Icc a b) := by
    have hs : ContDiffOn ℝ ∞ (fun t : ℝ => √t) (Icc a b) := fun t ht =>
      (Real.contDiffAt_sqrt (ha.trans_le ht.1).ne').contDiffWithinAt
    exact (((contDiffOn_const.sub (contDiffOn_const.mul (hs.sub contDiffOn_const))).pow 2).neg).div_const 2
  obtain ⟨H, hH, he⟩ := exists_contDiff_eqOn_roundSlow_Icc hab hr
  refine ⟨H, hH.of_le (by simp), fun t ht => ?_, fun t ht x hJ => ?_⟩
  · have hd := (((hasDerivAt_outerSlowReach a (ha.trans ht.1)).const_sub ρ).pow 2).neg.div_const 2
    have h := hd.congr_of_eventuallyEq (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) he)
    rw [h.deriv]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  · have hpos : 0 < ρ - outerSlowReach a t := by
      linarith only [hρ, outerSlowReach_mono a ht.2]
    rw [he ht, outerExactHeight_eq]
    change _ ↔ J * ‖(x.2 : Space) - p‖ < ρ - outerSlowReach a t
    rw [← sq_lt_sq₀ (mul_nonneg hJ.le (norm_nonneg _)) hpos.le]
    constructor <;> intro h <;> linarith only [h]

/-- Equal restrictions to an open part of the sphere have equal rotations. -/
theorem outerSlowRotate_eq_of_eqOn {a b J : ℝ} {F G : ℝ × Space → ℝ}
    (hF : DifferentiableOn ℝ F (outerSlowSlab a b)) (hG : DifferentiableOn ℝ G (outerSlowSlab a b))
    {t : ℝ} (ht : t ∈ Icc a b) {D : Set UnitSphere} (hD : IsOpen D)
    (h : ∀ y ∈ D, F (t, (y : Space)) = G (t, (y : Space))) (i : Fin 3) {y : UnitSphere} (hy : y ∈ D) :
    outerSlowRotate a b J i F (t, (y : Space)) = outerSlowRotate a b J i G (t, (y : Space)) := by
  let x : X := (0, y)
  have h₁ := hasDerivAt_outerSlowRotate_flow (J := J) hF ht i 0 x
  have h₂ := hasDerivAt_outerSlowRotate_flow (J := J) hG ht i 0 x
  have hx : (flow J (.inr i) 0 x).2 = y := by rw [finiteAcousticTangentialFlow_zero]; rfl
  have hc : ContinuousAt (fun r => (flow J (.inr i) r x).2) 0 :=
    (continuous_snd.comp ((continuous_finiteAcousticTangentialFlow J (.inr i)).comp
      (continuous_id.prodMk continuous_const))).continuousAt
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), F (t, ((flow J (.inr i) r x).2 : Space)) =
      G (t, ((flow J (.inr i) r x).2 : Space)) :=
    (hc.eventually (hD.mem_nhds (show (flow J (.inr i) 0 x).2 ∈ D by rw [hx]; exact hy))).mono
      fun r hr => h _ hr
  have := h₁.unique (h₂.congr_of_eventuallyEq hev)
  rwa [hx] at this

theorem outerSlowRotate_const_mul {a b J : ℝ} (hab : a < b) {F : ℝ × Space → ℝ}
    (hF : DifferentiableOn ℝ F (outerSlowSlab a b)) (c : ℝ) (i : Fin 3) {p : ℝ × Space}
    (hp : p ∈ outerSlowSlab a b) :
    outerSlowRotate a b J i (fun q => c * F q) p = c * outerSlowRotate a b J i F p := by
  have hd := ((hF p hp).hasFDerivWithinAt.const_mul c).fderivWithin
    ((uniqueDiffOn_outerSlowSlab hab) p hp)
  rw [outerSlowRotate, hd, outerSlowRotate]
  simp only [smul_apply, smul_eq_mul]
  ring

/-- The balance of the energy density at one point where the linear slow
system holds. -/
private theorem slow_density_balance {A w At wt c K : ℝ} {R Rw Rt RR : Fin 3 → ℝ} (hK : 0 ≤ K)
    (hA : At + 2 * c ≤ K * A) (hw : A * wt + (∑ i, RR i) / 2 = c * w)
    (hR : ∀ i, Rt i = -(1 / 2 : ℝ) * Rw i) :
    At * w ^ 2 + A * (2 * w * wt) + ∑ i, 2 * R i * Rt i + ∑ i, (Rw i * R i + w * RR i) ≤
      K * (A * w ^ 2 + ∑ i, R i ^ 2) := by
  have hQ : 0 ≤ ∑ i, R i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h₁ : ∑ i, 2 * R i * Rt i = -∑ i, Rw i * R i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hR i]; ring
  rw [h₁, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h₂ := mul_le_mul_of_nonneg_right hA (sq_nonneg w)
  have h₃ := mul_nonneg hK hQ
  have h₄ : A * (2 * w * wt) + w * ∑ i, RR i = 2 * c * w ^ 2 := by
    linear_combination (2 * w) * hw
  linarith only [h₂, h₃, h₄]

/-- Vanishing on the shrinking disks from zero data, for the linear slow system on
`[a, b]`, `0 < a < b`, with `A, w` of class `C¹`, `g` of class `C²`,
`A ≥ s / 2` and the one-sided bound `A_s + 2 c ≤ K A`, `K ≥ 0`. -/
theorem outerSlow_eq_zero {a b J ρ K : ℝ} (ha : 0 < a) (hab : a < b) (hJ : 0 < J) (hK : 0 ≤ K)
    (hρ : outerSlowReach a b < ρ) (p : UnitSphere) {A w g c : ℝ × Space → ℝ}
    (hA : ContDiffOn ℝ 1 A (outerSlowSlab a b)) (hw : ContDiffOn ℝ 1 w (outerSlowSlab a b))
    (hg : ContDiffOn ℝ 2 g (outerSlowSlab a b))
    (hpos : ∀ t ∈ Icc a b, ∀ y ∈ outerSlowShrunk J a ρ p t, t / 2 ≤ A (t, (y : Space)))
    (hrate : ∀ t ∈ Ioo a b, ∀ y ∈ outerSlowShrunk J a ρ p t,
      outerSlowTime a b A (t, (y : Space)) + 2 * c (t, (y : Space)) ≤ K * A (t, (y : Space)))
    (hweq : ∀ t ∈ Ioo a b, ∀ y ∈ outerSlowShrunk J a ρ p t,
      A (t, (y : Space)) * outerSlowTime a b w (t, (y : Space)) +
        (∑ i : Fin 3, outerSlowRotate a b J i (outerSlowRotate a b J i g) (t, (y : Space))) / 2 =
          c (t, (y : Space)) * w (t, (y : Space)))
    (hgeq : ∀ t ∈ Ioo a b, ∀ y ∈ outerSlowShrunk J a ρ p t,
      outerSlowTime a b g (t, (y : Space)) = -(1 / 2 : ℝ) * w (t, (y : Space)))
    (hw₀ : ∀ y ∈ outerSlowShrunk J a ρ p a, w (a, (y : Space)) = 0)
    (hg₀ : ∀ y ∈ outerSlowShrunk J a ρ p a, g (a, (y : Space)) = 0) :
    ∀ t ∈ Icc a b, ∀ y ∈ outerSlowShrunk J a ρ p t,
      w (t, (y : Space)) = 0 ∧ g (t, (y : Space)) = 0 := by
  obtain ⟨H, hH, hH', hreg⟩ := exists_height_level (J := J) ha hab hρ p
  let R (i : Fin 3) := outerSlowRotate a b J i g
  let height : X → ℝ := fun x => -outerExactHeight J p x
  let hx : L → X → ℝ := fun j x => J ^ 2 * ⟪(x.2 : Space), outerExactStep J j (p : Space)⟫_ℝ
  let at' : ℝ → X → ℝ × Space := fun t x => (t, (x.2 : Space))
  let e : ℝ → X → ℝ := fun t x => A (at' t x) * w (at' t x) ^ 2 + ∑ i, R i (at' t x) ^ 2
  let q : ℝ → X → ℝ := fun t x =>
    outerSlowTime a b A (at' t x) * w (at' t x) ^ 2 +
      A (at' t x) * (2 * w (at' t x) * outerSlowTime a b w (at' t x)) +
        ∑ i, 2 * R i (at' t x) * outerSlowTime a b (R i) (at' t x)
  let P : L → ℝ → X → ℝ := fun j t x => Sum.elim (fun _ => 0) (fun i => w (at' t x) * R i (at' t x)) j
  let d : L → ℝ → X → ℝ := fun j t x => Sum.elim (fun _ => 0) (fun i =>
    outerSlowRotate a b J i w (at' t x) * R i (at' t x) +
      w (at' t x) * outerSlowRotate a b J i (R i) (at' t x)) j
  let B : ℝ → X → ℝ := fun t x => q t x + ∑ j, d j t x - K * e t x
  have hD (t : ℝ) (x : X) : ∑ j, d j t x = ∑ i, (outerSlowRotate a b J i w (at' t x) *
      R i (at' t x) + w (at' t x) * outerSlowRotate a b J i (R i) (at' t x)) := by
    simp only [d, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, zero_add]
  have hR₁ (i : Fin 3) : ContDiffOn ℝ 1 (R i) (outerSlowSlab a b) :=
    ContDiffOn.outerSlowRotate (n := 1) hab J i (by simpa using hg)
  have hcT {F : ℝ × Space → ℝ} (hF : ContDiffOn ℝ 1 F (outerSlowSlab a b)) :
      ContinuousOn (outerSlowTime a b F) (outerSlowSlab a b) :=
    (ContDiffOn.outerSlowTime (n := 0) hab (by simpa using hF)).continuousOn
  have hcR {F : ℝ × Space → ℝ} (hF : ContDiffOn ℝ 1 F (outerSlowSlab a b)) (i : Fin 3) :
      ContinuousOn (outerSlowRotate a b J i F) (outerSlowSlab a b) :=
    (ContDiffOn.outerSlowRotate (n := 0) hab J i (by simpa using hF)).continuousOn
  have hjoint {F : ℝ × Space → ℝ} (hF : ContinuousOn F (outerSlowSlab a b)) :
      ContinuousOn (fun z : ℝ × X => F (at' z.1 z.2)) (Icc a b ×ˢ (univ : Set X)) :=
    hF.comp (continuous_fst.prodMk (continuous_subtypeVal.comp
      (continuous_snd.comp continuous_snd))).continuousOn fun z hz => ⟨hz.1, mem_univ _⟩
  have hslice {F : ℝ × Space → ℝ} (hF : ContinuousOn F (outerSlowSlab a b)) {t : ℝ}
      (ht : t ∈ Icc a b) : Continuous fun x : X => F (at' t x) :=
    hF.comp_continuous (continuous_const.prodMk (continuous_subtypeVal.comp continuous_snd))
      fun x => ⟨ht, mem_univ _⟩
  have hdA := hA.differentiableOn (by simp)
  have hdw := hw.differentiableOn (by simp)
  have hdg := hg.differentiableOn (by simp)
  have hdR (i : Fin 3) := (hR₁ i).differentiableOn (by simp)
  have hec : ContinuousOn (uncurry e) (Icc a b ×ˢ (univ : Set X)) :=
    ((hjoint hA.continuousOn).mul ((hjoint hw.continuousOn).pow 2)).add
      (continuousOn_finsetSum _ fun i _ => (hjoint (hR₁ i).continuousOn).pow 2)
  have hqc : ContinuousOn (uncurry q) (Icc a b ×ˢ (univ : Set X)) :=
    (((hjoint (hcT hA)).mul ((hjoint hw.continuousOn).pow 2)).add
      ((hjoint hA.continuousOn).mul ((continuousOn_const.mul (hjoint hw.continuousOn)).mul
        (hjoint (hcT hw))))).add (continuousOn_finsetSum _ fun i _ =>
          (continuousOn_const.mul (hjoint (hR₁ i).continuousOn)).mul (hjoint (hcT (hR₁ i))))
  have hhc : Continuous height := (continuous_outerExactHeight J p).neg
  have hBneg (t : ℝ) (ht : t ∈ Ioo a b) (x : X) (hxt : H t < height x) : B t x ≤ 0 := by
    have hy := (hreg t (Ioo_subset_Icc_self ht) x hJ).mp hxt
    have hS : at' t x ∈ outerSlowSlab a b := ⟨Ioo_subset_Icc_self ht, mem_univ _⟩
    have hcomm (i : Fin 3) : outerSlowTime a b (R i) (at' t x) =
        -(1 / 2 : ℝ) * outerSlowRotate a b J i w (at' t x) := by
      rw [outerSlowTime_rotate hg (p := at' t x) ht i,
        ← outerSlowRotate_const_mul hab hdw _ i hS]
      exact outerSlowRotate_eq_of_eqOn
        ((ContDiffOn.outerSlowTime (n := 1) hab (by simpa using hg)).differentiableOn (by simp))
        (hdw.const_mul _) (Ioo_subset_Icc_self ht) (isOpen_outerSlowShrunk J a ρ p t)
        (hgeq t ht) i hy
    have h := slow_density_balance (R := fun i => R i (at' t x)) hK (hrate t ht x.2 hy)
      (hweq t ht x.2 hy) hcomm
    change q t x + ∑ j, d j t x - K * e t x ≤ 0
    rw [hD]
    exact sub_nonpos.mpr h
  let χ := finiteAcousticDiskCutoff 1 H height
  let E (s : ℝ) := ∫ y, χ s y * e s y ∂μ
  have hχ₀ (t : ℝ) (x : X) (h : ¬ H t < height x) : χ t x = 0 :=
    Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (sub_nonpos.mpr (le_of_not_gt h)))
  have hderiv (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt E (deriv E t) t ∧
      deriv E t ≤ K * E t + 0 := by
    have ht' := Ioo_subset_Icc_self ht
    have h := finiteAcousticDisk_cutoff_energy (K := K) (J := J) hH hhc (hx := hx)
      (fun j => continuous_const.mul ((continuous_subtypeVal.comp continuous_snd).inner
        continuous_const))
      (fun j s x => (hasDerivAt_outerExactHeight J p j s x).neg.congr_deriv (neg_neg _))
      (e := e) (q := q) (B := B) (p := P) (d := d) hec hqc (fun s hs x => ?_) (fun s hs j => ?_)
      (fun s hs j => ?_) (fun s hs j r x => ?_) (fun s hs x => ?_) (fun s hs => ?_)
      (fun s hs x hxs => ?_) 1 ht
    · refine ⟨h.1, h.2.trans (add_le_add le_rfl (integral_nonpos fun x => ?_))⟩
      by_cases hxt : H t < height x
      · exact mul_nonpos_of_nonneg_of_nonpos (Real.smoothTransition.nonneg _) (hBneg t ht x hxt)
      · exact (mul_eq_zero_of_left (hχ₀ t x hxt) _).le
    · have hwt := hasDerivAt_outerSlowTime hdw hs (x.2 : Space)
      refine (((hasDerivAt_outerSlowTime hdA hs (x.2 : Space)).mul (hwt.pow 2)).add
        (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
          (hasDerivAt_outerSlowTime (hdR i) hs (x.2 : Space)).pow 2)).congr_deriv ?_
      simp only [q, at', Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]
    · rcases j with j | i
      · exact continuous_const
      · exact (hslice hw.continuousOn (Ioo_subset_Icc_self hs)).mul
          (hslice (hR₁ i).continuousOn (Ioo_subset_Icc_self hs))
    · rcases j with j | i
      · exact continuous_const
      · exact ((hslice (hcR hw i) (Ioo_subset_Icc_self hs)).mul
          (hslice (hR₁ i).continuousOn (Ioo_subset_Icc_self hs))).add
            ((hslice hw.continuousOn (Ioo_subset_Icc_self hs)).mul
              (hslice (hcR (hR₁ i) i) (Ioo_subset_Icc_self hs)))
    · rcases j with j | i
      · exact hasDerivAt_const _ _
      · exact (hasDerivAt_outerSlowRotate_flow hdw (Ioo_subset_Icc_self hs) i r x).mul
          (hasDerivAt_outerSlowRotate_flow (hdR i) (Ioo_subset_Icc_self hs) i r x)
    · exact (add_sub_cancel (K * e s x) (q s x + ∑ j, d j s x)).ge
    · refine ((continuousOn_univ.mp (hqc.uncurry_left s (Ioo_subset_Icc_self hs))).add
        (continuous_finsetSum _ fun j _ => ?_)).sub
          (continuous_const.mul (continuousOn_univ.mp (hec.uncurry_left s (Ioo_subset_Icc_self hs))))
      rcases j with j | i
      · exact continuous_const
      · exact ((hslice (hcR hw i) (Ioo_subset_Icc_self hs)).mul
          (hslice (hR₁ i).continuousOn (Ioo_subset_Icc_self hs))).add
            ((hslice hw.continuousOn (Ioo_subset_Icc_self hs)).mul
              (hslice (hcR (hR₁ i) i) (Ioo_subset_Icc_self hs)))
    · have hy := (hreg s (Ioo_subset_Icc_self hs) x hJ).mp hxs
      rw [hH' s hs]
      simp only [Fintype.sum_sum_type, P, Sum.elim_inl, Sum.elim_inr, mul_zero,
        Finset.sum_const_zero, zero_add]
      have hr₀ : 0 ≤ J * ‖(x.2 : Space) - p‖ := mul_nonneg hJ.le (norm_nonneg _)
      exact outerSlow_flux_le (ha.trans hs.1) (hpos s (Ioo_subset_Icc_self hs) x.2 hy)
        (hr₀.trans (le_of_lt hy)) ((sum_sq_outerSlow_height_le hJ p x.2).trans
          (pow_le_pow_left₀ hr₀ (le_of_lt hy) 2))
  have hχc : Continuous (uncurry χ) := Real.smoothTransition.continuous.comp
    (continuous_const.mul ((hhc.comp continuous_snd).sub (hH.continuous.comp continuous_fst)))
  have haI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hE₀ : E a = 0 := by
    refine (integral_congr_ae (g := fun _ => (0 : ℝ)) (Eventually.of_forall fun x => ?_)).trans
      (integral_zero _ _)
    by_cases hxa : H a < height x
    · have hy := (hreg a haI x hJ).mp hxa
      have hRa (i : Fin 3) : R i (at' a x) = 0 := by
        have h := outerSlowRotate_eq_of_eqOn (J := J) (G := fun q => 0 * g q) hdg (hdg.const_mul 0)
          haI (isOpen_outerSlowShrunk J a ρ p a)
          (fun y hy => by rw [hg₀ y hy, zero_mul]) i hy
        rw [outerSlowRotate_const_mul hab hdg 0 i ⟨haI, mem_univ _⟩, zero_mul] at h
        exact h
      change χ a x * (A (at' a x) * w (at' a x) ^ 2 + ∑ i, R i (at' a x) ^ 2) = 0
      rw [show w (at' a x) = 0 from hw₀ x.2 hy]
      simp only [hRa, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        Finset.sum_const_zero, add_zero]
    · exact mul_eq_zero_of_left (hχ₀ a x hxa) _
  have hepos (t : ℝ) (ht : t ∈ Icc a b) (x : X) (hxt : H t < height x) :
      0 ≤ e t x ∧ (e t x = 0 → w (at' t x) = 0) := by
    have hA₀ : 0 < A (at' t x) := (half_pos (ha.trans_le ht.1)).trans_le
      (hpos t ht x.2 ((hreg t ht x hJ).mp hxt))
    have h₁ := mul_nonneg hA₀.le (sq_nonneg (w (at' t x)))
    have h₂ : 0 ≤ ∑ i, R i (at' t x) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    refine ⟨add_nonneg h₁ h₂, fun h => ?_⟩
    have h₃ : A (at' t x) * w (at' t x) ^ 2 = 0 := by
      change A (at' t x) * w (at' t x) ^ 2 + ∑ i, R i (at' t x) ^ 2 = 0 at h
      linarith only [h, h₁, h₂]
    exact pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp h₃).resolve_left hA₀.ne')
  have hwz (t : ℝ) (ht : t ∈ Icc a b) (y : UnitSphere) (hy : y ∈ outerSlowShrunk J a ρ p t) :
      w (t, (y : Space)) = 0 := by
    let x : X := (0, y)
    have hxt : H t < height x := (hreg t ht x hJ).mpr hy
    have hEt := disk_gronwall (disk_cutoff_continuousOn hH.continuous hhc hec 1) hderiv ht
    change E t ≤ gronwallBound (E a) K 0 (t - a) at hEt
    rw [hE₀, gronwallBound_ε0_δ0] at hEt
    have hc₀ : Continuous fun x => χ t x * e t x :=
      (hχc.uncurry_left t).mul (continuousOn_univ.mp (hec.uncurry_left t ht))
    have hn₀ (x : X) : 0 ≤ χ t x * e t x := by
      by_cases h : H t < height x
      · exact mul_nonneg (Real.smoothTransition.nonneg _) (hepos t ht x h).1
      · exact (mul_eq_zero_of_left (hχ₀ t x h) _).ge
    have hz := le_antisymm hEt (integral_nonneg hn₀)
    have hae := (integral_eq_zero_iff_of_nonneg hn₀ (disk_integrable hc₀)).mp hz
    have hval : χ t x * e t x = 0 := congrFun ((hc₀.ae_eq_iff_eq μ continuous_zero).mp hae) x
    have hχpos : 0 < χ t x := Real.smoothTransition.pos_of_pos
      (mul_pos (by norm_num) (sub_pos.mpr hxt))
    exact (hepos t ht x hxt).2 ((mul_eq_zero.mp hval).resolve_left hχpos.ne')
  intro t ht y hy
  refine ⟨hwz t ht y hy, ?_⟩
  have hya := outerSlowShrunk_anti ht.1 hy
  rcases ht.1.eq_or_lt with h | hat
  · rw [← h]
    exact hg₀ y hya
  · have hgc : ContinuousOn (fun s => g (s, (y : Space))) (Icc a t) :=
      hg.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs => ⟨⟨hs.1, hs.2.trans ht.2⟩, mem_univ _⟩
    obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope (fun s => g (s, (y : Space)))
      (fun s => outerSlowTime a b g (s, (y : Space))) hat hgc
      (fun s hs => hasDerivAt_outerSlowTime hdg ⟨hs.1, hs.2.trans_le ht.2⟩ (y : Space))
    have hs' : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hys := outerSlowShrunk_anti hs.2.le hy
    rw [hgeq s hs' y hys, hwz s (Ioo_subset_Icc_self hs') y hys, mul_zero, hg₀ y hya, sub_zero] at he
    exact (div_eq_zero_iff.mp he.symm).resolve_right (sub_pos.mpr hat).ne'

end NLW
