module

public import NLW.Angular.FrameBounds
public import NLW.Angular.HeatRegularity

import NLW.Angular.HigherSourceRegularity
import NLW.Angular.PacketBump
import NLW.Angular.TaperJets
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.Ring

/-! # Projection chart jets from intrinsic rotation words

The tangent projection expresses the first derivative of a spherical pullback
as a sum of rotation derivatives. Iterated product estimates then give bounds
for every order, with constants independent of the center of the chart.
-/

public section

open Filter Set
open scoped BigOperators ContDiff Topology

namespace NLW

noncomputable section

private theorem norm_iteratedFDerivWithin_finset_sum_le
    {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (hs : UniqueDiffOn ℝ s) {x : E} (hx : x ∈ s)
    (I : Finset ι) (f : ι → E → F) (hf : ∀ i ∈ I, ContDiffOn ℝ ∞ (f i) s) (n : ℕ) :
    ‖iteratedFDerivWithin ℝ n (fun y ↦ ∑ i ∈ I, f i y) s x‖ ≤
      ∑ i ∈ I, ‖iteratedFDerivWithin ℝ n (f i) s x‖ := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, iteratedFDerivWithin_fun_zero, norm_zero, le_refl]
  | insert i I hi ih =>
    have hrest : ∀ j ∈ I, ContDiffOn ℝ ∞ (f j) s :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [fun_iteratedFDerivWithin_add_apply ((hf i (Finset.mem_insert_self _ _) x hx).of_le (by simp))
      (((ContDiffOn.sum hrest) x hx).of_le (by simp)) hs hx]
    exact (norm_add_le _ _).trans (add_le_add_right (ih hrest) _)

private theorem exists_norm_iteratedFDerivWithin_of_word_system
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] {σ : Type*}
    (D : ℕ → ℝ) (hD : ∀ n, 0 ≤ D n)
    (next : ι → σ → σ) (order : σ → ℕ) (hnext : ∀ i w, order (next i w) ≤ order w + 1) :
    ∀ n : ℕ, ∃ A ≥ (0 : ℝ),
      ∀ (c : ι → E → E →L[ℝ] ℝ) {s K : Set E}, UniqueDiffOn ℝ s → K ⊆ s →
      (∀ i, ContDiffOn ℝ ∞ (c i) s) →
      (∀ n i x, x ∈ K → ‖iteratedFDerivWithin ℝ n (c i) s x‖ ≤ D n) →
      ∀ (v : σ → E → ℝ) (scale : ℝ), 1 ≤ scale →
      (∀ w, ContDiffOn ℝ ∞ (v w) s) →
      (∀ w, EqOn (fderivWithin ℝ (v w) s)
        (fun x ↦ ∑ i, v (next i w) x • (scale • c i x)) s) →
      ∀ x ∈ K, ∀ w B, 0 ≤ B →
      (∀ z, order z ≤ order w + n → |v z x| ≤ B) →
      ‖iteratedFDerivWithin ℝ n (v w) s x‖ ≤ A * B * scale ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨1, zero_le_one, fun c s K hs hKs hc hDb v scale _ _ _ x _ w B _ hB ↦ ?_⟩
      simpa only [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs, pow_zero, mul_one,
        one_mul, Nat.add_zero] using hB w (Nat.le_add_right (order w) 0)
    | succ m =>
      have hex (j : ℕ) : ∃ A ≥ (0 : ℝ), j < m + 1 →
          ∀ (c : ι → E → E →L[ℝ] ℝ) {s K : Set E}, UniqueDiffOn ℝ s → K ⊆ s →
          (∀ i, ContDiffOn ℝ ∞ (c i) s) →
          (∀ n i x, x ∈ K → ‖iteratedFDerivWithin ℝ n (c i) s x‖ ≤ D n) →
          ∀ (v : σ → E → ℝ) (scale : ℝ), 1 ≤ scale →
          (∀ w, ContDiffOn ℝ ∞ (v w) s) →
          (∀ w, EqOn (fderivWithin ℝ (v w) s)
            (fun x ↦ ∑ i, v (next i w) x • (scale • c i x)) s) →
          ∀ x ∈ K, ∀ w B, 0 ≤ B →
          (∀ z, order z ≤ order w + j → |v z x| ≤ B) →
          ‖iteratedFDerivWithin ℝ j (v w) s x‖ ≤ A * B * scale ^ j := by
        by_cases hj : j < m + 1
        · obtain ⟨A, hA, hb⟩ := ih j hj
          exact ⟨A, hA, fun _ ↦ hb⟩
        · exact ⟨0, le_rfl, fun h ↦ (hj h).elim⟩
      choose A hA hb using hex
      let P : ℝ := ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * A j * D (m - j)
      have hP : 0 ≤ P := Finset.sum_nonneg fun j _ ↦ by positivity [hA j, hD (m - j)]
      refine ⟨(Fintype.card ι : ℝ) * P, mul_nonneg (Nat.cast_nonneg _) hP, ?_⟩
      intro c s K hs hKs hc hDb v scale hscale hv hd x hx w B hB hbound
      have hscale₀ : 0 ≤ scale := zero_le_one.trans hscale
      have hxs := hKs hx
      rw [← norm_iteratedFDerivWithin_fderivWithin hs hxs,
        iteratedFDerivWithin_congr (hd w) hxs m]
      refine (norm_iteratedFDerivWithin_finset_sum_le hs hxs Finset.univ
        (fun i y ↦ v (next i w) y • (scale • c i y))
        (fun i _ ↦ (hv (next i w)).smul ((hc i).const_smul scale)) m).trans ?_
      calc
        _ ≤ ∑ _ : ι, P * B * scale ^ (m + 1) := by
          apply Finset.sum_le_sum
          intro i _
          refine (norm_iteratedFDerivWithin_smul_le (hv (next i w)) ((hc i).const_smul scale)
            hs hxs (by simp)).trans ?_
          rw [show P * B * scale ^ (m + 1) =
              ∑ j ∈ Finset.range (m + 1),
                ((m.choose j : ℝ) * A j * D (m - j)) * B * scale ^ (m + 1) by
            simp only [P, Finset.sum_mul]]
          apply Finset.sum_le_sum
          intro j hj
          have hjm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hvb := hb j (Nat.lt_succ_of_le hjm) c hs hKs hc hDb v scale hscale hv hd x hx (next i w) B hB
            (fun z hz ↦ hbound z (by have := hnext i w; omega))
          have hcb :
              ‖iteratedFDerivWithin ℝ (m - j) (fun y ↦ scale • c i y) s x‖ ≤ scale * D (m - j) := by
            rw [show (fun y ↦ scale • c i y) = scale • c i from rfl,
              iteratedFDerivWithin_const_smul_apply ((hc i x hxs).of_le (by simp)) hs hxs,
              norm_smul, Real.norm_of_nonneg hscale₀]
            exact mul_le_mul_of_nonneg_left (hDb _ _ _ hx) hscale₀
          calc
            _ ≤ (m.choose j : ℝ) * (A j * B * scale ^ j) * (scale * D (m - j)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hvb (Nat.cast_nonneg _)) hcb (norm_nonneg _)
                (by positivity [hA j])
            _ = ((m.choose j : ℝ) * A j * D (m - j)) * B * (scale ^ j * scale) := by ring
            _ ≤ _ := by
              rw [pow_succ]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hscale hjm) hscale₀)
                (by positivity [hA j, hD (m - j)])
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private abbrev rotationPunctured : Set Space := {0}ᶜ

private theorem unitSphere_subset_rotationPunctured :
    Metric.sphere (0 : Space) 1 ⊆ rotationPunctured := by
  intro x hx
  have hn := mem_sphere_zero_iff_norm.mp hx
  exact norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)

private theorem contDiffAt_unit_rotation_coefficient (ij : Fin 3 × Fin 3)
    {x : Space} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (normalizedHeatSpaceCoefficient 1 ij) x := by
  have hn := (contDiffAt_norm ℝ hx (n := ∞)).inv (norm_ne_zero_iff.mpr hx)
  have hcoord := ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) ij.1) : Space →L[ℝ] ℝ).contDiff.contDiffAt.comp x
    (contDiffAt_sphereNormalize hx)
  have hproj : ContDiffAt ℝ ∞
      (fun _ : Space ↦ (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) ij.2 : Space →L[ℝ] ℝ)) x :=
    contDiffAt_const
  have heq : normalizedHeatSpaceCoefficient 1 ij =
      fun z ↦ (‖z‖⁻¹ * (sphereNormalize z : Space) ij.1) •
        (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) ij.2 : Space →L[ℝ] ℝ) := by
    funext z
    simp only [normalizedHeatSpaceCoefficient, one_mul]
  rw [heq]
  exact (hn.mul hcoord).smul hproj

private theorem exists_unit_rotation_coefficient_jet_bound (n : ℕ) :
    ∃ D ≥ (0 : ℝ), ∀ (ij : Fin 3 × Fin 3) (x : Space), x ∈ Metric.sphere (0 : Space) 1 →
      ‖iteratedFDerivWithin ℝ n (normalizedHeatSpaceCoefficient 1 ij) rotationPunctured x‖ ≤ D := by
  have hopen : IsOpen rotationPunctured := isOpen_compl_singleton
  have hcompact : IsCompact (Metric.sphere (0 : Space) 1) := isCompact_sphere _ _
  have hex (ij : Fin 3 × Fin 3) : ∃ D ≥ (0 : ℝ), ∀ x : Space,
      x ∈ Metric.sphere (0 : Space) 1 →
      ‖iteratedFDerivWithin ℝ n (normalizedHeatSpaceCoefficient 1 ij) rotationPunctured x‖ ≤ D := by
    have hcd : ContDiffOn ℝ ∞ (normalizedHeatSpaceCoefficient 1 ij) rotationPunctured :=
      fun _ hx ↦ (contDiffAt_unit_rotation_coefficient ij hx).contDiffWithinAt
    obtain ⟨D, hD⟩ := hcompact.bddAbove_image
      ((hcd.continuousOn_iteratedFDerivWithin (by simp) hopen.uniqueDiffOn).norm.mono
        unitSphere_subset_rotationPunctured)
    exact ⟨max 0 D, le_max_left _ _, fun x hx ↦
      (hD (mem_image_of_mem _ hx)).trans (le_max_right _ _)⟩
  choose D hD hb using hex
  refine ⟨∑ ij, D ij, Finset.sum_nonneg fun ij _ ↦ hD ij, fun ij x hx ↦ (hb ij x hx).trans ?_⟩
  exact Finset.single_le_sum (fun j _ ↦ hD j) (Finset.mem_univ ij)

/-- At a unit vector the normalized extension has jets bounded by its
intrinsic rotation words at that same point. The smooth extension in the
hypothesis establishes smoothness of the spherical datum. The estimates
use only values of the rotation words. -/
theorem exists_norm_iteratedFDeriv_normalizedSphereWord_le (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {R : ℝ}, 1 ≤ R → ∀ {u : UnitSphere → ℝ} {G : Space → ℝ},
      ContDiff ℝ ∞ G → (∀ z : UnitSphere, G z = u z) →
      ∀ (x : UnitSphere) (w : List (Fin 3 × Fin 3)) {B : ℝ}, 0 ≤ B →
      (∀ v, v.length ≤ w.length + n → |scaledSphereWord R v u x| ≤ B) →
      ‖iteratedFDeriv ℝ n (normalizedSphereWord R (fun _ ↦ u) w 0) (x : Space)‖ ≤
        C * B * R ^ n := by
  choose D hD hb using exists_unit_rotation_coefficient_jet_bound
  have hopen : IsOpen rotationPunctured := isOpen_compl_singleton
  obtain ⟨C, hC, hc⟩ := exists_norm_iteratedFDerivWithin_of_word_system Space
    D hD (ι := Fin 3 × Fin 3) List.cons List.length (fun _ _ ↦ le_rfl) n
  refine ⟨C, hC, ?_⟩
  intro R hR u G hG he x w B hB hrot
  let v := fun w ↦ normalizedSphereWord R (fun _ ↦ u) w 0
  have hv (w : List (Fin 3 × Fin 3)) : ContDiffOn ℝ ∞ (v w) rotationPunctured := by
    have heu : u = fun y : UnitSphere ↦ G y := funext fun y ↦ (he y).symm
    intro z hz
    have hvw : v w = fun y ↦ scaledAngularWord R w G (sphereNormalize y : Space) := by
      funext y
      change scaledSphereWord R w u (sphereNormalize y) = _
      rw [heu, scaledSphereWord_restrict R w hG]
    rw [hvw]
    exact (contDiffAt_comp_sphereNormalize (contDiff_scaledAngularWord R w hG) hz).contDiffWithinAt
  have hd (w : List (Fin 3 × Fin 3)) :
      EqOn (fderivWithin ℝ (v w) rotationPunctured)
        (fun x ↦ ∑ ij, v (ij :: w) x • (R • normalizedHeatSpaceCoefficient 1 ij x))
        rotationPunctured := by
    intro z hz
    have hderiv := hasFDerivAt_normalizedSphereWord_space (u := fun _ ↦ u) (t := 0)
      (zero_lt_one.trans_le hR) hG he w hz
    change fderivWithin ℝ (normalizedSphereWord R (fun _ ↦ u) w 0) rotationPunctured z = _
    rw [hderiv.hasFDerivWithinAt.fderivWithin (hopen.uniqueDiffOn z hz)]
    change (∑ ij, _ • normalizedHeatSpaceCoefficient R ij z) =
      ∑ ij, v (ij :: w) z • (R • normalizedHeatSpaceCoefficient 1 ij z)
    exact Finset.sum_congr rfl fun ij _ ↦ by
      simp only [v, normalizedHeatSpaceCoefficient, one_mul, smul_smul, mul_assoc]
  have hres := hc (normalizedHeatSpaceCoefficient 1) hopen.uniqueDiffOn
    unitSphere_subset_rotationPunctured
    (fun ij _ hx ↦ (contDiffAt_unit_rotation_coefficient ij hx).contDiffWithinAt)
    hb v R hR hv hd x x.property w B hB
    (fun z hz ↦ by simpa only [v, normalizedSphereWord, sphereNormalize_coe] using hrot z hz)
  rwa [iteratedFDerivWithin_of_isOpen n hopen (unitSphere_subset_rotationPunctured x.property)] at hres

private theorem isOpen_rotation_frame_disk (J : ℝ) (hJ : 0 < J) :
    IsOpen (frameChartDisk J) := by
  have heq : frameChartDisk J = {y : ℝ × ℝ | y.1 ^ 2 + y.2 ^ 2 < J ^ 2} := by
    ext y
    change ‖(!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2))‖ < J ↔ y.1 ^ 2 + y.2 ^ 2 < J ^ 2
    rw [← sq_lt_sq₀ (norm_nonneg _) hJ.le, frameChart_pair_norm_sq]
  rw [heq]
  exact isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const

/-- Normalizing the frame lift recovers the unit-vector argument used in the
background profile on the closed chart disk. -/
theorem coe_sphereNormalize_frameChart (p : UnitSphere) {J : ℝ} (hJ : 0 < J)
    {y : ℝ × ℝ} (hy : ‖(!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2))‖ ≤ J) :
    (sphereNormalize (frameChart p J y) : Space) = J⁻¹ • frameChart p J y := by
  have hn := norm_frameChart p hy
  rw [coe_sphereNormalize_of_ne_zero (norm_ne_zero_iff.mp (hn.trans_ne hJ.ne')), hn]

/-- On the closed half-disk the order-`n` jet of the spherical pullback is
controlled by the intrinsic words through length `n` at the lifted point.
The factor `(R / J)^n` converts rotation words scaled by `R⁻¹` to planar
coordinates on the radius-`J` sphere. -/
theorem exists_norm_iteratedFDeriv_sphere_frameChart_le (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (p : UnitSphere) {J R : ℝ}, 0 < J → 1 ≤ R →
      ∀ {u : UnitSphere → ℝ} {G : Space → ℝ},
        ContDiff ℝ ∞ G → (∀ z : UnitSphere, G z = u z) →
      ∀ (y : ℝ × ℝ), ‖(!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2))‖ ≤ J / 2 → ∀ {B : ℝ}, 0 ≤ B →
      (∀ w : List (Fin 3 × Fin 3), w.length ≤ n →
        |scaledSphereWord R w u (sphereNormalize (frameChart p J y))| ≤ B) →
      ‖iteratedFDeriv ℝ n (fun z ↦ u (sphereNormalize (frameChart p J z))) y‖ ≤
        C * B * (R / J) ^ n := by
  choose A hA hAb using exists_norm_iteratedFDeriv_normalizedSphereWord_le
  choose D hD hDb using exists_norm_iteratedFDeriv_frameChart_le
  let A₀ : ℝ := ∑ i ∈ Finset.range (n + 1), A i
  let D₀ : ℝ := 1 + ∑ i ∈ Finset.range (n + 1), D i
  have hA₀ : 0 ≤ A₀ := Finset.sum_nonneg fun i _ ↦ hA i
  have hD₀ : 1 ≤ D₀ := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hD i)
  refine ⟨(n.factorial : ℝ) * A₀ * D₀ ^ n, by positivity [zero_le_one.trans hD₀], ?_⟩
  intro p J R hJ hR u G hG he y hy B hB hwords
  let F : ℝ × ℝ → Space := fun z ↦ J⁻¹ • frameChart p J z
  let g : Space → ℝ := fun x ↦ u (sphereNormalize x)
  have hy' : y ∈ frameChartDisk J := hy.trans_lt (half_lt_self hJ)
  have hopen := isOpen_rotation_frame_disk J hJ
  have hpunct : IsOpen rotationPunctured := isOpen_compl_singleton
  have hFn (z : ℝ × ℝ) (hz : z ∈ frameChartDisk J) : ‖F z‖ = 1 := by
    dsimp only [F]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hJ.le), norm_frameChart p hz.le,
      inv_mul_cancel₀ hJ.ne']
  have hF : ContDiffOn ℝ ∞ F (frameChartDisk J) :=
    (contDiffOn_frameChart p J).const_smul J⁻¹
  have hg : ContDiffOn ℝ ∞ g rotationPunctured := by
    intro x hx
    change ContDiffWithinAt ℝ ∞ (fun x ↦ u (sphereNormalize x)) _ _
    simp_rw [← he]
    exact (contDiffAt_comp_sphereNormalize hG hx).contDiffWithinAt
  have hmap : MapsTo F (frameChartDisk J) rotationPunctured := fun z hz ↦
    unitSphere_subset_rotationPunctured (mem_sphere_zero_iff_norm.mpr (hFn z hz))
  have hnormalize (z : ℝ × ℝ) (hz : z ∈ frameChartDisk J) :
      (sphereNormalize (frameChart p J z) : Space) = F z :=
    coe_sphereNormalize_frameChart p hJ hz.le
  have houter (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i g rotationPunctured (F y)‖ ≤ A₀ * B * R ^ n := by
    have hword (v : List (Fin 3 × Fin 3)) (hv : v.length ≤ ([] : List (Fin 3 × Fin 3)).length + i) :=
      hwords v ((Nat.zero_add i ▸ hv).trans hi)
    have h := hAb i hR hG he (sphereNormalize (frameChart p J y)) [] hB hword
    change ‖iteratedFDeriv ℝ i g (sphereNormalize (frameChart p J y) : Space)‖ ≤ _ at h
    rw [hnormalize y hy'] at h
    rw [iteratedFDerivWithin_of_isOpen i hpunct (hmap hy')]
    exact h.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ ↦ hA j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))) hB)
      (pow_le_pow_right₀ hR hi) (pow_nonneg (zero_le_one.trans hR) _) (mul_nonneg hA₀ hB))
  have hinner (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i F (frameChartDisk J) y‖ ≤ (D₀ * J⁻¹) ^ i := by
    rw [iteratedFDerivWithin_of_isOpen i hopen hy',
      show F = J⁻¹ • frameChart p J from rfl,
      iteratedFDeriv_const_smul_apply (contDiffAt_frameChart (n := (i : ℕ∞ω)) p hy'),
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hJ.le), mul_pow]
    calc
      _ ≤ J⁻¹ * (D i * (J * (J⁻¹) ^ i)) :=
        mul_le_mul_of_nonneg_left (hDb i p hJ y hy) (inv_nonneg.mpr hJ.le)
      _ = D i * (J⁻¹) ^ i := by
        calc
          _ = (J⁻¹ * J) * (D i * (J⁻¹) ^ i) := by ring
          _ = _ := by rw [inv_mul_cancel₀ hJ.ne', one_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg (inv_nonneg.mpr hJ.le) _)
        exact (Finset.single_le_sum (fun j _ ↦ hD j)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hin))).trans
          ((le_add_of_nonneg_left zero_le_one).trans (by
            simpa only [pow_one] using pow_le_pow_right₀ hD₀ hi))
  have heq : EqOn (fun z ↦ u (sphereNormalize (frameChart p J z))) (g ∘ F)
      (frameChartDisk J) := by
    intro z hz
    change u (sphereNormalize (frameChart p J z)) = u (sphereNormalize (F z))
    have hs : sphereNormalize (frameChart p J z) = sphereNormalize (F z) := by
      apply Subtype.ext
      rw [hnormalize z hz, coe_sphereNormalize_of_ne_zero (norm_ne_zero_iff.mp
        ((hFn z hz).trans_ne one_ne_zero)), hFn z hz, inv_one, one_smul]
    rw [hs]
  rw [← iteratedFDerivWithin_of_isOpen n hopen hy', iteratedFDerivWithin_congr heq hy' n]
  refine (norm_iteratedFDerivWithin_comp_le hg hF (by simp) hpunct.uniqueDiffOn
    hopen.uniqueDiffOn hmap hy' houter hinner).trans_eq ?_
  rw [div_eq_mul_inv, mul_pow, mul_pow]
  ring

private theorem contDiffOn_iteratedDerivWithin_time_slice
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × E → ℝ} {a : ℝ} (hf : ContDiffOn ℝ ∞ f (Ici a ×ˢ (univ : Set E))) (m : ℕ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E ↦ iteratedDerivWithin m (fun r ↦ f (r, q.2)) (Ici a) q.1)
      (Ici a ×ˢ (univ : Set E)) := by
  let s := Ici a ×ˢ (univ : Set E)
  have hs : UniqueDiffOn ℝ s := (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ
  induction m with
  | zero => simpa only [iteratedDerivWithin_zero, Prod.eta] using hf
  | succ m ih =>
    let F := fun q : ℝ × E ↦ iteratedDerivWithin m (fun r ↦ f (r, q.2)) (Ici a) q.1
    let v : ℝ × E := (1, 0)
    have hF : ContDiffOn ℝ ∞ F s := ih
    have hderiv := (contDiffOn_infty_iff_fderivWithin hs).mp hF
    refine (hderiv.2.clm_apply contDiffOn_const (g := fun _ ↦ v)).congr ?_
    intro q hq
    have hline : HasDerivWithinAt (fun r : ℝ ↦ (r, q.2)) v (Ici a) q.1 :=
      ((hasDerivAt_id' q.1).hasDerivWithinAt).prodMk
        (hasDerivWithinAt_const q.1 (Ici a) q.2)
    have hmap : MapsTo (fun r : ℝ ↦ (r, q.2)) (Ici a) s := fun _ hr ↦ ⟨hr, mem_univ _⟩
    have hc := (hderiv.1 q hq).hasFDerivWithinAt.comp_hasDerivWithinAt_of_eq q.1 hline hmap
      (Prod.eta q)
    simpa only [F, Function.comp_def, Prod.fst, Prod.snd, iteratedDerivWithin_succ] using
      (hc.derivWithin (uniqueDiffOn_Ici a q.1 hq.1))

/-- Mixed jets on the closed time half-line obey the spatial scale law at
every time order. The inputs are rotation values of the intrinsic time
derivative of the spherical datum, evaluated at the lifted point. -/
theorem exists_norm_iteratedFDeriv_iteratedDerivWithin_sphere_frameChart_le (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (p : UnitSphere) {J R a : ℝ}, 0 < J → 1 ≤ R →
      ∀ {u : ℝ → UnitSphere → ℝ} {G : ℝ × Space → ℝ},
        ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)) →
        (∀ t ≥ a, ∀ z : UnitSphere, G (t, z) = u t z) →
      ∀ (m : ℕ) (t : ℝ), a ≤ t → ∀ (y : ℝ × ℝ),
        ‖(!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2))‖ ≤ J / 2 →
      ∀ {B : ℝ}, 0 ≤ B →
      (∀ w : List (Fin 3 × Fin 3), w.length ≤ n →
        |scaledSphereWord R w (fun z ↦ iteratedDerivWithin m (fun s ↦ u s z) (Ici a) t)
          (sphereNormalize (frameChart p J y))| ≤ B) →
      ‖iteratedFDeriv ℝ n (fun z ↦ iteratedDerivWithin m
        (fun s ↦ u s (sphereNormalize (frameChart p J z))) (Ici a) t) y‖ ≤ C * B * (R / J) ^ n := by
  obtain ⟨C, hC, hc⟩ := exists_norm_iteratedFDeriv_sphere_frameChart_le n
  refine ⟨C, hC, ?_⟩
  intro p J R a hJ hR u G hG he m t ht y hy B hB hwords
  let Gm : Space → ℝ := fun x ↦ iteratedDerivWithin m (fun s ↦ G (s, x)) (Ici a) t
  let um : UnitSphere → ℝ := fun z ↦ iteratedDerivWithin m (fun s ↦ u s z) (Ici a) t
  have hGm : ContDiff ℝ ∞ Gm := (contDiffOn_iteratedDerivWithin_time_slice hG m).comp_contDiff
    (contDiff_const.prodMk contDiff_id) (fun x ↦ ⟨ht, mem_univ x⟩)
  have hem (z : UnitSphere) : Gm z = um z := by
    have heq : EqOn (fun s ↦ G (s, (z : Space))) (fun s ↦ u s z) (Ici a) :=
      fun s hs ↦ he s hs z
    exact congrArg (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ ℝ) ℝ ↦ L (fun _ ↦ 1))
      (iteratedFDerivWithin_congr heq ht m)
  exact hc p hJ hR hGm hem y hy hB hwords


/-- A word of intrinsic spacetime derivatives, with each letter divided by
`R`. The time letter uses the within derivative on `Ici a`. An angular
letter uses the corresponding infinitesimal rotation on the sphere. -/
@[expose] def sphereTimeRotationWord (R a : ℝ) :
    List (Option (Fin 3 × Fin 3)) → (ℝ → UnitSphere → ℝ) → ℝ → UnitSphere → ℝ
  | [], u => u
  | none :: w, u => fun t x ↦
      R⁻¹ * derivWithin (fun s ↦ sphereTimeRotationWord R a w u s x) (Ici a) t
  | some ij :: w, u => fun t x ↦
      scaledSphereWord R [ij] (sphereTimeRotationWord R a w u t) x

private theorem exists_extension_sphereTimeRotationWord {a R : ℝ} {u : ℝ → UnitSphere → ℝ}
    {G : ℝ × Space → ℝ} (hG : ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)))
    (he : ∀ t ≥ a, ∀ x : UnitSphere, G (t, x) = u t x) (w : List (Option (Fin 3 × Fin 3))) :
    ∃ F : ℝ × Space → ℝ, ContDiffOn ℝ ∞ F (Ici a ×ˢ (univ : Set Space)) ∧
      ∀ t ≥ a, ∀ x : UnitSphere, F (t, x) = sphereTimeRotationWord R a w u t x := by
  let s : Set (ℝ × Space) := Ici a ×ˢ univ
  have hs : UniqueDiffOn ℝ s := (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ
  induction w with
  | nil => exact ⟨G, hG, he⟩
  | cons letter w ih =>
    obtain ⟨F, hF, hFe⟩ := ih
    cases letter with
    | none =>
      refine ⟨fun q ↦ R⁻¹ * derivWithin (fun r ↦ F (r, q.2)) (Ici a) q.1, ?_, ?_⟩
      · simpa only [iteratedDerivWithin_one] using
          (contDiffOn_const (c := R⁻¹)).mul (contDiffOn_iteratedDerivWithin_time_slice hF 1)
      · intro t ht x
        have hEq : EqOn (fun r ↦ F (r, (x : Space)))
            (fun r ↦ sphereTimeRotationWord R a w u r x) (Ici a) := fun r hr ↦ hFe r hr x
        change R⁻¹ * derivWithin (fun r ↦ F (r, (x : Space))) (Ici a) t = _
        rw [sphereTimeRotationWord, derivWithin_congr hEq (hEq ht)]
    | some ij =>
      let e := EuclideanSpace.basisFun (Fin 3) ℝ
      let v : Space → Space := fun x ↦ x ij.1 • e ij.2 - x ij.2 • e ij.1
      have hv : ContDiff ℝ ∞ v := by
        exact (((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) ij.1 : Space →L[ℝ] ℝ).contDiff.smul
          contDiff_const).sub ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) ij.2 : Space →L[ℝ] ℝ).contDiff.smul
          contDiff_const))
      refine ⟨fun q ↦ R⁻¹ * fderivWithin ℝ F s q (0, v q.2), ?_, ?_⟩
      · exact (contDiffOn_const (c := R⁻¹)).mul
          (((contDiffOn_infty_iff_fderivWithin hs).mp hF).2.clm_apply
            (contDiff_const.prodMk (hv.comp contDiff_snd)).contDiffOn)
      · intro t ht x
        have hslice : ContDiff ℝ ∞ (fun y : Space ↦ F (t, y)) :=
          hF.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ ↦ ⟨ht, mem_univ _⟩)
        have hEq : sphereTimeRotationWord R a w u t = fun x : UnitSphere ↦ F (t, x) :=
          funext fun x ↦ (hFe t ht x).symm
        have hp : (t, (x : Space)) ∈ s := ⟨ht, mem_univ _⟩
        have hline := (hasFDerivAt_const (𝕜 := ℝ) t (x : Space)).prodMk (hasFDerivAt_id (x : Space))
        have hcomp := (((hF.differentiableOn (by simp) _ hp).hasFDerivWithinAt).comp
          (x : Space) hline.hasFDerivWithinAt
          (fun y _ ↦ show (t, y) ∈ s from ⟨ht, mem_univ _⟩)).fderivWithin
          uniqueDiffWithinAt_univ
        have heval := congrArg (fun L : Space →L[ℝ] ℝ ↦ L (v x)) hcomp
        simp only [fderivWithin_univ, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.prod_apply, zero_apply,
          ContinuousLinearMap.id_apply] at heval
        change R⁻¹ * fderivWithin ℝ F s (t, (x : Space)) (0, v x) =
          scaledSphereWord R [ij] (sphereTimeRotationWord R a w u t) x
        rw [hEq, scaledSphereWord_restrict R [ij] hslice]
        change _ = R⁻¹ * fderiv ℝ (fun y : Space ↦ F (t, y)) (x : Space) (v x)
        exact congrArg (R⁻¹ * ·) heval.symm

private def jointRotationCoefficient (i : Option (Fin 3 × Fin 3)) (q : ℝ × Space) :
    (ℝ × Space) →L[ℝ] ℝ :=
  match i with
  | none => ContinuousLinearMap.fst ℝ ℝ Space
  | some ij => (normalizedHeatSpaceCoefficient 1 ij q.2).comp (ContinuousLinearMap.snd ℝ ℝ Space)

private theorem contDiffOn_jointRotationCoefficient (a : ℝ) (i : Option (Fin 3 × Fin 3)) :
    ContDiffOn ℝ ∞ (jointRotationCoefficient i) (normalizedHeatDomain a) := by
  cases i with
  | none => exact contDiffOn_const
  | some ij =>
    let S := ContinuousLinearMap.snd ℝ ℝ Space
    let L := ContinuousLinearMap.compL ℝ (ℝ × Space) Space ℝ
    have hc : ContDiffOn ℝ ∞ (fun q : ℝ × Space ↦ normalizedHeatSpaceCoefficient 1 ij q.2)
        (normalizedHeatDomain a) :=
      fun q hq ↦ ((contDiffAt_unit_rotation_coefficient ij hq.2).comp q
        contDiff_snd.contDiffAt).contDiffWithinAt
    exact (L.flip S).contDiff.comp_contDiffOn hc

private theorem exists_jointRotationCoefficient_jet_bounds (n : ℕ) :
    ∃ D ≥ (0 : ℝ), ∀ (a : ℝ) (i : Option (Fin 3 × Fin 3)) (q : ℝ × Space),
      a ≤ q.1 → q.2 ∈ Metric.sphere 0 1 →
      ‖iteratedFDerivWithin ℝ n (jointRotationCoefficient i) (normalizedHeatDomain a) q‖ ≤ D := by
  obtain ⟨D, hD, hb⟩ := exists_unit_rotation_coefficient_jet_bound n
  refine ⟨1 + D, add_nonneg zero_le_one hD, ?_⟩
  intro a i q hq₁ hq₂
  have hq : q ∈ normalizedHeatDomain a := ⟨hq₁, unitSphere_subset_rotationPunctured hq₂⟩
  have hs : UniqueDiffOn ℝ (normalizedHeatDomain a) :=
    (uniqueDiffOn_Ici a).prod isOpen_compl_singleton.uniqueDiffOn
  cases i with
  | none =>
    change ‖iteratedFDerivWithin ℝ n (fun _ : ℝ × Space ↦ ContinuousLinearMap.fst ℝ ℝ Space)
      (normalizedHeatDomain a) q‖ ≤ _
    cases n with
    | zero =>
      rw [norm_iteratedFDerivWithin_zero]
      exact (ContinuousLinearMap.norm_fst_le ℝ ℝ Space).trans (le_add_of_nonneg_right hD)
    | succ n =>
      rw [iteratedFDerivWithin_succ_const, Pi.zero_apply, norm_zero]
      exact add_nonneg zero_le_one hD
  | some ij =>
    let S := ContinuousLinearMap.snd ℝ ℝ Space
    let L := (ContinuousLinearMap.compL ℝ (ℝ × Space) Space ℝ).flip S
    let f := normalizedHeatSpaceCoefficient 1 ij
    have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦
      (ContinuousLinearMap.opNorm_comp_le g S).trans
        (by simpa only [S, mul_one, one_mul] using
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ℝ ℝ Space) (norm_nonneg g))
    have hf : ContDiffOn ℝ ∞ f rotationPunctured :=
      fun _ hx ↦ (contDiffAt_unit_rotation_coefficient ij hx).contDiffWithinAt
    have hfS : ContDiffOn ℝ ∞ (f ∘ S) (normalizedHeatDomain a) :=
      hf.comp S.contDiff.contDiffOn (fun _ h ↦ h.2)
    change ‖iteratedFDerivWithin ℝ n (L ∘ (f ∘ S)) (normalizedHeatDomain a) q‖ ≤ _
    rw [L.iteratedFDerivWithin_comp_left (hfS q hq) hs hq (by simp)]
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    have hsmall : ‖iteratedFDerivWithin ℝ n (f ∘ S) (normalizedHeatDomain a) q‖ ≤ D := by
      have hfAt : ContDiffAt ℝ ∞ (f ∘ S) q :=
        (contDiffAt_unit_rotation_coefficient ij hq.2).comp q S.contDiff.contDiffAt
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hs (hfAt.of_le (by simp)) hq,
        ← iteratedFDerivWithin_of_isOpen n (isOpen_compl_singleton.preimage S.continuous)
          (show q ∈ S ⁻¹' rotationPunctured from hq.2),
        S.iteratedFDerivWithin_comp_right hf isOpen_compl_singleton.uniqueDiffOn
          (isOpen_compl_singleton.preimage S.continuous).uniqueDiffOn hq.2 (by simp)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ ℝ Space))
        |>.trans (hb ij q.2 hq₂)
    exact ((mul_le_of_le_one_left (norm_nonneg _) hL).trans hsmall).trans
      (le_add_of_nonneg_left zero_le_one)

private theorem jointRotationDerivative
    {a R : ℝ} (hR : 0 < R) {u : ℝ → UnitSphere → ℝ}
    {G : ℝ × Space → ℝ} (hG : ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)))
    (he : ∀ t ≥ a, ∀ x : UnitSphere, G (t, x) = u t x)
    (w : List (Option (Fin 3 × Fin 3))) :
    let s := normalizedHeatDomain a
    let v := fun w (q : ℝ × Space) ↦ sphereTimeRotationWord R a w u q.1 (sphereNormalize q.2)
    EqOn (fderivWithin ℝ (v w) s)
      (fun q ↦ ∑ i, v (i :: w) q • (R • jointRotationCoefficient i q)) s := by
  dsimp only
  let s := normalizedHeatDomain a
  let v := fun w (q : ℝ × Space) ↦ sphereTimeRotationWord R a w u q.1 (sphereNormalize q.2)
  let U := sphereTimeRotationWord R a w u
  obtain ⟨F, hF, hFe⟩ := exists_extension_sphereTimeRotationWord (R := R) hG he w
  have hs : UniqueDiffOn ℝ s := (uniqueDiffOn_Ici a).prod isOpen_compl_singleton.uniqueDiffOn
  have hv : ContDiffOn ℝ ∞ (v w) s := by
    let N : ℝ × Space → ℝ × Space := fun q ↦ (q.1, (sphereNormalize q.2 : Space))
    have hN : ContDiffOn ℝ ∞ N s := fun q hq ↦
      (contDiff_fst.contDiffAt.prodMk ((contDiffAt_sphereNormalize hq.2).comp q
        contDiff_snd.contDiffAt)).contDiffWithinAt
    exact (hF.comp hN (fun q hq ↦ ⟨hq.1, mem_univ _⟩)).congr
      (fun q hq ↦ (hFe q.1 hq.1 (sphereNormalize q.2)).symm)
  intro q hq
  change fderivWithin ℝ (v w) s q = ∑ i, v (i :: w) q • (R • jointRotationCoefficient i q)
  let L := fderivWithin ℝ (v w) s q
  have hL := (hv.differentiableOn (by simp) q hq).hasFDerivWithinAt
  have ht (r : ℝ) : L (r, 0) = r * (R * v (none :: w) q) := by
    have hline : HasDerivWithinAt (fun t : ℝ ↦ (t, q.2)) (1, 0) (Ici a) q.1 :=
      ((hasDerivAt_id' q.1).hasDerivWithinAt).prodMk (hasDerivWithinAt_const q.1 (Ici a) q.2)
    have hmap : MapsTo (fun t : ℝ ↦ (t, q.2)) (Ici a) s := fun _ ht ↦ ⟨ht, hq.2⟩
    have h := (hL.comp_hasDerivWithinAt_of_eq q.1 hline hmap (Prod.eta q)).derivWithin
      (uniqueDiffOn_Ici a q.1 hq.1)
    change derivWithin (fun t ↦ U t (sphereNormalize q.2)) (Ici a) q.1 = L (1, 0) at h
    have heq : R * v (none :: w) q = L (1, 0) := by
      change R * (R⁻¹ * derivWithin _ (Ici a) q.1) = _
      rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul, h]
    rw [heq, ← smul_eq_mul, ← map_smul]
    congr 1
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero]
  have hx (z : Space) :
      L (0, z) = ∑ ij : Fin 3 × Fin 3,
        v (some ij :: w) q * (R * normalizedHeatSpaceCoefficient 1 ij q.2 z) := by
    have hline := (hasFDerivAt_const (𝕜 := ℝ) q.1 q.2).prodMk (hasFDerivAt_id q.2)
    have hmap : MapsTo (fun x : Space ↦ (q.1, x)) rotationPunctured s := fun _ hx ↦ ⟨hq.1, hx⟩
    have hL' : HasFDerivWithinAt (v w) L s (q.1, q.2) := by
      simpa only [Prod.eta] using hL
    have h := (hL'.comp q.2 hline.hasFDerivWithinAt hmap).fderivWithin
      (isOpen_compl_singleton.uniqueDiffOn q.2 hq.2)
    have hslice : ContDiff ℝ ∞ (fun x : Space ↦ F (q.1, x)) :=
      hF.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ ↦ ⟨hq.1, mem_univ _⟩)
    have hsp := hasFDerivAt_normalizedSphereWord_space (u := U) (t := q.1) hR hslice
      (hFe q.1 hq.1) [] hq.2
    have hsp' := hsp.hasFDerivWithinAt (s := rotationPunctured) |>.fderivWithin
      (isOpen_compl_singleton.uniqueDiffOn q.2 hq.2)
    change fderivWithin ℝ (fun x : Space ↦ U q.1 (sphereNormalize x)) rotationPunctured q.2 = _ at h
    change fderivWithin ℝ (fun x : Space ↦ U q.1 (sphereNormalize x)) rotationPunctured q.2 = _ at hsp'
    rw [hsp'] at h
    have hval := congrArg (fun M : Space →L[ℝ] ℝ ↦ M z) h
    simp only [sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      zero_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at hval
    rw [← hval]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    simp only [normalizedSphereWord, v, U, sphereTimeRotationWord, normalizedHeatSpaceCoefficient,
      smul_apply, scaledSphereWord, one_mul, smul_eq_mul]
    ring
  apply ContinuousLinearMap.ext
  intro z
  have hz : (0, z.2) + (z.1, 0) = z := by simp only [Prod.mk_add_mk, zero_add, add_zero, Prod.eta]
  change L z = _
  conv_lhs => rw [← hz, map_add, hx, ht]
  simp only [Fintype.sum_option, add_apply, sum_apply, smul_apply, smul_eq_mul,
    jointRotationCoefficient, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd']
  ring

/-- All joint jets of the normalized spherical datum at a unit vector are
controlled by intrinsic spacetime words through the same total order.
The bound is uniform up to the initial time. The input contains only word
values on the sphere. -/
theorem exists_norm_iteratedFDerivWithin_sphereTimeRotationWord_le (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {a R : ℝ}, 1 ≤ R →
      ∀ {u : ℝ → UnitSphere → ℝ} {G : ℝ × Space → ℝ},
        ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)) →
        (∀ t ≥ a, ∀ x : UnitSphere, G (t, x) = u t x) →
      ∀ (t : ℝ), a ≤ t → ∀ (x : UnitSphere) (w : List (Option (Fin 3 × Fin 3))) {B : ℝ}, 0 ≤ B →
      (∀ z, z.length ≤ w.length + n → |sphereTimeRotationWord R a z u t x| ≤ B) →
      ‖iteratedFDerivWithin ℝ n (fun q : ℝ × Space ↦
        sphereTimeRotationWord R a w u q.1 (sphereNormalize q.2)) (normalizedHeatDomain a)
        (t, (x : Space))‖ ≤ C * B * R ^ n := by
  choose D hD hb using exists_jointRotationCoefficient_jet_bounds
  obtain ⟨C, hC, hc⟩ := exists_norm_iteratedFDerivWithin_of_word_system (ℝ × Space)
    D hD (ι := Option (Fin 3 × Fin 3)) List.cons List.length (fun _ _ ↦ le_rfl) n
  refine ⟨C, hC, ?_⟩
  intro a R hR u G hG he t ht x w B hB hwords
  let K : Set (ℝ × Space) := Ici a ×ˢ Metric.sphere 0 1
  have hsub : K ⊆ normalizedHeatDomain a := fun q hq ↦
    ⟨hq.1, unitSphere_subset_rotationPunctured hq.2⟩
  let v := fun w (q : ℝ × Space) ↦ sphereTimeRotationWord R a w u q.1 (sphereNormalize q.2)
  have hv (w : List (Option (Fin 3 × Fin 3))) :
      ContDiffOn ℝ ∞ (v w) (normalizedHeatDomain a) := by
    obtain ⟨F, hF, hFe⟩ := exists_extension_sphereTimeRotationWord (R := R) hG he w
    have hN : ContDiffOn ℝ ∞ (fun q : ℝ × Space ↦ (q.1, (sphereNormalize q.2 : Space)))
        (normalizedHeatDomain a) := fun q hq ↦
      (contDiff_fst.contDiffAt.prodMk ((contDiffAt_sphereNormalize hq.2).comp q
        contDiff_snd.contDiffAt)).contDiffWithinAt
    exact (hF.comp hN (fun q hq ↦ ⟨hq.1, mem_univ _⟩)).congr
      (fun q hq ↦ (hFe q.1 hq.1 (sphereNormalize q.2)).symm)
  exact hc jointRotationCoefficient
    ((uniqueDiffOn_Ici a).prod isOpen_compl_singleton.uniqueDiffOn) hsub
    (contDiffOn_jointRotationCoefficient a) (fun n i q hq ↦ hb n a i q hq.1 hq.2)
    v R hR hv (jointRotationDerivative (zero_lt_one.trans_le hR) hG he)
    (t, (x : Space)) ⟨ht, x.property⟩ w B hB
    (fun z hz ↦ by simpa only [v, sphereNormalize_coe] using hwords z hz)

/-- A single smooth representative on the closed time slab realizes the
spherical datum and has all its joint jets at unit vectors controlled by the
intrinsic spacetime words. This representative can be used as the ambient
input of the cutoff background profile. -/
theorem exists_sphere_extension_with_time_rotation_jet_bounds :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ {a R : ℝ}, 1 ≤ R → ∀ {u : ℝ → UnitSphere → ℝ} {G : ℝ × Space → ℝ},
      ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)) →
      (∀ t ≥ a, ∀ x : UnitSphere, G (t, x) = u t x) →
      ∃ F : ℝ × Space → ℝ, ContDiffOn ℝ ∞ F (Ici a ×ˢ (univ : Set Space)) ∧
        (∀ t ≥ a, ∀ x : UnitSphere, F (t, x) = u t x) ∧
        ∀ (n : ℕ) (t : ℝ), a ≤ t → ∀ (x : UnitSphere) {B : ℝ}, 0 ≤ B →
          (∀ w, w.length ≤ n → |sphereTimeRotationWord R a w u t x| ≤ B) →
          ‖iteratedFDerivWithin ℝ n F (Ici a ×ˢ (univ : Set Space)) (t, (x : Space))‖ ≤
            C n * B * R ^ n := by
  choose C hC hc using exists_norm_iteratedFDerivWithin_sphereTimeRotationWord_le
  refine ⟨C, hC, ?_⟩
  intro a R hR u G hG he
  let s := Ici a ×ˢ (univ : Set Space)
  let N : ℝ × Space → ℝ := fun q ↦ u q.1 (sphereNormalize q.2)
  have hN : ContDiffOn ℝ ∞ N (normalizedHeatDomain a) := by
    have hmap : ContDiffOn ℝ ∞ (fun q : ℝ × Space ↦ (q.1, (sphereNormalize q.2 : Space)))
        (normalizedHeatDomain a) := fun q hq ↦
      (contDiff_fst.contDiffAt.prodMk ((contDiffAt_sphereNormalize hq.2).comp q
        contDiff_snd.contDiffAt)).contDiffWithinAt
    exact (hG.comp hmap (fun q hq ↦ ⟨hq.1, mem_univ _⟩)).congr
      (fun q hq ↦ (he q.1 hq.1 (sphereNormalize q.2)).symm)
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have hr' : (1 : ℝ) / 2 < 3 / 4 := by norm_num
  let b : ℝ × Space → ℝ := fun q ↦ 1 - radialCutoff hr hr' q.2
  let F : ℝ × Space → ℝ := fun q ↦ b q * N q
  let O : Set (ℝ × Space) := {q | q.2 ≠ 0}
  have ho : IsOpen O := isOpen_compl_singleton.preimage continuous_snd
  have hsO : normalizedHeatDomain a = s ∩ O := by
    ext q
    exact ⟨fun h ↦ ⟨⟨h.1, mem_univ _⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
  have hb : ContDiff ℝ ∞ b :=
    (contDiff_const.sub (contDiff_radialCutoff hr hr')).comp contDiff_snd
  refine ⟨F, ?_, ?_, ?_⟩
  · intro q hq
    by_cases hq₀ : q.2 = 0
    · have hnear : {z : ℝ × Space | ‖z.2‖ < 1 / 2} ∈ 𝓝 q :=
        (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds
          (show ‖q.2‖ < 1 / 2 by rw [hq₀, norm_zero]; exact hr)
      apply (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      · filter_upwards [nhdsWithin_le_nhds hnear] with z hz
        simp only [F, b, radialCutoff_eq_one hr hr' (show ‖z.2‖ ≤ 1 / 2 from hz.le),
          sub_self, zero_mul]
      · simp only [F, b, radialCutoff_eq_one hr hr'
          (show ‖q.2‖ ≤ 1 / 2 by rw [hq₀, norm_zero]; exact hr.le), sub_self, zero_mul]
    · have hnq : q ∈ normalizedHeatDomain a := ⟨hq.1, hq₀⟩
      have hnear : normalizedHeatDomain a ∈ 𝓝[s] q := by
        rw [hsO]
        exact Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ho.mem_nhds hq₀))
      exact hb.contDiffAt.contDiffWithinAt.mul ((hN q hnq).mono_of_mem_nhdsWithin hnear)
  · intro t _ x
    have hx := mem_sphere_zero_iff_norm.mp x.property
    simp only [F, b, N, radialCutoff_eq_zero hr hr'
      (show 3 / 4 ≤ ‖(x : Space)‖ by rw [hx]; norm_num), sub_zero, one_mul, sphereNormalize_coe]
  · intro n t ht x B hB hword
    have hx := mem_sphere_zero_iff_norm.mp x.property
    have hnear : {q : ℝ × Space | 3 / 4 < ‖q.2‖} ∈ 𝓝 (t, (x : Space)) :=
      (isOpen_lt continuous_const (continuous_norm.comp continuous_snd)).mem_nhds
        (show 3 / 4 < ‖(x : Space)‖ by rw [hx]; norm_num)
    have hEq : F =ᶠ[𝓝[s] (t, (x : Space))] N := by
      filter_upwards [nhdsWithin_le_nhds hnear] with q hq
      simp only [F, b, radialCutoff_eq_zero hr hr' (show 3 / 4 ≤ ‖q.2‖ from hq.le), sub_zero, one_mul]
    have hts : (t, (x : Space)) ∈ s := ⟨ht, mem_univ _⟩
    have hi := (hEq.iteratedFDerivWithin (𝕜 := ℝ) n).eq_of_nhdsWithin hts
    change ‖iteratedFDerivWithin ℝ n F s (t, (x : Space))‖ ≤ _
    rw [hi, ← iteratedFDerivWithin_inter_open ho (show (t, (x : Space)) ∈ O from
      unitSphere_subset_rotationPunctured x.property), ← hsO]
    exact hc n hR hG he t ht x [] hB (by simpa only [List.length_nil, Nat.zero_add] using hword)

private theorem sphereTimeRotationWord_eq_iteratedDeriv_of_contDiff {a R : ℝ}
    {u : ℝ → UnitSphere → ℝ} {F : ℝ × Space → ℝ} (hF : ContDiff ℝ ∞ F)
    (he : ∀ t ≥ a, ∀ x : UnitSphere, F (t, x) = u t x)
    (w : List (Option (Fin 3 × Fin 3))) (t : ℝ) (ht : a ≤ t) (x : UnitSphere) :
    sphereTimeRotationWord R a w u t x =
      (R⁻¹) ^ w.countP Option.isNone *
        iteratedDeriv (w.countP Option.isNone)
          (fun s ↦ scaledSphereWord R (w.filterMap id) (fun y : UnitSphere ↦ F (s, y)) x) t := by
  have hF' : ContDiff ℝ ∞ (Function.uncurry fun t (x : Space) ↦ F (t, x)) := hF
  have hcurve (v : List (Fin 3 × Fin 3)) (x : UnitSphere) :
      ContDiff ℝ ∞ (fun s ↦ scaledSphereWord R v (fun y : UnitSphere ↦ F (s, y)) x) := by
    have heq (s : ℝ) : scaledSphereWord R v (fun y : UnitSphere ↦ F (s, y)) x =
        scaledAngularWord R v (fun y ↦ F (s, y)) x :=
      congrFun (scaledSphereWord_restrict R v (hF.comp (contDiff_const.prodMk contDiff_id))) x
    simp_rw [heq]
    exact (contDiff_uncurry_scaledAngularWord R v hF').comp (contDiff_id.prodMk contDiff_const)
  induction w generalizing t x with
  | nil => simpa only [sphereTimeRotationWord, List.countP_nil, List.filterMap_nil, pow_zero,
      one_mul, iteratedDeriv_zero, scaledSphereWord] using (he t ht x).symm
  | cons i w ih =>
    cases i with
    | none =>
      let k := w.countP Option.isNone
      let g : ℝ → ℝ := fun s ↦ scaledSphereWord R (w.filterMap id) (fun y : UnitSphere ↦ F (s, y)) x
      let c := (R⁻¹) ^ k
      have hEq : EqOn (fun s ↦ sphereTimeRotationWord R a w u s x)
          (fun s ↦ c * iteratedDeriv k g s) (Ici a) := fun s hs ↦ ih s hs x
      have hg : ContDiff ℝ ∞ g := hcurve (w.filterMap id) x
      have hWithin : EqOn (iteratedDeriv k g) (iteratedDerivWithin k g (Ici a)) (Ici a) :=
        fun q hq ↦ (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici a)
          (hg.contDiffAt.of_le (by simp)) hq).symm
      rw [sphereTimeRotationWord]
      change R⁻¹ * derivWithin _ (Ici a) t = _
      rw [derivWithin_congr hEq (hEq ht), derivWithin_const_mul_field,
        derivWithin_congr hWithin (hWithin ht), ← iteratedDerivWithin_succ,
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici a) (hg.contDiffAt.of_le (by simp)) ht]
      simp only [List.countP_cons, Option.isNone_none, ite_true, List.filterMap_cons, id_eq,
        pow_succ, c, k, g]
      ring
    | some ij =>
      let k := w.countP Option.isNone
      let c := (R⁻¹) ^ k
      have hEq : sphereTimeRotationWord R a w u t = fun y ↦
          c * iteratedDeriv k
            (fun s ↦ scaledSphereWord R (w.filterMap id) (fun z : UnitSphere ↦ F (s, z)) y) t :=
        funext fun y ↦ ih t ht y
      have hcomm (v : List (Fin 3 × Fin 3)) (y : UnitSphere) :
          iteratedDeriv k (fun s ↦ scaledSphereWord R v (fun z : UnitSphere ↦ F (s, z)) y) t =
          scaledSphereWord R v (fun z : UnitSphere ↦ iteratedDeriv k (fun s ↦ F (s, z)) t) y :=
        iteratedDeriv_scaledSphereWord_restrict hF' R v k t y
      change scaledSphereWord R [ij] (sphereTimeRotationWord R a w u t) x = _
      rw [hEq, scaledSphereWord_const_mul]
      simp only [List.countP_cons, Option.isNone_some, id_eq]
      change c * scaledSphereWord R [ij] (fun y ↦ iteratedDeriv k
        (fun s ↦ scaledSphereWord R (w.filterMap id) (fun z : UnitSphere ↦ F (s, z)) y) t) x =
        c * iteratedDeriv k
          (fun s ↦ scaledSphereWord R (ij :: w.filterMap id) (fun z : UnitSphere ↦ F (s, z)) x) t
      simp_rw [hcomm]
      rfl

/-- Interleaving time and angular letters gives the usual time derivative of
the rotation word with the time letters removed. This identity holds at the
initial time when the datum has a smooth representative on the closed slab. -/
theorem sphereTimeRotationWord_eq_iteratedDerivWithin {a R : ℝ}
    {u : ℝ → UnitSphere → ℝ} {G : ℝ × Space → ℝ}
    (hG : ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)))
    (he : ∀ t ≥ a, ∀ x : UnitSphere, G (t, x) = u t x)
    (w : List (Option (Fin 3 × Fin 3))) (t : ℝ) (ht : a ≤ t) (x : UnitSphere) :
    sphereTimeRotationWord R a w u t x =
      (R⁻¹) ^ w.countP Option.isNone *
        iteratedDerivWithin (w.countP Option.isNone)
          (fun s ↦ scaledSphereWord R (w.filterMap id) (u s) x) (Ici a) t := by
  obtain ⟨H, hH, hHe⟩ := exists_contDiff_eqOn_timeSlab_unitSphere
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hG)
  let F : ℝ × Space → ℝ := fun q ↦ (H q).re
  have hF : ContDiff ℝ ∞ F := Complex.reCLM.contDiff.comp hH
  have hFe (s : ℝ) (hs : a ≤ s) (y : UnitSphere) : F (s, y) = u s y := by
    change (H (s, y)).re = _
    rw [hHe ⟨s, hs⟩ y, Function.comp_apply, Complex.ofRealCLM_apply, Complex.ofReal_re, he s hs y]
  have heq : EqOn (fun s ↦ scaledSphereWord R (w.filterMap id) (u s) x)
      (fun s ↦ scaledSphereWord R (w.filterMap id) (fun y : UnitSphere ↦ F (s, y)) x) (Ici a) := by
    intro s hs
    change scaledSphereWord R (w.filterMap id) (u s) x = _
    rw [show u s = fun y : UnitSphere ↦ F (s, y) from funext fun y ↦ (hFe s hs y).symm]
  have hcd : ContDiff ℝ ∞
      (fun s ↦ scaledSphereWord R (w.filterMap id) (fun y : UnitSphere ↦ F (s, y)) x) := by
    have heq' (s : ℝ) : scaledSphereWord R (w.filterMap id) (fun y : UnitSphere ↦ F (s, y)) x =
        scaledAngularWord R (w.filterMap id) (fun y ↦ F (s, y)) x :=
      congrFun (scaledSphereWord_restrict R (w.filterMap id)
        (hF.comp (contDiff_const.prodMk contDiff_id))) x
    simp_rw [heq']
    exact (contDiff_uncurry_scaledAngularWord R (w.filterMap id)
      (f := fun s y ↦ F (s, y)) hF).comp (contDiff_id.prodMk contDiff_const)
  have hjet := congrArg
    (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin (w.countP Option.isNone) ↦ ℝ) ℝ ↦
      L (fun _ ↦ 1)) (iteratedFDerivWithin_congr heq ht (w.countP Option.isNone))
  change iteratedDerivWithin _ _ (Ici a) t = iteratedDerivWithin _ _ (Ici a) t at hjet
  rw [sphereTimeRotationWord_eq_iteratedDeriv_of_contDiff hF hFe w t ht x,
    hjet, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici a) (hcd.contDiffAt.of_le (by simp)) ht]

private theorem count_time_add_length_filterMap (w : List (Option (Fin 3 × Fin 3))) :
    w.countP Option.isNone + (w.filterMap id).length = w.length := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change w.countP Option.isNone + (w.filterMap (fun x ↦ x)).length = w.length at ih
    cases i with
    | none =>
      simp only [List.countP_cons, Option.isNone_none, ite_true, List.filterMap_cons, id_eq,
        List.length_cons]
      omega
    | some ij =>
      simp only [List.countP_cons, Option.isNone_some, Bool.false_eq_true, ite_false,
        List.filterMap_cons, id_eq, List.length_cons]
      omega

/-- An ambient representative suitable for the background profile can be
chosen once for all orders. Its joint jets at unit vectors require the
ordinary time derivatives of scaled spherical rotation words through the
same total order. The time derivatives are within the closed half-line. -/
theorem exists_sphere_extension_with_mixed_rotation_jet_bounds :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ {a R : ℝ}, 1 ≤ R → ∀ {u : ℝ → UnitSphere → ℝ} {G : ℝ × Space → ℝ},
      ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)) →
      (∀ t ≥ a, ∀ x : UnitSphere, G (t, x) = u t x) →
      ∃ F : ℝ × Space → ℝ, ContDiffOn ℝ ∞ F (Ici a ×ˢ (univ : Set Space)) ∧
        (∀ t ≥ a, ∀ x : UnitSphere, F (t, x) = u t x) ∧
        ∀ (n : ℕ) (t : ℝ), a ≤ t → ∀ (x : UnitSphere) {B : ℝ}, 0 ≤ B →
          (∀ (m : ℕ) (w : List (Fin 3 × Fin 3)), m + w.length ≤ n →
            |iteratedDerivWithin m (fun s ↦ scaledSphereWord R w (u s) x) (Ici a) t| ≤ B) →
          ‖iteratedFDerivWithin ℝ n F (Ici a ×ˢ (univ : Set Space)) (t, (x : Space))‖ ≤
            C n * B * R ^ n := by
  obtain ⟨C, hC, hc⟩ := exists_sphere_extension_with_time_rotation_jet_bounds
  refine ⟨C, hC, ?_⟩
  intro a R hR u G hG he
  obtain ⟨F, hF, hFe, hFbound⟩ := hc hR hG he
  refine ⟨F, hF, hFe, ?_⟩
  intro n t ht x B hB hwords
  apply hFbound n t ht x hB
  intro w hw
  rw [sphereTimeRotationWord_eq_iteratedDerivWithin hG he w t ht x, abs_mul,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hR)) _)]
  have hpow : (R⁻¹) ^ w.countP Option.isNone ≤ 1 :=
    pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hR)) (inv_le_one_of_one_le₀ hR)
  exact (mul_le_of_le_one_left (abs_nonneg _) hpow).trans
    (hwords _ _ ((count_time_add_length_filterMap w).trans_le hw))

end

end NLW
