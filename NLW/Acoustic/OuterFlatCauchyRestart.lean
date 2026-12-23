module

public import NLW.Acoustic.OuterFlatCauchyRead
public import NLW.Acoustic.OuterFlatCauchySmooth

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local solutions about each point of a disk

Lemma B.4(iii), shrinking domains: at a restart time `σ` and for each center `y₀` in the disk, the
data are extended from the largest disk about `y₀` and the extended system is solved, for data with
the bounds `IsRestart` and under the profile bounds `IsChartRegion`. The length of the time interval
depends neither on `σ` nor on `y₀`, although the radius of the disk about `y₀` may be arbitrarily
small.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

variable {O : OuterProfile} {F : OuterFrame} {ε κ C R₀ r : ℝ} {o : ℝ × ℝ}

/-- The profile bounds on the disks up to a time `e`, used in the flux condition.
The constants are slightly weaker than those of the profiles, so that `e` may
be slightly larger than `3 / 2`. -/
structure IsChartRegion (O : OuterProfile) (F : OuterFrame) (ε κ C R₀ r e : ℝ) (o : ℝ × ℝ) : Prop where
  speed : ∀ t ∈ Icc (ε ^ 2 * R₀) e, ∀ Y : InwardTraceParameters,
    Y.1 ∈ slowDisk C ε R₀ r o t → 2 / 3 ≤ O.speed F ε (t, Y)
  graph : ∀ t ∈ Icc (ε ^ 2 * R₀) e, ∀ Y : InwardTraceParameters,
    Y.1 ∈ slowDisk C ε R₀ r o t → |O.d ε (t, Y)| ≤ 21 / 10
  slow : ∀ t ∈ Icc (ε ^ 2 * R₀) e, ∀ Y : InwardTraceParameters,
    Y.1 ∈ slowDisk C ε R₀ r o t → ∀ i,
      |outerCoeff F.D (Sum.inr i) / ε + O.T₁ F ε (Sum.inr i) (t, Y)| ≤ (κ / 2 + C / 200) * ε

/-- The bounds of the data at a time `σ`. -/
structure IsRestart (O : OuterProfile) (F : OuterFrame) (ε C R₀ r K : ℝ) (o : ℝ × ℝ) (σ : ℝ)
    (w : OuterChartPoint → ℝ) (p : Fin 2 → OuterChartPoint → ℝ) : Prop where
  small : ∀ Y : InwardTraceParameters, Y.1 ∈ slowDisk C ε R₀ r o σ → |w (σ, Y)| ≤ 1 / 4
  time : ∀ Y : InwardTraceParameters, Y.1 ∈ slowDisk C ε R₀ r o σ →
    1 / 2 * σ ≤ (O.system F ε w p).A (σ, Y)
  word_w : ∀ Y : InwardTraceParameters, Y.1 ∈ slowDisk C ε R₀ r o σ → ∀ v : List BootLetter,
    v.length ≤ 18 → |outerChartWord (outerChartLetter ε) (v.map some) w (σ, Y)| ≤ K
  word_p : ∀ Y : InwardTraceParameters, Y.1 ∈ slowDisk C ε R₀ r o σ → ∀ v : List BootLetter,
    v.length ≤ 18 → ∀ i, |outerChartWord (outerChartLetter ε) (v.map some) (p i) (σ, Y)| ≤ K

/-- The smoothed radius is Lipschitz. -/
theorem bootRadius_le_add (o y y₀ : ℝ × ℝ) :
    bootRadius o y ≤ bootRadius o y₀ + √(planarNormSq (y - y₀)) := by
  set a := y₀ - o
  set b := y - y₀
  have e : y - o = a + b := by simp [a, b]
  have ha := planarNormSq_nonneg' a
  have hb := planarNormSq_nonneg' b
  unfold bootRadius
  rw [e]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have h₁ := Real.sq_sqrt (by linarith only [ha] : 0 ≤ 1 + planarNormSq a)
  have h₂ := Real.sq_sqrt hb
  have h₃ : a.1 * b.1 + a.2 * b.2 ≤ √(1 + planarNormSq a) * √(planarNormSq b) := by
    refine Real.le_sqrt_of_sq_le ?_ |>.trans_eq (Real.sqrt_mul (by linarith only [ha]) _)
    have h₄ : (a.1 * b.1 + a.2 * b.2) ^ 2 ≤ planarNormSq a * planarNormSq b := by
      unfold planarNormSq
      nlinarith only [sq_nonneg (a.1 * b.2 - a.2 * b.1)]
    exact h₄.trans (mul_le_mul_of_nonneg_right (by linarith only) hb)
  have h₅ : planarNormSq (a + b) = planarNormSq a + 2 * (a.1 * b.1 + a.2 * b.2) + planarNormSq b := by
    unfold planarNormSq
    simp only [Prod.fst_add, Prod.snd_add]
    ring
  rw [h₅]
  linarith only [h₁, h₂, h₃]

theorem abs_sub_le_bootRadius (o y : ℝ × ℝ) : |y.1 - o.1| ≤ bootRadius o y ∧
    |y.2 - o.2| ≤ bootRadius o y := by
  constructor
  · refine Real.abs_le_sqrt ?_
    have := sq_nonneg (y - o).2
    unfold planarNormSq
    change (y - o).1 ^ 2 ≤ _
    linarith only [this]
  · refine Real.abs_le_sqrt ?_
    have := sq_nonneg (y - o).1
    unfold planarNormSq
    change (y - o).2 ^ 2 ≤ _
    linarith only [this]

theorem slowDisk_antitone (hC : 0 ≤ C) (hε : 0 < ε) (hR : 0 < R₀) {r r' t t' : ℝ} (hr : r' ≤ r)
    (ht : ε ^ 2 * R₀ ≤ t) (h : t ≤ t') : slowDisk C ε R₀ r' o t' ⊆ slowDisk C ε R₀ r o t := by
  intro y hy
  have h₁ := outgoingReach_mono hC hε hR ht h
  change bootRadius o y < r' - outgoingReach C ε R₀ t' at hy
  change bootRadius o y < r - outgoingReach C ε R₀ t
  linarith only [hy, h₁, hr]

/-- The side of the box. -/
@[expose] noncomputable def boxSide (r : ℝ) : ℝ := 64 * (r + 1)

/-- The time matrix where neither modification is active. -/
theorem flatSystem_mass_none {L c t : ℝ} {u : Option (Fin 2) → FlatPoint → ℝ}
    {x : FlatPoint} (hU : O.speed F ε (t, flatChart o L x) ≠ 0)
    (hsmall : |(O.speed F ε (t, flatChart o L x))⁻¹ * u none x| ≤ 1 / 2) :
    flatSubst ((O.flatSystem F ε o L c).mass none) t u x = flatFloor c (t + ε ^ 2 *
      O.a₁ F ε (t, flatChart o L x) - u none x * ((O.speed F ε (t, flatChart o L x))⁻¹ *
        (O.speed F ε (t, flatChart o L x) + u none x)⁻¹)) := by
  set Z : OuterChartPoint := (t, flatChart o L x)
  set U := O.speed F ε Z
  set w := u none x
  have hq : flatQuotient (U⁻¹ * w) = w * (U + w)⁻¹ := by
    rw [flatQuotient_eq hsmall]
    have h₁ : 1 + U⁻¹ * w = U⁻¹ * (U + w) := by rw [mul_add, inv_mul_cancel₀ hU]
    rw [h₁, mul_inv, inv_inv]
    have h₂ : U⁻¹ * w * (U * (U + w)⁻¹) = (U⁻¹ * U) * (w * (U + w)⁻¹) := by ring
    rw [h₂, inv_mul_cancel₀ hU, one_mul]
  change flatFloor c (t + ε ^ 2 * O.a₁ F ε Z - U⁻¹ * flatQuotient (U⁻¹ * w)) = _
  rw [hq]
  congr 1
  ring

/-- The quotient is small when `R^out ≥ 2 / 3` and `w₁` is small. -/
theorem abs_inv_mul_le {U w : ℝ} (hU : 2 / 3 ≤ U) (hw : |w| ≤ 1 / 3) : |U⁻¹ * w| ≤ 1 / 2 := by
  have hU₀ : 0 < U := lt_of_lt_of_le (by norm_num) hU
  rw [abs_mul, abs_of_pos (inv_pos.mpr hU₀), inv_mul_le_iff₀ hU₀]
  linarith only [hU, hw]

/-- Appendix B.2: local solutions about every center, with a common length of the time interval.
-/
theorem exists_restart_solutions (hO : O.Smooth) (hp : O.Periodic) (hU : ∀ z, O.speed F ε z ≠ 0)
    (hC : 0 ≤ C) (hε : 0 < ε) (hR : 0 < R₀) (hr : 0 < r) {e : ℝ}
    (he : 3 / 2 ≤ e) (hreg : IsChartRegion O F ε κ C R₀ r e o) (K : ℝ) :
    ∃ δ > (0 : ℝ), ∀ σ ∈ Icc (ε ^ 2 * R₀) (3 / 2), ∀ r' ≤ r, ∀ w p, ContDiff ℝ ∞ w →
      OuterChartPeriodic w → (∀ v, ContDiff ℝ ∞ (p v)) → (∀ v, OuterChartPeriodic (p v)) →
      IsRestart O F ε C R₀ r' K o σ w p → ∀ y₀ ∈ slowDisk C ε R₀ r' o σ, ∃ u q,
        IsFlatSolution (O.flatSystem F ε o (boxSide r) (ε ^ 2 * R₀ / 9)) {t | |t - σ| < δ} u q ∧
        ∀ x ∈ flatInner, planarNormSq ((flatChart o (boxSide r) x).1 - y₀) ≤
          (7 / 8 * (ChartSystem.chartRadius C ε R₀ r' σ - bootRadius o y₀)) ^ 2 →
            (u σ none x = w (σ, flatChart o (boxSide r) x) ∧
              ∀ i, u σ (some i) x = p i (σ, flatChart o (boxSide r) x)) ∧
            ∀ t, |t - σ| < δ → |u t none x| ≤ 1 / 3 ∧ 49 / 100 * t ≤
              flatSubst ((O.flatSystem F ε o (boxSide r) (ε ^ 2 * R₀ / 9)).mass none) t (u t) x := by
  set L := boxSide r with hLdef
  set c := ε ^ 2 * R₀ / 9 with hcdef
  have hs₀ : 0 < ε ^ 2 * R₀ := by positivity
  have hc : 0 < c := by positivity
  have hL₁ : 1 ≤ L := by rw [hLdef, boxSide]; linarith only [hr]
  have hL₀ : 0 < L := zero_lt_one.trans_le hL₁
  have hLr : 64 * r ≤ L := by rw [hLdef, boxSide]; linarith only
  have hsys := OuterProfile.isRegular_flatSystem (F := F) (ε := ε) hO hp hU o L hc
  set S := O.flatSystem F ε o L c with hS
  -- The bounds of the extended data.
  obtain ⟨CE, hCE, hext⟩ := exists_flat_extension
  set K' := CE * (L ^ 18 * max K 0) with hK'
  have hK'₀ : 0 ≤ K' := by positivity
  obtain ⟨δ₀, hδ₀, hδ₁, M, hloc⟩ := hsys.exists_local_solution (ε ^ 2 * R₀) (3 / 2) K'
  set M' := max M 0
  have hM' : 0 ≤ M' := le_max_right _ _
  -- The rate of change of the time matrix.
  obtain ⟨Cm, hCm, hmass⟩ : ∃ Cm, 0 ≤ Cm ∧ ∀ t ∈ Icc (ε ^ 2 * R₀ - 1) (3 / 2 + 1),
      ∀ u q : Option (Fin 2) → FlatPoint → ℝ, (∀ a, IsFlat (u a)) → (∀ a x, |u a x| ≤ K' + M') →
        (∀ a x, |q a x| ≤ M') → ∀ x, |S.massRate t u q none x| ≤ Cm := by
    obtain ⟨D, hD, h⟩ := exists_common_constant (ι := Option (Option (Fin 2)))
      (P := fun b C ↦ ∀ t ∈ Icc (ε ^ 2 * R₀ - 1) (3 / 2 + 1), ∀ u : Option (Fin 2) → FlatPoint → ℝ,
        (∀ a, IsFlat (u a)) → (∀ a, FlatSup 0 (u a) (K' + M')) →
          FlatSup 0 (flatSubst (inwardTraceDirectional (b.elim (1, 0, 0) fun b ↦
            (0, 0, Pi.single b 1)) (S.mass none)) t u) C)
      (fun b _ _ hC h t ht u hu hM ↦ (h t ht u hu hM).mono hC)
      fun b ↦ (((hsys.mass none).directional _).exists_sup _ _ 0 (K' + M')).imp fun _ h ↦ h.2
    refine ⟨D + (Finset.univ : Finset (Option (Fin 2))).card * (D * M'), by positivity, ?_⟩
    intro t ht u q hu hu₀ hq₀ x
    have hu' (a : Option (Fin 2)) : FlatSup 0 (u a) (K' + M') := fun w hw x ↦ by
      obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)
      exact hu₀ a x
    refine (abs_add_le _ _).trans (add_le_add (h none t ht u hu hu' [] le_rfl x) ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun b _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]))
    rw [abs_mul]
    exact mul_le_mul (h (some b) t ht u hu hu' [] le_rfl x) (hq₀ b x) (abs_nonneg _) hD
  refine ⟨min δ₀ (min (1 / (12 * (M' + 1))) (ε ^ 2 * R₀ / (100 * (Cm + 1)))), by positivity, ?_⟩
  set δ := min δ₀ (min (1 / (12 * (M' + 1))) (ε ^ 2 * R₀ / (100 * (Cm + 1))))
  have hδM : M' * δ ≤ 1 / 12 := by
    have h₁ : δ ≤ 1 / (12 * (M' + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have h₂ := (le_div_iff₀ (by positivity : 0 < 12 * (M' + 1))).mp h₁
    have h₃ : 0 ≤ δ := by positivity
    linarith only [h₂, h₃]
  have hδC : (Cm + 1) * δ ≤ ε ^ 2 * R₀ / 100 := by
    have h₁ : δ ≤ ε ^ 2 * R₀ / (100 * (Cm + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have h₂ := (le_div_iff₀ (by positivity : 0 < 100 * (Cm + 1))).mp h₁
    linarith only [h₂]
  intro σ hσ r' hr' w p hw hwp hpw hpp hdata y₀ hy₀
  -- The geometry of the disk about the center.
  have hreach : 0 ≤ outgoingReach C ε R₀ σ := by
    have := outgoingReach_mono (C := C) hC hε hR le_rfl hσ.1
    rwa [outgoingReach_initial] at this
  set ρ := ChartSystem.chartRadius C ε R₀ r' σ - bootRadius o y₀ with hρ
  have hρ₀ : 0 < ρ := sub_pos.mpr hy₀
  have hchart : ChartSystem.chartRadius C ε R₀ r' σ ≤ r := by
    unfold ChartSystem.chartRadius
    linarith only [hreach, hr']
  have hρr : ρ ≤ r := by
    have := one_le_bootRadius o y₀
    linarith only [hρ, hchart, this]
  let s₀ : ℝ × ℝ := ((y₀.1 - o.1) / L + 1 / 2, (y₀.2 - o.2) / L + 1 / 2)
  have hcenter {a : ℝ} (ha : |a| ≤ bootRadius o y₀) : |a / L + 1 / 2 - 1 / 2| ≤ 1 / 32 := by
    rw [add_sub_cancel_right, abs_div, abs_of_pos hL₀, div_le_iff₀ hL₀]
    have : bootRadius o y₀ < ChartSystem.chartRadius C ε R₀ r' σ := hy₀
    linarith only [ha, this, hchart, hLr, hr]
  have hs₀' : |s₀.1 - 1 / 2| ≤ 1 / 32 ∧ |s₀.2 - 1 / 2| ≤ 1 / 32 :=
    ⟨hcenter (abs_sub_le_bootRadius o y₀).1, hcenter (abs_sub_le_bootRadius o y₀).2⟩
  have hrad : 0 < ρ / L := div_pos hρ₀ hL₀
  have hrad' : ρ / L ≤ 1 / 32 := by
    rw [div_le_iff₀ hL₀]
    linarith only [hρr, hLr, hr]
  have hdist {x : FlatPoint} (hx : x ∈ flatInner) :
      planarNormSq ((flatChart o L x).1 - y₀) = L ^ 2 * planarNormSq (x.1 - s₀) := by
    rw [flatChart_inner hx]
    unfold planarNormSq
    simp only [Prod.fst_sub, Prod.snd_sub, s₀]
    field_simp
    ring
  have hmem {x : FlatPoint} (hx : x ∈ flatInner) (h : planarNormSq (x.1 - s₀) < (ρ / L) ^ 2) :
      (flatChart o L x).1 ∈ slowDisk C ε R₀ r' o σ := by
    have h₁ : planarNormSq ((flatChart o L x).1 - y₀) < ρ ^ 2 := by
      rw [hdist hx]
      have h₂ := mul_lt_mul_of_pos_left h (pow_pos hL₀ 2)
      have e : L ^ 2 * (ρ / L) ^ 2 = ρ ^ 2 := by field_simp
      rwa [e] at h₂
    have h₂ : √(planarNormSq ((flatChart o L x).1 - y₀)) < ρ := (Real.sqrt_lt' hρ₀).mpr h₁
    have h₃ := bootRadius_le_add o (flatChart o L x).1 y₀
    change bootRadius o _ < ChartSystem.chartRadius C ε R₀ r' σ
    linarith only [h₂, h₃, hρ]
  -- The extended data.
  have hwords {f : OuterChartPoint → ℝ} (hf : ContDiff ℝ ∞ f) (hfp : OuterChartPeriodic f)
      (hb : ∀ Y : InwardTraceParameters, Y.1 ∈ slowDisk C ε R₀ r' o σ → ∀ v : List BootLetter,
        v.length ≤ 18 → |outerChartWord (outerChartLetter ε) (v.map some) f (σ, Y)| ≤ K) :
      ∃ g, IsFlat g ∧ FlatSup 9 g K' ∧ ∀ x ∈ flatInner,
        planarNormSq (x.1 - s₀) ≤ (7 / 8 * (ρ / L)) ^ 2 → g x = f (σ, flatChart o L x) := by
    obtain ⟨g, hg, hgs, hge⟩ := hext s₀ hs₀' (ρ / L) hrad hrad' (flatPull o L f σ)
      (isFlat_pull hf hfp σ) (L ^ 18 * max K 0) fun v hv x hx hxr ↦ by
        rw [flatWord_pull_word (ε := ε) hf hfp σ v hx, abs_mul]
        have h₁ := (abs_scale_prod_le hL₁ v).trans (pow_le_pow_right₀ hL₁ hv)
        exact mul_le_mul h₁ ((hb _ (hmem hx hxr) v hv).trans (le_max_left _ _)) (abs_nonneg _)
          (by positivity)
    exact ⟨g, hg, hgs, hge⟩
  have hall (a : Option (Fin 2)) : ∃ g, IsFlat g ∧ FlatSup 9 g K' ∧ ∀ x ∈ flatInner,
      planarNormSq (x.1 - s₀) ≤ (7 / 8 * (ρ / L)) ^ 2 → g x = a.elim w p (σ, flatChart o L x) := by
    rcases a with _ | i
    · exact hwords hw hwp hdata.word_w
    · exact hwords (hpw i) (hpp i) fun Y hY v hv ↦ hdata.word_p Y hY v hv i
  choose g hg hgs hge using hall
  obtain ⟨u, q, husol, hu₀, hqM⟩ := hloc σ hσ g hg hgs
  have hsub : {t | |t - σ| < δ} ⊆ {t | |t - σ| < δ₀} := fun t (ht : |t - σ| < δ) ↦
    ht.trans_le (min_le_left _ _)
  refine ⟨u, q, ⟨fun t ht ↦ husol.flat_u t (hsub ht), fun t ht ↦ husol.flat_q t (hsub ht),
    fun v a ↦ (husol.cont_u v a).mono (prod_mono hsub Subset.rfl),
    fun v a ↦ (husol.cont_q v a).mono (prod_mono hsub Subset.rfl),
    fun t ht ↦ husol.deriv t (hsub ht), fun t ht ↦ husol.eq t (hsub ht)⟩, ?_⟩
  intro x hx hxr
  have hxr' : planarNormSq (x.1 - s₀) ≤ (7 / 8 * (ρ / L)) ^ 2 := by
    rw [hdist hx] at hxr
    have h₁ : (7 / 8 * (ρ / L)) ^ 2 = (7 / 8 * ρ) ^ 2 / L ^ 2 := by
      rw [← mul_div_assoc, div_pow]
    rw [h₁, le_div_iff₀' (pow_pos hL₀ 2)]
    exact hxr
  have hxσ : (flatChart o L x).1 ∈ slowDisk C ε R₀ r' o σ := by
    refine hmem hx (hxr'.trans_lt ?_)
    exact pow_lt_pow_left₀ (by linarith only [hrad]) (by positivity) two_ne_zero
  have hval : u σ none x = w (σ, flatChart o L x) := by rw [hu₀]; exact hge none x hx hxr'
  refine ⟨⟨hval, fun i ↦ by rw [hu₀]; exact hge (some i) x hx hxr'⟩, fun t ht ↦ ?_⟩
  -- The values change little on the short interval.
  have hball : Convex ℝ {t : ℝ | |t - σ| < δ₀} := by
    have e : {t : ℝ | |t - σ| < δ₀} = Metric.ball σ δ₀ := by
      ext t
      rw [Metric.mem_ball, Real.dist_eq]
      rfl
    rw [e]
    exact convex_ball σ δ₀
  have hσm : σ ∈ {t : ℝ | |t - σ| < δ₀} := by
    change |σ - σ| < δ₀
    rw [sub_self, abs_zero]
    exact hδ₀
  have hu₁ (a : Option (Fin 2)) (τ : ℝ) (hτ : |τ - σ| < δ₀) (z : FlatPoint) :
      |u τ a z - u σ a z| ≤ M' * |τ - σ| := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := M') (f := fun τ ↦ u τ a z)
      (f' := fun τ ↦ q τ a z) (fun τ hτ ↦ (husol.deriv τ hτ [] a z).hasDerivWithinAt)
      (fun τ hτ ↦ (hqM τ hτ a z).trans (le_max_left _ _)) hball hσm hτ
    simpa only [Real.norm_eq_abs] using h
  have hu₂ (τ : ℝ) (hτ : |τ - σ| < δ₀) (a : Option (Fin 2)) (z : FlatPoint) :
      |u τ a z| ≤ K' + M' := by
    have h₁ := hu₁ a τ hτ z
    have h₂ : |u σ a z| ≤ K' := by rw [hu₀]; exact hgs a [] (Nat.zero_le _) z
    have h₃ : M' * |τ - σ| ≤ M' := mul_le_of_le_one_right hM' (hτ.le.trans hδ₁)
    have h₄ := abs_sub_abs_le_abs_sub (u τ a z) (u σ a z)
    linarith only [h₁, h₂, h₃, h₄]
  have htδ : |t - σ| < δ₀ := hsub ht
  have h34 := hreg.speed σ ⟨hσ.1, hσ.2.trans he⟩ (flatChart o L x) (slowDisk_antitone hC hε hR hr' hσ.1 le_rfl hxσ)
  constructor
  · have h₁ := hu₁ none t htδ x
    have h₂ := hdata.small _ hxσ
    rw [← hval] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (le_of_lt ht) hM'
    have h₄ := abs_sub_abs_le_abs_sub (u t none x) (u σ none x)
    linarith only [h₁, h₂, h₃, h₄, hδM]
  · let m : ℝ → ℝ := fun τ ↦ flatSubst (S.mass none) τ (u τ) x
    have hm (τ : ℝ) (hτ : |τ - σ| < δ₀) : HasDerivAt m (S.massRate τ (u τ) (q τ) none x) τ :=
      (hsys.mass none).hasDerivAt_subst (z := fun τ b ↦ u τ b x) (z' := fun b ↦ q τ b x) x
        fun b ↦ husol.deriv τ hτ [] b x
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := Cm) (f := m)
      (fun τ hτ ↦ (hm τ hτ).hasDerivWithinAt) (fun τ hτ ↦ by
        have hτ' := abs_lt.mp (hτ.trans_le hδ₁)
        exact hmass τ ⟨by linarith only [hτ'.1, hσ.1], by linarith only [hτ'.2, hσ.2]⟩ (u τ) (q τ)
          (husol.flat_u τ hτ) (hu₂ τ hτ) (fun a z ↦ (hqM τ hτ a z).trans (le_max_left _ _)) x)
      hball hσm htδ
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    have hstart : 1 / 2 * σ ≤ m σ := by
      have h₁ := hdata.time _ hxσ
      have h₂ : m σ = flatFloor c ((O.system F ε w p).A (σ, flatChart o L x)) := by
        change flatSubst (S.mass none) σ (u σ) x = _
        rw [hS, flatSystem_mass_none (hU _) (abs_inv_mul_le h34 (by
          rw [hval]; exact (hdata.small _ hxσ).trans (by norm_num))), hval]
        rfl
      rw [h₂, flatFloor_eq hc (by
        refine le_trans ?_ h₁
        rw [hcdef]
        linarith only [hσ.1, hs₀])]
      exact h₁
    have h₃ : Cm * |t - σ| ≤ Cm * δ := mul_le_mul_of_nonneg_left (le_of_lt ht) hCm
    have h₄ := (abs_le.mp h).1
    have h₅ := (abs_lt.mp ht).2
    change 49 / 100 * t ≤ m t
    have h₆ : 0 < δ := by positivity
    linarith only [hstart, h₃, h₄, h₅, h₆, hδC, hσ.1]

end NLW
