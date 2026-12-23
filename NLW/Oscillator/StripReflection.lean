module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic

import NLW.Oscillator.TailRectangle
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Analytic gluing and Schwarz reflection for oscillator strips -/

public section

open Filter Metric Set
open scoped ComplexConjugate Topology

namespace NLW

/-- Conjugating both the input and the output preserves complex analyticity. -/
theorem analyticAt_conj_comp_conj {F : ℂ → ℂ} {z : ℂ}
    (hF : AnalyticAt ℂ F (conj z)) : AnalyticAt ℂ (fun w => conj (F (conj w))) z := by
  have h := hF.eventually_analyticAt
  have h' : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ F (conj w) :=
    Complex.isometry_conj.continuous.continuousAt.tendsto.eventually h
  apply DifferentiableOn.analyticAt (s := {w | AnalyticAt ℂ F (conj w)}) _ h'
  intro w hw
  have hd := hw.differentiableAt.comp_ringHom (starRingEnd ℂ) (starRingEnd ℂ)
  simpa only [Function.comp_def, Complex.conj_conj] using hd.differentiableWithinAt

private theorem eventuallyEq_of_real_germ {F G : ℂ → ℂ} {x : ℝ}
    (hF : AnalyticAt ℂ F (x : ℂ)) (hG : AnalyticAt ℂ G (x : ℂ))
    (heq : ∀ᶠ t : ℝ in 𝓝 x, F (t : ℂ) = G (t : ℂ)) :
    F =ᶠ[𝓝 (x : ℂ)] G := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hF.eventually_analyticAt.and hG.eventually_analyticAt)
  obtain ⟨s, hs, hreal⟩ := Metric.eventually_nhds_iff_ball.mp heq
  let e := min r s
  have he : 0 < e := lt_min hr hs
  have hsub : ball (x : ℂ) e ⊆ ball (x : ℂ) r := ball_subset_ball (min_le_left _ _)
  have hcast : MapsTo Complex.ofReal (Ioo (x - e) (x + e)) (ball (x : ℂ) e) := by
    intro t ht
    rw [mem_ball, Complex.isometry_ofReal.dist_eq, Real.dist_eq, abs_lt]
    exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  have hEq : EqOn F G (ball (x : ℂ) e) :=
    eqOn_of_analyticOnNhd_of_eqOn_real_Ioo (convex_ball _ _).isPreconnected
      (fun _ hw => (hball _ (hsub hw)).1) (fun _ hw => (hball _ (hsub hw)).2)
      (by linarith only [he]) hcast
      (fun t ht => hreal t (ball_subset_ball (min_le_right r s)
        (by simpa only [mem_ball, Complex.isometry_ofReal.dist_eq] using hcast ht)))
  exact Filter.mem_of_superset (ball_mem_nhds _ he) hEq

/-- An analytic function on neighborhoods of an upper rectangle with real trace extends
across the real interval by conjugation. -/
theorem analyticOnNhd_schwarz_reflection {B H : ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
    (hF : AnalyticOnNhd ℂ F {z | |z.re| < B ∧ 0 ≤ z.im ∧ z.im < H})
    (htrace : ∀ t : ℝ, |t| < B → F (t : ℂ) = (f t : ℂ)) :
    AnalyticOnNhd ℂ (fun z => if 0 ≤ z.im then F z else conj (F (conj z)))
      {z | |z.re| < B ∧ |z.im| < H} := by
  intro z hz
  obtain ⟨hre, him⟩ := hz
  by_cases hpos : 0 < z.im
  · apply (hF z ⟨hre, hpos.le, (le_abs_self _).trans_lt him⟩).congr
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hpos] with w hw
    exact (ite_eq_left (show 0 < w.im from hw).le).symm
  by_cases hneg : z.im < 0
  · have hc : conj z ∈ {z : ℂ | |z.re| < B ∧ 0 ≤ z.im ∧ z.im < H} := by
      refine ⟨hre, ?_, ?_⟩
      · simpa only [Complex.conj_im, neg_nonneg] using hneg.le
      · simpa only [Complex.conj_im] using (neg_le_abs z.im).trans_lt him
    apply (analyticAt_conj_comp_conj (hF _ hc)).congr
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds hneg] with w hw
    exact (ite_eq_right (show w.im < 0 from hw).not_ge).symm
  have hz₀ : z.im = 0 := le_antisymm (le_of_not_gt hpos) (le_of_not_gt hneg)
  have hcast : (z.re : ℂ) = z := Complex.ext (Complex.ofReal_re _) (by simp [hz₀])
  have ha : AnalyticAt ℂ F z := hF z ⟨hre, hz₀.ge, (le_abs_self _).trans_lt him⟩
  have hc : conj z = z := Complex.ext (Complex.conj_re _) (by simp [hz₀])
  have hb : AnalyticAt ℂ (fun w => conj (F (conj w))) z :=
    analyticAt_conj_comp_conj (hc.symm ▸ ha)
  have hnear : F =ᶠ[𝓝 z] fun w => conj (F (conj w)) := by
    rw [← hcast] at ha hb ⊢
    apply eventuallyEq_of_real_germ ha hb
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hre] with t ht
    rw [Complex.conj_ofReal, htrace t ht, Complex.conj_ofReal]
  apply ha.congr
  filter_upwards [hnear] with w hw
  by_cases h : 0 ≤ w.im
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    exact hw

private theorem exists_analyticOnNhd_union_of_eqOn
    {U V : Set ℂ} {F G : ℂ → ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (hF : AnalyticOnNhd ℂ F U) (hG : AnalyticOnNhd ℂ G V)
    (heq : EqOn F G (U ∩ V)) :
    ∃ W : ℂ → ℂ, AnalyticOnNhd ℂ W (U ∪ V) ∧ EqOn W F U ∧ EqOn W G V := by
  classical
  have hleft := U.piecewise_eqOn F G
  have hright : EqOn (U.piecewise F G) G V := by
    intro z hz
    by_cases hzU : z ∈ U
    · exact (hleft hzU).trans (heq ⟨hzU, hz⟩)
    · exact (U.piecewise_eqOn_compl F G) hzU
  refine ⟨U.piecewise F G, ?_, hleft, hright⟩
  intro z hz
  rcases hz with hz | hz
  · exact (hF z hz).congr (Filter.Eventually.mono (hU.mem_nhds hz) fun _ hw => (hleft hw).symm)
  · exact (hG z hz).congr (Filter.Eventually.mono (hV.mem_nhds hz) fun _ hw => (hright hw).symm)

/-- The upper compact continuation and the right tail with a common even real trace
extend to one analytic function on the centered open rectangle. The tail trace is only
needed through `T`, as in the tail rectangle construction. The extension preserves
the reflected left tail and the real trace on `[-T, T]`. -/
theorem exists_analyticOnNhd_oscillator_strip_reflection
    {T H : ℝ} {F Wright : ℂ → ℂ} {f : ℝ → ℝ} (hT : 64 < T) (hH : 0 < H)
    (hF : AnalyticOnNhd ℂ F {z | |z.re| < 65 ∧ 0 ≤ z.im ∧ z.im < H})
    (hRight : AnalyticOnNhd ℂ Wright {z | 64 < z.re ∧ z.re < T + 1 / 4 ∧ |z.im| < H})
    (hFtrace : ∀ t : ℝ, |t| < 65 → F (t : ℂ) = (f t : ℂ))
    (hRtrace : ∀ t ∈ Icc 64 T, Wright (t : ℂ) = (f t : ℂ))
    (heven : Function.Even f) :
    ∃ W : ℂ → ℂ, AnalyticOnNhd ℂ W {z | |z.re| < T + 1 / 4 ∧ |z.im| < H} ∧
      EqOn W F {z | |z.re| < 65 ∧ 0 ≤ z.im ∧ z.im < H} ∧
      EqOn W Wright {z | 64 < z.re ∧ z.re < T + 1 / 4 ∧ |z.im| < H} ∧
      EqOn W (fun z => conj (Wright (-conj z)))
        {z | -(T + 1 / 4) < z.re ∧ z.re < -64 ∧ |z.im| < H} ∧
      (∀ t ∈ Icc (-T) T, W (t : ℂ) = (f t : ℂ)) ∧
      (∀ z : ℂ, |z.re| < T + 1 / 4 → |z.im| < H → W (conj z) = conj (W z)) := by
  let C : Set ℂ := {z | |z.re| < 65 ∧ |z.im| < H}
  let R : Set ℂ := {z | 64 < z.re ∧ z.re < T + 1 / 4 ∧ |z.im| < H}
  let L : Set ℂ := {z | -(T + 1 / 4) < z.re ∧ z.re < -64 ∧ |z.im| < H}
  let D : Set ℂ := {z | |z.re| < T + 1 / 4 ∧ |z.im| < H}
  let Fc (z : ℂ) : ℂ := if 0 ≤ z.im then F z else conj (F (conj z))
  let Wleft (z : ℂ) : ℂ := conj (Wright (-conj z))
  have hc : IsOpen C :=
    (isOpen_lt Complex.continuous_re.abs continuous_const).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const)
  have hr : IsOpen R :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt Complex.continuous_im.abs continuous_const))
  have hl : IsOpen L :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt Complex.continuous_im.abs continuous_const))
  have hcv (B : ℝ) : Convex ℝ {z : ℂ | |z.re| < B ∧ |z.im| < H} := by
    simp only [abs_lt]
    exact ((convex_Ioo (-B) B).linear_preimage Complex.reLm).inter
      ((convex_Ioo (-H) H).linear_preimage Complex.imLm)
  have htv (a b : ℝ) : Convex ℝ {z : ℂ | a < z.re ∧ z.re < b ∧ |z.im| < H} := by
    simp only [abs_lt]
    rw [show {z : ℂ | a < z.re ∧ z.re < b ∧ -H < z.im ∧ z.im < H} =
      {z | (a < z.re ∧ z.re < b) ∧ -H < z.im ∧ z.im < H} by
        ext z
        exact and_assoc.symm]
    exact ((convex_Ioo a b).linear_preimage Complex.reLm).inter
      ((convex_Ioo (-H) H).linear_preimage Complex.imLm)
  have hp : (64 : ℝ) < min 65 T := lt_min (by norm_num) hT
  have hq : T < T + 1 / 4 := by linarith
  have hFc : AnalyticOnNhd ℂ Fc C := analyticOnNhd_schwarz_reflection hF hFtrace
  have hFcreal (t : ℝ) (ht : |t| < 65) : Fc (t : ℂ) = (f t : ℂ) := by
    simpa only [Fc, Complex.ofReal_im, le_refl, ite_true] using hFtrace t ht
  have hWleft : AnalyticOnNhd ℂ Wleft L := by
    intro z hz
    have hzR : -conj z ∈ R := by
      obtain ⟨hlo, hhi, hy⟩ := hz
      refine ⟨?_, ?_, ?_⟩
      · simpa only [Complex.neg_re, Complex.conj_re, lt_neg] using hhi
      · simpa only [Complex.neg_re, Complex.conj_re, neg_lt] using hlo
      · simpa only [Complex.neg_im, Complex.conj_im, neg_neg] using hy
    apply analyticAt_conj_comp_conj (F := fun w => Wright (-w))
    exact (hRight _ hzR).comp (analyticAt_id.neg)
  have hRreal (t : ℝ) (ht : t ∈ Ioo 64 (min 65 T)) :
      (t : ℂ) ∈ C ∩ R := by
    have ht₀ : 0 < t := (by norm_num : (0 : ℝ) < 64).trans ht.1
    have htB := ht.2.trans_le (min_le_left (65 : ℝ) T)
    have htT := ht.2.trans_le (min_le_right (65 : ℝ) T)
    exact ⟨⟨by simpa only [Complex.ofReal_re, abs_of_pos ht₀] using htB,
      by simpa only [Complex.ofReal_im, abs_zero] using hH⟩,
      ht.1, htT.trans hq, by simpa only [Complex.ofReal_im, abs_zero] using hH⟩
  have hLreal (t : ℝ) (ht : t ∈ Ioo (-(min 65 T)) (-64 : ℝ)) :
      (t : ℂ) ∈ C ∩ L := by
    have hnt : -t ∈ Ioo (64 : ℝ) (min 65 T) :=
      ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
    obtain ⟨⟨hx, hy⟩, _, hu, _⟩ := hRreal (-t) hnt
    simp only [Complex.ofReal_re, abs_neg] at hx hu
    exact ⟨⟨hx, hy⟩, by simpa only [Complex.ofReal_re, neg_lt] using hu, ht.2, hy⟩
  have hCR : EqOn Fc Wright (C ∩ R) :=
    eqOn_of_analyticOnNhd_of_eqOn_real_Ioo
      (((hcv 65).inter (htv 64 (T + 1 / 4))).isPreconnected)
      (hFc.mono inter_subset_left) (hRight.mono inter_subset_right)
      hp hRreal (fun t ht => (hFcreal t (hRreal t ht).1.1).trans
        (hRtrace t ⟨ht.1.le, ht.2.le.trans (min_le_right _ _)⟩).symm)
  have hCL : EqOn Fc Wleft (C ∩ L) := by
    refine eqOn_of_analyticOnNhd_of_eqOn_real_Ioo
      (((hcv 65).inter (htv (-(T + 1 / 4)) (-64))).isPreconnected)
      (hFc.mono inter_subset_left) (hWleft.mono inter_subset_right)
      (neg_lt_neg hp) hLreal ?_
    intro t ht
    have hnt : -t ∈ Icc (64 : ℝ) T :=
      ⟨by linarith only [ht.2], (neg_lt.mp ht.1).le.trans (min_le_right _ _)⟩
    calc
      Fc (t : ℂ) = (f t : ℂ) := hFcreal t (hLreal t ht).1.1
      _ = Wleft (t : ℂ) := by
        dsimp only [Wleft]
        rw [Complex.conj_ofReal, ← Complex.ofReal_neg, hRtrace (-t) hnt,
          Complex.conj_ofReal, heven t]
  obtain ⟨V, hV, hVC, hVR⟩ := exists_analyticOnNhd_union_of_eqOn hc hr hFc hRight hCR
  have hVL : EqOn V Wleft ((C ∪ R) ∩ L) := by
    rintro z ⟨hzC | hzR, hzL⟩
    · exact (hVC hzC).trans (hCL ⟨hzC, hzL⟩)
    · have h₁ : 64 < z.re := hzR.1
      have h₂ : z.re < -64 := hzL.2.1
      linarith only [h₁, h₂]
  obtain ⟨W, hW, hWV, hWL⟩ := exists_analyticOnNhd_union_of_eqOn
    (hc.union hr) hl hV hWleft hVL
  have hWC : EqOn W Fc C := fun _ hz => (hWV (Or.inl hz)).trans (hVC hz)
  have hWR : EqOn W Wright R := fun _ hz => (hWV (Or.inr hz)).trans (hVR hz)
  have hcover : D ⊆ (C ∪ R) ∪ L := by
    intro z hz
    obtain ⟨hx, hy⟩ := hz
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hx
    by_cases hzC : |z.re| < 65
    · exact Or.inl (Or.inl ⟨hzC, hy⟩)
    · rcases le_abs.mp (le_of_not_gt hzC) with hpos | hneg
      · exact Or.inl (Or.inr ⟨by linarith only [hpos], hhi, hy⟩)
      · exact Or.inr ⟨hlo, by linarith only [hneg], hy⟩
  have hWD := hW.mono hcover
  refine ⟨W, hWD, ?_, hWR, hWL, ?_, ?_⟩
  · rintro z ⟨hx, hy, htop⟩
    exact (hWC ⟨hx, by simpa only [abs_of_nonneg hy] using htop⟩).trans (ite_eq_left hy)
  · intro t ht
    have hzero : |(t : ℂ).im| < H := by
      simpa only [Complex.ofReal_im, abs_zero] using hH
    by_cases htC : |t| < 65
    · exact (hWC ⟨htC, hzero⟩).trans (hFcreal t htC)
    rcases le_abs.mp (le_of_not_gt htC) with hpos | hneg
    · have hlo : 64 < t := by linarith only [hpos]
      exact (hWR ⟨hlo, ht.2.trans_lt hq, hzero⟩).trans (hRtrace t ⟨hlo.le, ht.2⟩)
    · have hhi : t < -64 := by linarith only [hneg]
      have hnt : -t ∈ Icc (64 : ℝ) T := ⟨(lt_neg.mp hhi).le, neg_le.mp ht.1⟩
      calc
        W (t : ℂ) = Wleft (t : ℂ) := hWL ⟨(neg_lt_neg hq).trans_le ht.1, hhi, hzero⟩
        _ = (f t : ℂ) := by
          dsimp only [Wleft]
          rw [Complex.conj_ofReal, ← Complex.ofReal_neg, hRtrace (-t) hnt,
            Complex.conj_ofReal, heven t]
  · have hRef : AnalyticOnNhd ℂ (fun z => conj (W (conj z))) D := by
      intro z hz
      apply analyticAt_conj_comp_conj
      exact hWD _ ⟨hz.1, by simpa only [Complex.conj_im, abs_neg] using hz.2⟩
    have hDreal : MapsTo Complex.ofReal (Ioo 0 (1 : ℝ)) D := by
      intro t ht
      refine ⟨?_, by simpa only [Complex.ofReal_im, abs_zero] using hH⟩
      rw [Complex.ofReal_re, abs_of_pos ht.1]
      linarith only [ht.2, hT]
    have heq := eqOn_of_analyticOnNhd_of_eqOn_real_Ioo (hcv (T + 1 / 4)).isPreconnected
      hRef hWD (by norm_num) hDreal (by
        intro t ht
        have htC : (t : ℂ) ∈ C := by
          refine ⟨?_, by simpa only [Complex.ofReal_im, abs_zero] using hH⟩
          rw [Complex.ofReal_re, abs_of_pos ht.1]
          linarith only [ht.2]
        change conj (W (conj (t : ℂ))) = W (t : ℂ)
        rw [Complex.conj_ofReal, hWC htC, hFcreal t htC.1, Complex.conj_ofReal])
    intro z hx hy
    simpa only [Complex.conj_conj] using
      congrArg (fun w : ℂ => conj w) (heq (show z ∈ D from ⟨hx, hy⟩))

end NLW
