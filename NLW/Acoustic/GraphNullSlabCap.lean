module

public import NLW.Acoustic.GraphNullExcursionCap
import all NLW.Acoustic.GraphNullExcursionCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Physical null excursion cap with slab-local comparisons -/

public section

open Set
open scoped InnerProductSpace

namespace NLW

/-- A bounded complete excursion on a unit-speed light line has a numerical
magnitude cap. The upper comparison is used at the initial point. On an oblique
backward excursion only the angular lower bound on the initial slab is needed,
whereas the forward argument uses the radial and core lower bounds. -/
theorem null_excursion_cap_of_line_slab
    {k T a : ℝ → ℝ} {x e : Space} {s σ α L A K δ B D N M : ℝ}
    (hk : Continuous k) (hkbd : BddAbove (range k))
    (hσ : σ = 1 ∨ σ = -1) (he : ‖e‖ = 1)
    (hα : 0 < α) (hα₈ : α ≤ 1 / 8) (hL : 0 < L) (hlam : α * L < 1)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hB : 0 ≤ B) (hD : 1 ≤ D)
    (hN : 0 < N) (hM : 0 < M) (hA : 2 ≤ A) (hK : 1 + A < K)
    (hsmall : α * L * K < 1)
    (hslab : (nullPlaneCoords (α * L) (T s) ‖lightLine x e (T s)‖).2 ≤ A)
    (hclock : ∀ t ∈ connectedComponentIn {t | M < k t} s,
      0 < T t ∧ |a t + Real.log (T t)| ≤ B ∧
      a t = a s - σ * (t - s) ∧
      (T t ≤ T s ↔ σ * (t - s) ≤ 0) ∧ (T s ≤ T t ↔ 0 ≤ σ * (t - s)))
    (hwall : ∀ t ∈ connectedComponentIn {t | M < k t} s,
      -(1 / 8) ≤ (nullPlaneCoords (α * L) (T t) ‖lightLine x e (T t)‖).2)
    (hupper : s ∈ connectedComponentIn {t | M < k t} s →
      let κ := (nullPlaneCoords (α * L) (T s) ‖lightLine x e (T s)‖).2
      let z := lightLineZ x e (T s)
      let w := Real.exp (-δ * a s) * N * T s
      k s ≤ D * (w * (z + L * (1 + max κ 0))))
    (hbackLower : ∀ t ∈ connectedComponentIn {t | M < k t} s,
      let κ₀ := (nullPlaneCoords (α * L) (T s) ‖lightLine x e (T s)‖).2
      let κ := (nullPlaneCoords (α * L) (T t) ‖lightLine x e (T t)‖).2
      L * (1 + max κ₀ 0) ≤ lightLineZ x e (T s) →
      T t ≤ T s → κ ≤ A →
      (Real.exp (-δ * a t) * N * T t) * lightLineZ x e (T t) ≤ D * k t)
    (hradial : ∀ t ∈ connectedComponentIn {t | M < k t} s,
      let κ := (nullPlaneCoords (α * L) (T t) ‖lightLine x e (T t)‖).2
      κ ≤ K →
      (Real.exp (-δ * a t) * N * T t) * (L * (1 + max κ 0)) ≤ D * k t)
    (hcore : ∀ t ∈ connectedComponentIn {t | M < k t} s,
      K < (nullPlaneCoords (α * L) (T t) ‖lightLine x e (T t)‖).2 →
      (Real.exp (-δ * a t) * N * T t) * (L * K) ≤ D * k t) :
    k s ≤ (12 * D ^ 2 * Real.exp (2 * B + 1)) * M := by
  let I := connectedComponentIn {t | M < k t} s
  let κ := fun t ↦ (nullPlaneCoords (α * L) (T t) ‖lightLine x e (T t)‖).2
  let u := fun t ↦ 1 + max (κ t) 0
  let z := fun t ↦ lightLineZ x e (T t)
  let w := fun t ↦ Real.exp (-δ * a t) * N * T t
  let E := Real.exp (2 * B + 1)
  have hE : 1 ≤ E := Real.one_le_exp (by linarith only [hB])
  have hEpos : 0 < E := zero_lt_one.trans_le hE
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hDK : D ≤ D ^ 2 := by nlinarith only [mul_nonneg hDpos.le (sub_nonneg.mpr hD)]
  have hcap : 1 ≤ 12 * D ^ 2 * E := by
    nlinarith only [hDK, hD, mul_le_mul_of_nonneg_left hE (sq_nonneg D)]
  by_contra! hbig
  have hm : M < k s := (le_mul_of_one_le_left hM.le hcap).trans_lt hbig
  have hs : s ∈ I := mem_connectedComponentIn hm
  have hTs := (hclock s hs).1
  have hκK : κ s ≤ K := hslab.trans (by linarith only [hK])
  have hxs := lightLine_ne_zero_of_outer_coordinate (mul_pos hα hL) hsmall hTs hκK
  have hsupper := hupper hs
  have hu (t : ℝ) : 1 ≤ u t := le_add_of_nonneg_right (le_max_right _ _)
  have huK : u s ≤ K := by
    change 1 + max (κ s) 0 ≤ K
    have h : max (κ s) 0 ≤ A := max_le hslab (by linarith only [hA])
    linarith only [h, hK]
  have hw (t : ℝ) (ht : t ∈ I) : 0 < w t :=
    mul_pos (mul_pos (Real.exp_pos _) hN) (hclock t ht).1
  have hbig' : 2 * M < k s := by
    have h12 : 12 ≤ 12 * D ^ 2 * E := by
      nlinarith only [hDK, hD, mul_le_mul_of_nonneg_left hE (sq_nonneg D)]
    exact (show 2 * M ≤ (12 * D ^ 2 * E) * M by nlinarith only [mul_le_mul_of_nonneg_right h12 hM.le, hM]).trans_lt hbig
  by_cases hz : L * u s ≤ z s
  · let H := {t | σ * (t - s) ≤ 0}
    have hH : IsPreconnected H := by
      rcases hσ with rfl | rfl
      · simpa only [H, one_mul, sub_nonpos, Ici, Iic] using (isPreconnected_Iic (a := s))
      · simpa only [H, neg_mul, one_mul, neg_nonpos, sub_nonneg, Ici, Iic] using
          (isPreconnected_Ici (a := s))
    have hback (t : ℝ) (ht : t ∈ H ∩ I) : T s / 2 ≤ T t ∧ 2 * M < k t := by
      obtain ⟨hTt, hct, _, horder, _⟩ := hclock t ht.2
      have hTts := horder.mpr ht.1
      obtain ⟨hκ, hrel⟩ := lightLine_backward_slab_bounds hα hα₈ hL hlam he hTt hTts hxs
        (hwall t ht.2) (hwall s hs) hz
      have hhalf : T s / 2 ≤ T t := by
        nlinarith only [hrel, mul_le_mul_of_nonneg_right hα₈ hTs.le]
      have hxt := lightLine_ne_zero_of_outer_coordinate (mul_pos hα hL) hsmall hTt
        (hκ.trans hκK)
      have hzts : z s ≤ z t := antitoneOn_lightLineZ x e hxt hxs hTts
      have hout := hbackLower t ht.2 hz hTts (hκ.trans hslab)
      have hratio := null_excursion_exp_ratio hTt hTs hhalf hB hδ hδ₁ hct (hclock s hs).2.1
      have hexp : Real.exp (-(2 * B + 1)) = E⁻¹ := Real.exp_neg _
      rw [hexp] at hratio
      have hscale : w s ≤ (2 * E) * w t := by
        have hh : Real.exp (-δ * a s) ≤ E * Real.exp (-δ * a t) := by
          rw [inv_mul_le_iff₀ hEpos] at hratio
          exact hratio
        have hmul := mul_le_mul (mul_le_mul_of_nonneg_right hh hN.le)
          (show T s ≤ 2 * T t by linarith only [hhalf]) hTs.le
          (mul_nonneg (mul_nonneg hEpos.le (Real.exp_pos _).le) hN.le)
        dsimp only [w]
        linarith only [hmul]
      have hzpos : 0 ≤ z s := (lightLineZ_mem_Icc he hxs).1
      have hcomp : k s ≤ (4 * D ^ 2 * E) * k t := calc
        k s ≤ D * (w s * (z s + L * u s)) := hsupper
        _ ≤ D * (w s * (2 * z s)) := by
          gcongr
          linarith only [hz]
        _ ≤ D * (((2 * E) * w t) * (2 * z t)) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hscale (mul_le_mul_of_nonneg_left hzts (by norm_num))
              (mul_nonneg (by norm_num) hzpos)
              (mul_nonneg (mul_nonneg (by norm_num) hEpos.le) (hw t ht.2).le)) hDpos.le
        _ = (4 * D * E) * (w t * z t) := by ring
        _ ≤ (4 * D * E) * (D * k t) :=
          mul_le_mul_of_nonneg_left hout (by positivity)
        _ = _ := by ring
      constructor
      · exact hhalf
      by_contra! hkt
      have := hcomp.trans (mul_le_mul_of_nonneg_left hkt (show 0 ≤ 4 * D ^ 2 * E by positivity))
      nlinarith only [this, hbig, mul_pos (mul_pos (sq_pos_of_pos hDpos) hEpos) hM]
    have hin := null_excursion_halfline hk (by linarith only [hM] : M < 2 * M)
      hH (by simp [H]) hbig' (fun t ht ↦ (hback t ht).2)
    let d := |B - a s - Real.log (T s / 2)| + 1
    let t := s - σ * d
    have hsq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have htval : σ * (t - s) = -d := by
      dsimp only [t]
      linear_combination -d * hsq
    have htH : t ∈ H := by
      change σ * (t - s) ≤ 0
      rw [htval]
      dsimp only [d]
      linarith only [abs_nonneg (B - a s - Real.log (T s / 2))]
    have ht := hin htH
    have hlog := Real.log_le_log (by positivity : 0 < T s / 2) (hback t ⟨htH, ht⟩).1
    have hac := (hclock t ht).2.2.1
    rw [htval] at hac
    have hu := (abs_le.mp (hclock t ht).2.1).2
    dsimp only [d] at hac
    linarith only [hlog, hac, hu, le_abs_self (B - a s - Real.log (T s / 2))]
  · let H := {t | 0 ≤ σ * (t - s)}
    have hH : IsPreconnected H := by
      rcases hσ with rfl | rfl
      · simpa only [H, one_mul, sub_nonneg, Ici, Iic] using (isPreconnected_Ici (a := s))
      · simpa only [H, neg_mul, one_mul, neg_nonneg, sub_nonpos, Ici, Iic] using
          (isPreconnected_Iic (a := s))
    have hfwd (t : ℝ) (ht : t ∈ H ∩ I) :
        2 * M < k t ∧ Real.exp (-δ * a s) * N * L * T t ≤ D * k t := by
      obtain ⟨hTt, _, ha, _, horder⟩ := hclock t ht.2
      have hTst := horder.mpr ht.1
      have heqp : Real.exp (-δ * a s) * N ≤ Real.exp (-δ * a t) * N := by
        apply mul_le_mul_of_nonneg_right _ hN.le
        apply Real.exp_le_exp.mpr
        have hh : 0 ≤ σ * (t - s) := ht.1
        nlinarith only [mul_nonneg hδ hh, congrArg (fun b : ℝ ↦ δ * b) ha]
      have hinit : k s ≤ 2 * D * ((Real.exp (-δ * a s) * N) * (T s * (L * u s))) := by
        have hle : z s + L * u s ≤ 2 * (L * u s) := by linarith only [lt_of_not_ge hz]
        have hh := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hle (hw s hs).le) hDpos.le
        dsimp only [w] at hh hsupper
        linarith only [hsupper, hh]
      have hcompare (Q : ℝ) (hQ : L ≤ Q) (hinitScale : T s * (L * u s) ≤ 3 * (T t * Q))
          (hpoint : w t * Q ≤ D * k t) :
          2 * M < k t ∧ Real.exp (-δ * a s) * N * L * T t ≤ D * k t := by
        have hbase := mul_pos (Real.exp_pos (-δ * a s)) hN
        have hscale := mul_le_mul_of_nonneg_left hinitScale hbase.le
        have htime := mul_le_mul_of_nonneg_right heqp (mul_nonneg hTt.le (hL.le.trans hQ))
        have hsmallTime : Real.exp (-δ * a s) * N * L * T t ≤
            (Real.exp (-δ * a s) * N) * (T t * Q) := by
          have hh := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hQ hTt.le) hbase.le
          linarith only [hh]
        dsimp only [w] at hpoint
        have hmid : (Real.exp (-δ * a s) * N) * (T t * Q) ≤ D * k t := by
          linarith only [htime, hpoint]
        have hcomp : k s ≤ (6 * D ^ 2) * k t := by
          have hmul := mul_le_mul_of_nonneg_left hscale (show 0 ≤ 2 * D by positivity)
          have hmul' := mul_le_mul_of_nonneg_left hmid (show 0 ≤ 6 * D by positivity)
          linarith only [hinit, hmul, hmul']
        constructor
        swap
        · exact hsmallTime.trans hmid
        by_contra! hkt
        have hh := hcomp.trans (mul_le_mul_of_nonneg_left hkt (show 0 ≤ 6 * D ^ 2 by positivity))
        have hh' := mul_le_mul_of_nonneg_left hE (show 0 ≤ 12 * D ^ 2 * M by positivity)
        nlinarith only [hh, hh', hbig]
      by_cases htK : κ t ≤ K
      · apply hcompare (L * u t) (le_mul_of_one_le_right hL.le (hu t)) _
          (hradial t ht.2 htK)
        have hrad := lightLine_forward_radial_scale (mul_pos hα hL) hlam he hTs hTst (hwall t ht.2)
        change T s * u s ≤ 3 * (T t * u t) at hrad
        have hh := mul_le_mul_of_nonneg_left hrad hL.le
        linarith only [hh]
      · apply hcompare (L * K) (le_mul_of_one_le_right hL.le ((hu s).trans huK)) _
          (hcore t ht.2 (lt_of_not_ge htK))
        have hh := mul_le_mul hTst (mul_le_mul_of_nonneg_left huK hL.le)
          (mul_nonneg hL.le ((by norm_num : (0:ℝ) ≤ 1).trans (hu s))) hTt.le
        exact hh.trans (le_mul_of_one_le_left
          (mul_nonneg hTt.le (mul_nonneg hL.le ((by norm_num : (0 : ℝ) ≤ 1).trans ((hu s).trans huK))))
          (by norm_num))
    have hin := null_excursion_halfline hk (by linarith only [hM] : M < 2 * M)
      hH (by simp [H]) hbig' (fun t ht ↦ (hfwd t ht).1)
    obtain ⟨kBound, hkBound⟩ := hkbd
    let TBound := (D * kBound) / (Real.exp (-δ * a s) * N * L)
    have hden : 0 < Real.exp (-δ * a s) * N * L := mul_pos (mul_pos (Real.exp_pos _) hN) hL
    have hTb (t : ℝ) (ht : t ∈ H) : T t ≤ TBound :=
      (le_div_iff₀ hden).mpr (by
        rw [mul_comm]
        exact (hfwd t ⟨ht, hin ht⟩).2.trans
          (mul_le_mul_of_nonneg_left (hkBound ⟨t, rfl⟩) hDpos.le))
    have hsH : s ∈ H := by simp [H]
    have hTbpos := hTs.trans_le (hTb s hsH)
    let d := |B + a s + Real.log TBound| + 1
    let t := s + σ * d
    have hsq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have htval : σ * (t - s) = d := by
      dsimp only [t]
      linear_combination d * hsq
    have htH : t ∈ H := by
      change 0 ≤ σ * (t - s)
      rw [htval]
      dsimp only [d]
      linarith only [abs_nonneg (B + a s + Real.log TBound)]
    have ht := hin htH
    have hlog := Real.log_le_log (hclock t ht).1 (hTb t htH)
    have hac := (hclock t ht).2.2.1
    rw [htval] at hac
    have hl := (abs_le.mp (hclock t ht).2.1).1
    dsimp only [d] at hac
    linarith only [hlog, hac, hl, le_abs_self (B + a s + Real.log TBound)]


/-- The physical-arc slab cap with comparisons in the direction of the initial
covector. The arc restrictions preserve position, phase, time derivative and
gradient on each compact subarc. The upper comparison is at the initial point,
the angular lower comparison is on the oblique backward leg in the slab, and
the radial lower comparison extends through `K`. -/
theorem graph_null_excursion_cap_of_physical_arcs_slab
    {k T b : ℝ → ℝ} {x g : ℝ → Space} {phase : ℝ × Space → ℝ}
    {s σ α L A K δ B D M c C : ℝ} {ξ : ℝ × Space}
    (hk : Continuous k) (hkbd : BddAbove (range k)) (hT : Continuous T)
    (hσ : σ = 1 ∨ σ = -1)
    (hα : 0 < α) (hα₈ : α ≤ 1 / 8) (hL : 0 < L) (hlam : α * L < 1)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hB : 0 ≤ B) (hD : 1 ≤ D)
    (hM : 0 < M) (hc : 0 < c) (hA : 2 ≤ A) (hK : 1 + A < K)
    (hsmall : α * L * K < 1)
    (hslab : (nullPlaneCoords (α * L) (T s) ‖x s‖).2 ≤ A)
    (hArc : ∀ t ∈ connectedComponentIn {t | M < k t} s, s ≠ t →
      ∃ p : HighPhysicalNullArc k s t σ δ c C, p.covector s = ξ ∧
        ∀ u ∈ uIcc s t,
          p.position u = (-T u, x u) ∧ p.phase u = phase (-T u, x u) ∧
          p.timeDerivative u = b u ∧ p.gradient u = g u)
    (hjet : ∀ t ∈ connectedComponentIn {t | M < k t} s,
      ∃ F : (ℝ × Space) →L[ℝ] ℝ, HasFDerivAt phase F (-T t, x t) ∧
        ∀ e : Space, F (-1, e) = -b t + ⟪g t, e⟫_ℝ)
    (hwall : ∀ t ∈ connectedComponentIn {t | M < k t} s,
      -(1 / 8) ≤ (nullPlaneCoords (α * L) (T t) ‖x t‖).2)
    (hclock : ∀ t ∈ connectedComponentIn {t | M < k t} s,
      |phase (-T t, x t) + Real.log (T t)| ≤ B)
    (hupper : s ∈ connectedComponentIn {t | M < k t} s →
      let e := ξ.1⁻¹ • ξ.2
      let κ := (nullPlaneCoords (α * L) (T s) ‖x s‖).2
      highLightQuotient (b s) e (g s) ≤
        D * (T s * (1 - ⟪e, radialDirection (x s)⟫_ℝ + L * (1 + max κ 0))))
    (hbackLower : ∀ t ∈ connectedComponentIn {t | M < k t} s,
      let e := ξ.1⁻¹ • ξ.2
      let κ₀ := (nullPlaneCoords (α * L) (T s) ‖x s‖).2
      let κ := (nullPlaneCoords (α * L) (T t) ‖x t‖).2
      L * (1 + max κ₀ 0) ≤ 1 - ⟪e, radialDirection (x s)⟫_ℝ →
      T t ≤ T s → κ ≤ A →
      T t * (1 - ⟪e, radialDirection (x t)⟫_ℝ) ≤
        D * highLightQuotient (b t) e (g t))
    (hradial : ∀ t ∈ connectedComponentIn {t | M < k t} s,
      let κ := (nullPlaneCoords (α * L) (T t) ‖x t‖).2
      κ ≤ K →
      T t * (L * (1 + max κ 0)) ≤ D * highLightQuotient (b t) (ξ.1⁻¹ • ξ.2) (g t))
    (hcore : ∀ t ∈ connectedComponentIn {t | M < k t} s,
      K < (nullPlaneCoords (α * L) (T t) ‖x t‖).2 →
      b t + ‖g t‖ ≤ D / (T t * L * K)) :
    k s ≤ (12 * D ^ 2 * Real.exp (2 * B + 1)) * M := by
  let I := connectedComponentIn {t | M < k t} s
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  by_cases hm : M < k s
  · have hs : s ∈ I := mem_connectedComponentIn hm
    have hI : IsOpen I := (isOpen_lt continuous_const hk).connectedComponentIn
    obtain ⟨x₀, e, he, hN, hline⟩ :=
      null_excursion_component_line hI hs hc hk hArc
    let a := fun t ↦ phase (-t, lightLine x₀ e t)
    have hform (t : ℝ) (ht : t ∈ I) : a (T t) = phase (-T t, x t) := by
      dsimp only [a]
      rw [← (hline t ht).2.1]
    have ha (t : ℝ) (ht : t ∈ I) : a (T t) = a (T s) - σ * (t - s) := by
      rw [hform t ht, hform s hs]
      exact (hline t ht).2.2.1
    have heq : ξ.1⁻¹ • ξ.2 = e := by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI s hs
      let t := s + ε / 2
      have hst : s < t := by
        dsimp only [t]
        linarith only [hε]
      have ht : t ∈ I := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst.le)]
        dsimp only [t]
        linarith only [hε])
      have hTne : T t ≠ T s := by
        intro h
        have hh := ha t ht
        rw [h] at hh
        rcases hσ with hsign | hsign <;> rw [hsign] at hh <;> linarith only [hh, hst]
      obtain ⟨p, hp, htrace⟩ := hArc t ht hst.ne
      obtain ⟨y, d, _, _, hd, hpLine⟩ := p.line_data hst.ne hc hk.continuousOn
      rw [hp] at hd
      have hpos (u : ℝ) (hu : u ∈ uIcc s t) (huI : u ∈ I) :
          lightLine x₀ e (T u) = lightLine y d (T u) := by
        rw [← (hline u huI).2.1]
        have hh := (hpLine u hu).2.1
        rw [(htrace u hu).1, Prod.fst, Prod.snd, neg_neg] at hh
        exact hh
      have hh := congrArg₂ (· - ·) (hpos t right_mem_uIcc ht) (hpos s left_mem_uIcc hs)
      simp only [lightLine, add_sub_add_left_eq_sub, ← sub_smul] at hh
      have hed : e = d := (smul_right_inj (sub_ne_zero.mpr hTne)).mp hh
      rw [hd, smul_smul, inv_mul_cancel₀ (abs_pos.mp hN), one_smul, hed]
    have hder (r : ℝ) (hr : r ∈ T '' I) : ∃ d < 0, HasDerivAt a d r := by
      obtain ⟨t, ht, rfl⟩ := hr
      obtain ⟨F, hF, hFe⟩ := hjet t ht
      rw [(hline t ht).2.1] at hF
      exact hasDerivAt_phase_on_lightLine hF (hFe e) he (hline t ht).2.2.2.1
    have horder := null_excursion_clock_order isPreconnected_connectedComponentIn hs
      hT.continuousOn ha hder
    apply null_excursion_cap_of_line_slab hk hkbd hσ he hα hα₈ hL hlam hδ hδ₁ hB hD hN hM hA hK
      hsmall (by rwa [← (hline s hs).2.1]) (a := a ∘ T)
    · intro t ht
      have hbound : |a (T t) + Real.log (T t)| ≤ B := hform t ht ▸ hclock t ht
      exact ⟨(hline t ht).1, hbound, ha t ht, horder t ht⟩
    · intro t ht
      rw [← (hline t ht).2.1]
      exact hwall t ht
    · intro _
      have hu := hupper hs
      dsimp only at hu
      rw [heq, (hline s hs).2.1] at hu
      simp only [Function.comp_apply, hform s hs, (hline s hs).2.2.2.2,
        highLightMagnitude, lightLineZ]
      have hh := mul_le_mul_of_nonneg_left hu
        (mul_nonneg (Real.exp_pos (-δ * phase (-T s, x s))).le hN.le)
      linarith only [hh]
    · intro t ht
      simp only [← (hline s hs).2.1, ← (hline t ht).2.1, lightLineZ,
        Function.comp_apply, hform t ht]
      intro hOblique hTime hκ
      have hl := hbackLower t ht
      dsimp only at hl
      rw [heq] at hl
      have hh := mul_le_mul_of_nonneg_left (hl hOblique hTime hκ)
        (mul_nonneg (Real.exp_pos (-δ * phase (-T t, x t))).le hN.le)
      rw [(hline t ht).2.2.2.2, highLightMagnitude]
      linarith only [hh]
    · intro t ht
      simp only [← (hline t ht).2.1, Function.comp_apply, hform t ht]
      intro hκ
      have hl := hradial t ht hκ
      rw [heq] at hl
      have hh := mul_le_mul_of_nonneg_left hl
        (mul_nonneg (Real.exp_pos (-δ * phase (-T t, x t))).le hN.le)
      rw [(hline t ht).2.2.2.2, highLightMagnitude]
      linarith only [hh]
    · intro t ht
      simp only [Function.comp_apply, ← (hline t ht).2.1, hform t ht]
      intro hκ
      rw [(hline t ht).2.2.2.2]
      have hKpos : 0 < K := by linarith only [hK, hA]
      have hh := core_light_magnitude_lower (δ := δ) (a := phase (-T t, x t))
        (hline t ht).1 hL hKpos hDpos hN he (hline t ht).2.2.2.1 (hcore t ht hκ)
      have ht := mul_le_mul_of_nonneg_left hh hDpos.le
      have hnum : D * (Real.exp (-δ * phase (-T t, x t)) * |ξ.1| * (T t * L * K / D)) =
          (Real.exp (-δ * phase (-T t, x t)) * |ξ.1| * T t) * (L * K) := by
        rw [← mul_assoc, mul_comm D, mul_assoc, mul_div_cancel₀ _ hDpos.ne']
        ring
      rwa [hnum] at ht
  · apply (le_of_not_gt hm).trans
    apply le_mul_of_one_le_left hM.le
    have hE := Real.one_le_exp (show 0 ≤ 2 * B + 1 by linarith only [hB])
    have hDsq : 1 ≤ D ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hD) (add_nonneg hDpos.le zero_le_one), hD]
    nlinarith only [mul_le_mul_of_nonneg_left hE (sq_nonneg D), hDsq]

end NLW

end
