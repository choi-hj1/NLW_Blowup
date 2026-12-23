module

public import NLW.Oscillator.CompactBox
public import NLW.Oscillator.PolePair

import NLW.Oscillator.PoleOverlap
import NLW.Oscillator.TailRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The compact and pole branches of the complex pulse potential -/

public section

open Filter Metric Set
open scoped Topology

namespace NLW

private theorem exists_pole_branch_norm_sub_affine_le :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ {ρ R s : ℝ}, ρ ≤ r → ρ ≤ R → s ∈ Icc (0 : ℝ) (1 / 16) →
        ∀ {g q : ℂ → ℂ},
          Tendsto g (𝓝[{z : ℂ | z.im < 0 ∧ ‖z‖ < R}] 0)
            (𝓝 ((Real.pi / 2 : ℂ) * Complex.I)) →
          (∀ z : ℂ, z.im < 0 → ‖z‖ < R →
            Complex.cosh (g z) = q z ∧ HasDerivAt g ((q z) ^ (2 * (s : ℂ))) z ∧
            ‖q z‖ ≤ 2 * ‖z‖ ∧ poleH s (q z) = polePower s (Complex.I * z)) →
          ∀ {z : ℂ}, z.im < 0 → ‖z‖ < ρ →
            ‖g z - ((Real.pi / 2 : ℂ) * Complex.I + z)‖ ≤ C * s := by
  obtain ⟨r, C, hr, _, hC, hbound⟩ := exists_pole_preimage_overlap_bound
  refine ⟨r / 2, C, half_pos hr, hC, ?_⟩
  intro ρ R s hρr hρR hs g q hlim hdata z hz hzρ
  have hρ : 2 * ρ ≤ r := by linarith only [hρr]
  let rot (w : ℂ) := -Complex.I * w
  let H := {w : ℂ | 0 < w.re ∧ ‖w‖ < 2 * ρ / 2}
  have hradius : 2 * ρ / 2 = ρ := by ring
  have hnorm (w : ℂ) : ‖rot w‖ = ‖w‖ := by
    simp only [rot, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have him (w : ℂ) : (rot w).im = -w.re := by
    simp only [rot, Complex.mul_im, Complex.neg_im, Complex.neg_re, Complex.I_re,
      Complex.I_im, neg_zero, zero_mul, zero_add, neg_one_mul]
  have hI (w : ℂ) : Complex.I * rot w = w := by
    simp only [rot, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  have hrot (w : ℂ) : HasDerivAt rot (-Complex.I) w := by
    simpa only [rot, id_eq, mul_one] using (hasDerivAt_id w).const_mul (-Complex.I)
  have hmap : Tendsto rot (𝓝[H] 0) (𝓝[{z : ℂ | z.im < 0 ∧ ‖z‖ < R}] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within rot
    · simpa only [rot, mul_zero] using
        (hrot 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := H) (a := (0 : ℂ)))
    · exact eventually_mem_nhdsWithin.mono fun w hw => by
        change 0 < w.re ∧ ‖w‖ < 2 * ρ / 2 at hw
        exact ⟨by rw [him]; exact neg_lt_zero.mpr hw.1,
          (hnorm w).trans_lt ((hradius ▸ hw.2).trans_le hρR)⟩
  have hbranch (w : ℂ) (hw : 0 < w.re) (hwr : ‖w‖ < 2 * ρ / 2) :
      Complex.cosh ((g ∘ rot) w) = (q ∘ rot) w ∧
      HasDerivAt (g ∘ rot) (-Complex.I * ((q ∘ rot) w) ^ (2 * (s : ℂ))) w ∧
      ‖(q ∘ rot) w‖ ≤ 2 * ‖w‖ ∧ poleH s ((q ∘ rot) w) = polePower s w := by
    obtain ⟨hc, hd, hn, hp⟩ := hdata (rot w) (by rw [him]; exact neg_lt_zero.mpr hw)
      ((hnorm w).trans_lt ((hradius ▸ hwr).trans_le hρR))
    refine ⟨hc, (hd.comp w (hrot w)).congr_deriv (mul_comm _ _), ?_, ?_⟩
    · simpa only [Function.comp_apply, hnorm] using hn
    · simpa only [Function.comp_apply, hI] using hp
  have hw : 0 < (Complex.I * z).re := by
    simpa only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] using
      neg_pos.mpr hz
  have hwr : ‖Complex.I * z‖ < 2 * ρ / 2 := by
    simpa only [norm_mul, Complex.norm_I, one_mul, hradius] using hzρ
  have hrotI : rot (Complex.I * z) = z := by
    simp only [rot, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have ha : (Real.pi / 2 : ℂ) * Complex.I - Complex.I * (Complex.I * z) =
      (Real.pi / 2 : ℂ) * Complex.I + z := by
    rw [← mul_assoc Complex.I Complex.I z, Complex.I_mul_I, neg_one_mul, sub_neg_eq_add]
  simpa only [Function.comp_apply, hrotI, ha] using
    (hbound hρ hs (hlim.comp hmap) hbranch (Complex.I * z) hw hwr).2

private theorem analyticOnNhd_of_eqOn_open {U : Set ℂ} {f g : ℂ → ℂ}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (heq : EqOn f g U) :
    AnalyticOnNhd ℂ g U := by
  intro z hz
  exact (hf z hz).congr (Filter.mem_of_superset (hU.mem_nhds hz) heq)

/-- A common small parameter range supports a single inverse and potential from the
real axis up to the upper pole in the central strip. The compact estimate compares
at equal depths below the two poles. On the lower half of the pole disk the
potential has an exact double-pole term and an analytic bounded remainder with
logarithmically weighted parameter variation. At odd oscillator exponents the
real trace is the actual truncated scaled potential. -/
theorem exists_analyticOnNhd_complexPulsePotential_joined :
    ∃ ρ C ε : ℝ, 0 < ρ ∧ ρ ≤ 1 / 8 ∧ 0 < C ∧ 0 < ε ∧ ε ≤ 1 / 16 ∧
      let S := ↥(Icc (0 : ℝ) ε)
      let D := {z : ℂ | z.im < 0 ∧ ‖z‖ < ρ}
      ∃ g W E : S → ℂ → ℂ,
        (∀ s : S,
          let a := Complex.I * (stripWidth s : ℂ)
          let V := {T : ℂ | |T.re| ≤ 65 ∧ 0 ≤ T.im ∧ T.im < stripWidth s}
          AnalyticOnNhd ℂ (g s) V ∧ AnalyticOnNhd ℂ (W s) V ∧
          W s = complexPulseProfilePotential s ∘ g s ∧
          (∀ T ∈ V, g s T ∈ slitPulseStrip ∧ complexPulseMap s (g s T) = T) ∧
          (∀ T : ℂ, |T.re| ≤ 65 → T.im ∈ Icc 0 (stripWidth s) →
            ρ / 4 ≤ ‖T - a‖ →
            let Z := T - ((stripWidth s - Real.pi / 2 : ℝ) : ℂ) * Complex.I
            ‖g s T - Z‖ ≤ C * s ∧ ‖W s T - 2 / Complex.cosh Z ^ 2‖ ≤ C * s) ∧
          Tendsto (fun z => g s (a + z)) (𝓝[D] 0)
            (𝓝 ((Real.pi / 2 : ℂ) * Complex.I)) ∧
          AnalyticOnNhd ℂ (E s) D ∧
          (∀ z ∈ D, W s (a + z) = -(stripPoleCoefficient s : ℂ) / z ^ 2 + E s z ∧
            ‖E s z‖ ≤ C) ∧
          (∀ t : ℝ, |t| ≤ 65 → ∃ x : ℝ, pulseMap s x = t ∧ g s t = (x : ℂ)) ∧
          (∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}, Odd p → 1 < p → 0 < η →
            pulseExponent p = s →
            η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1) →
            (∀ t, HasDerivAt P (v t) t) → (∀ t, HasDerivAt v (-(P t ^ p)) t) →
            0 < P 0 → v 0 = 0 →
            IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi) →
            ∀ t : ℝ, |t| ≤ 65 → W s (t : ℂ) = (truncatedScaledPotential p P η t : ℂ))) ∧
        (∀ h₀ : (0 : ℝ) ∈ Icc 0 ε, ∀ z ∈ D,
          W ⟨0, h₀⟩ (Complex.I * (stripWidth 0 : ℂ) + z) =
            2 / Complex.cosh (Complex.I * (stripWidth 0 : ℂ) + z) ^ 2) ∧
        ∀ (s t : S), ∀ z ∈ D,
          ‖E s z - E t z‖ ≤ C * |(s : ℝ) - (t : ℝ)| * (1 + |Real.log ‖z‖|) := by
  obtain ⟨R, A, _, hR, hRmax, hA, _, gP, qP, WP, EP, hpole, hzero, hvar⟩ :=
    exists_analyticOnNhd_pulse_pole_pair
  obtain ⟨rP, B, hrP, hB, hoverlap⟩ := exists_pole_branch_norm_sub_affine_le
  let ρ := min (R / 2) rP
  have hρ : 0 < ρ := lt_min (half_pos hR) hrP
  have hρR : ρ ≤ R := (min_le_left _ _).trans (half_le_self hR.le)
  have hρmax := hρR.trans hRmax
  obtain ⟨U, r, K, ε₀, hU, hbox, _, hr, _, hε₀, hcompact⟩ :=
    exists_analyticOnNhd_complexPulsePotential_compactPulseBox hρ hρmax
  let ε := min ε₀ (min (1 / 16) (r / (B + 6)))
  have hden : 0 < B + 6 := by linarith only [hB]
  have hε : 0 < ε := lt_min hε₀ (lt_min (by norm_num) (div_pos hr hden))
  have hεmax : ε ≤ 1 / 16 := (min_le_right _ _).trans (min_le_left _ _)
  let S := ↥(Icc (0 : ℝ) ε)
  let i (s : S) : ↥(Icc (0 : ℝ) (1 / 16)) := ⟨s, s.2.1, s.2.2.trans hεmax⟩
  let D := {z : ℂ | z.im < 0 ∧ ‖z‖ < ρ}
  have hsmallD : D ⊆ {z : ℂ | z.im < 0 ∧ ‖z‖ < R} :=
    fun _ hz => ⟨hz.1, hz.2.trans_le hρR⟩
  let a (s : S) := Complex.I * (stripWidth s : ℂ)
  let Q (s : S) := {T : ℂ | T - a s ∈ D}
  let F (s : S) (T : ℂ) := gP (i s) (T - a s)
  classical
  choose gC WC hC using fun s : S => hcompact s ⟨s.2.1, s.2.2.trans (min_le_left _ _)⟩
  let g (s : S) (T : ℂ) := if T ∈ U then gC s T else F s T
  let W (s : S) := complexPulseProfilePotential s ∘ g s
  let C := max A K
  have hCpos : 0 < C := hA.trans_le (le_max_left _ _)
  have hgU (s : S) : EqOn (gC s) (g s) U := by
    intro T hT
    dsimp only [g]
    rw [ite_eq_left hT]
  have hWU (s : S) : EqOn (WC s) (W s) U := by
    intro T hT
    rw [(hC s).2.2.1]
    exact congrArg (complexPulseProfilePotential s) (hgU s hT)
  have hQopen (s : S) : IsOpen (Q s) :=
    (isOpen_lt (Complex.continuous_im.comp (continuous_id.sub continuous_const))
      continuous_const).inter
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
  have hpoleRoot (s : S) (T : ℂ) (hT : T ∈ Q s) :
      F s T ∈ slitPulseStrip ∧ complexPulseMap s (F s T) = T := by
    obtain ⟨hs, hm, _⟩ := (hpole (i s)).2.2.2.2.2 _ (hsmallD hT)
    exact ⟨hs, hm.trans (add_sub_cancel _ _)⟩
  -- The overlap contains the full lower annulus with radii ρ / 4 and ρ.
  -- The uniqueness estimate also applies at the inner comparison boundary.
  have hmatch (s : S) (T : ℂ) (hT : T ∈ Q s) (hTU : T ∈ U) : F s T = gC s T := by
    have hp := hoverlap (min_le_right (R / 2) rP) hρR (i s).2
      (hpole (i s)).2.2.2.2.1 (fun z hz hzr => by
        obtain ⟨_, _, hc, _, hd, _, _, hn, _, _, hH, _⟩ := (hpole (i s)).2.2.2.2.2 z ⟨hz, hzr⟩
        exact ⟨hc, hd, hn, hH⟩) hT.1 hT.2
    have ha : (Real.pi / 2 : ℂ) * Complex.I + (T - a s) =
        T - ((stripWidth s - Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat]
      dsimp only [a]
      ring
    change ‖F s T - _‖ ≤ B * (s : ℝ) at hp
    rw [ha] at hp
    obtain ⟨hΔ₀, hΔ₁, _⟩ := stripWidth_tail_bounds s.2.1 (i s).2.2
    let d := ((stripWidth s - Real.pi / 2 : ℝ) : ℂ) * Complex.I
    have hd : ‖d‖ ≤ 6 * (s : ℝ) := by
      simpa only [d, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hΔ₀] using hΔ₁
    have hs : (s : ℝ) * (B + 6) ≤ r := (le_div_iff₀ hden).mp
      (s.2.2.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hfball : F s T ∈ closedBall T r := by
      rw [mem_closedBall, dist_eq_norm]
      calc
        ‖F s T - T‖ ≤ ‖F s T - (T - d)‖ + ‖d‖ := by
          have he : F s T - (T - d) - d = F s T - T := by ring
          rw [← he]
          exact norm_sub_le _ _
        _ ≤ B * (s : ℝ) + 6 * (s : ℝ) := add_le_add hp hd
        _ ≤ r := by linarith only [hs]
    exact (hC s).2.2.2.1 T hTU |>.2.2.2 _ hfball (hpoleRoot s T hT).2
  have hgQ (s : S) : EqOn (F s) (g s) (Q s) := by
    intro T hT
    by_cases hTU : T ∈ U
    · exact (hmatch s T hT hTU).trans (hgU s hTU)
    · exact (ite_eq_right hTU).symm
  have hWQ (s : S) : EqOn (WP (i s)) (W s) (Q s) := by
    intro T hT
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, he, _⟩ :=
      (hpole (i s)).2.2.2.2.2 _ (hsmallD hT)
    change WP (i s) (a s + (T - a s)) = complexPulseProfilePotential s (F s T) at he
    rw [add_sub_cancel, hgQ s hT] at he
    exact he
  have hgAnalytic (s : S) : AnalyticOnNhd ℂ (g s) (U ∪ Q s) := by
    intro T hT
    rcases hT with hT | hT
    · exact analyticOnNhd_of_eqOn_open hU (hC s).1 (hgU s) T hT
    · apply analyticOnNhd_of_eqOn_open (hQopen s) _ (hgQ s) T hT
      intro z hz
      exact ((hpole (i s)).1 _ (hsmallD hz)).comp
        (f := fun y : ℂ => y - a s) (analyticAt_id.sub analyticAt_const)
  have hWAnalytic (s : S) : AnalyticOnNhd ℂ (W s) (U ∪ Q s) := by
    intro T hT
    rcases hT with hT | hT
    · exact analyticOnNhd_of_eqOn_open hU (hC s).2.1 (hWU s) T hT
    · exact analyticOnNhd_of_eqOn_open (hQopen s)
        (fun z hz => (hpole (i s)).2.2.1 z (hsmallD hz)) (hWQ s) T hT
  have hshift (s : S) (T : ℂ) (hx : |T.re| ≤ 65) (hy : T.im ∈ Icc 0 (stripWidth s))
      (hT : ρ / 4 ≤ ‖T - a s‖) :=
    (hC s).2.2.2.2.1 T hx hy (by simpa only [a, mul_comm Complex.I] using hT)
  have hcover (s : S) : {T : ℂ | |T.re| ≤ 65 ∧ 0 ≤ T.im ∧ T.im < stripWidth s} ⊆
      U ∪ Q s := by
    intro T hT
    by_cases hd : ρ / 4 ≤ ‖T - a s‖
    · exact Or.inl (hshift s T hT.1 ⟨hT.2.1, hT.2.2.le⟩ hd).1
    · refine Or.inr ⟨?_, (lt_of_not_ge hd).trans (by linarith only [hρ])⟩
      simpa only [a, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, sub_neg_eq_add, sub_lt_zero]
        using hT.2.2
  have htranslated (s : S) (z : ℂ) (hz : z ∈ D) : a s + z ∈ Q s := by
    change a s + z - a s ∈ D
    rwa [add_sub_cancel_left]
  refine ⟨ρ, C, ε, hρ, hρmax, hCpos, hε, hεmax, g, W, fun s => EP (i s), ?_, ?_, ?_⟩
  · intro s
    refine ⟨(hgAnalytic s).mono (hcover s), (hWAnalytic s).mono (hcover s), rfl, ?_,
      ?_, ?_, (hpole (i s)).2.2.2.1.mono hsmallD, ?_, ?_, ?_⟩
    · intro T hT
      rcases hcover s hT with hTU | hTQ
      · rw [← hgU s hTU]
        exact ⟨((hC s).2.2.2.1 T hTU).2.1, ((hC s).2.2.2.1 T hTU).2.2.1⟩
      · rw [← hgQ s hTQ]
        exact hpoleRoot s T hTQ
    · intro T hx hy hdist
      obtain ⟨hTU, hg', hW'⟩ := hshift s T hx hy hdist
      rw [← hgU s hTU, ← hWU s hTU]
      exact ⟨hg'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) s.2.1),
        hW'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) s.2.1)⟩
    · apply Tendsto.congr' _ ((hpole (i s)).2.2.2.2.1.mono_left
        (nhdsWithin_mono 0 hsmallD))
      filter_upwards [eventually_mem_nhdsWithin (s := D) (a := (0 : ℂ))] with z hz
      have he := hgQ s (htranslated s z hz)
      simpa only [F, add_sub_cancel_left] using he
    · intro z hz
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hexp, _, hE⟩ :=
        (hpole (i s)).2.2.2.2.2 z (hsmallD hz)
      exact ⟨(hWQ s (htranslated s z hz)).symm.trans hexp,
        hE.trans (le_max_left _ _)⟩
    · intro t ht
      obtain ⟨x, hx, hgx⟩ := (hC s).2.2.2.2.2.1 t ht
      exact ⟨x, hx, (hgU s (hbox (ofReal_mem_compactPulseBox hρmax ht))).symm.trans hgx⟩
    · intro p P v η hp hp₁ hη hparam hscale hP hv hP₀ hv₀ hleast t ht
      rw [← hWU s (hbox (ofReal_mem_compactPulseBox hρmax ht))]
      exact (hC s).2.2.2.2.2.2 hp hp₁ hη hparam hscale hP hv hP₀ hv₀ hleast t ht
  · intro h₀ z hz
    rw [← hWQ ⟨0, h₀⟩ (htranslated ⟨0, h₀⟩ z hz)]
    apply hzero
    rw [add_sub_cancel_left]
    exact hsmallD hz
  · intro s t z hz
    exact (hvar (i s) (i t) z (hsmallD hz)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
        (add_nonneg zero_le_one (abs_nonneg _)))

/-- The joined potential of a normalized odd-power oscillator has the translated
compact comparison and the exact pole expansion. Its regular remainder and the
one for the limiting sech-squared potential are uniformly bounded on the same
lower half-disk, with an order-parameter difference weighted by the logarithm. -/
theorem exists_analyticOnNhd_truncatedScaledPotential_joined :
    ∃ ρ C ε : ℝ, 0 < ρ ∧ ρ ≤ 1 / 8 ∧ 0 < C ∧ 0 < ε ∧
      ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}, Odd p → 1 < p →
        pulseExponent p ≤ ε → 0 < η →
        η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1) →
        (∀ t, HasDerivAt P (v t) t) → (∀ t, HasDerivAt v (-(P t ^ p)) t) →
        0 < P 0 → v 0 = 0 →
        IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi) →
        let s := pulseExponent p
        let a := Complex.I * (stripWidth s : ℂ)
        let a₀ := Complex.I * (Real.pi / 2 : ℂ)
        let D := {z : ℂ | z.im < 0 ∧ ‖z‖ < ρ}
        ∃ W E E₀ : ℂ → ℂ,
          AnalyticOnNhd ℂ W {T : ℂ | |T.re| ≤ 65 ∧ 0 ≤ T.im ∧ T.im < stripWidth s} ∧
          (∀ t : ℝ, |t| ≤ 65 → W t = (truncatedScaledPotential p P η t : ℂ)) ∧
          (∀ T : ℂ, |T.re| ≤ 65 → T.im ∈ Icc 0 (stripWidth s) →
            ρ / 4 ≤ ‖T - a‖ →
            ‖W T - 2 / Complex.cosh (T - (a - a₀)) ^ 2‖ ≤ C * s) ∧
          AnalyticOnNhd ℂ E D ∧ AnalyticOnNhd ℂ E₀ D ∧
          ∀ z ∈ D,
            W (a + z) = -(stripPoleCoefficient s : ℂ) / z ^ 2 + E z ∧
            2 / Complex.cosh (a₀ + z) ^ 2 = -(2 : ℂ) / z ^ 2 + E₀ z ∧
            ‖E z‖ ≤ C ∧ ‖E₀ z‖ ≤ C ∧
            ‖E z - E₀ z‖ ≤ C * s * (1 + |Real.log ‖z‖|) := by
  obtain ⟨ρ, C, ε, hρ, hρ₈, hC, hε, _, _, W, E, h, hzero, hvar⟩ :=
    exists_analyticOnNhd_complexPulsePotential_joined
  refine ⟨ρ, C, ε, hρ, hρ₈, hC, hε, ?_⟩
  intro p P v η hp hp₁ hsmall hη hscale hP hv hP₀ hv₀ hleast
  dsimp only
  have hs : 0 ≤ pulseExponent p := by
    rw [pulseExponent]
    exact div_nonneg zero_le_one (add_nonneg (Nat.cast_nonneg p) zero_le_one)
  let s : ↥(Icc (0 : ℝ) ε) := ⟨pulseExponent p, hs, hsmall⟩
  let s₀ : ↥(Icc (0 : ℝ) ε) := ⟨0, le_rfl, hε.le⟩
  obtain ⟨_, hW, _, _, hdiff, _, hE, hexp, _, hreal⟩ := h s
  obtain ⟨_, _, _, _, _, _, hE₀, hexp₀, _⟩ := h s₀
  refine ⟨W s, E s, E s₀, hW, hreal hp hp₁ hη rfl hscale hP hv hP₀ hv₀ hleast,
    ?_, hE, hE₀, ?_⟩
  · intro T hx hy hd
    have ha : Complex.I * (stripWidth (pulseExponent p) : ℂ) -
        Complex.I * (Real.pi / 2 : ℂ) =
        ((stripWidth (pulseExponent p) - Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat]
      ring
    rw [ha]
    exact (hdiff T hx hy hd).2
  · intro z hz
    obtain ⟨hex, hnorm⟩ := hexp z hz
    obtain ⟨hex₀, hnorm₀⟩ := hexp₀ z hz
    have hzero' := hzero s₀.2 z hz
    have hex₀' := hzero'.symm.trans hex₀
    change 2 / Complex.cosh (Complex.I * (stripWidth 0 : ℂ) + z) ^ 2 =
      -(stripPoleCoefficient 0 : ℂ) / z ^ 2 + E s₀ z at hex₀'
    rw [stripWidth_zero, Complex.ofReal_div, Complex.ofReal_ofNat,
      stripPoleCoefficient_zero, Complex.ofReal_ofNat] at hex₀'
    refine ⟨hex, hex₀', hnorm, hnorm₀, ?_⟩
    have hvariation := hvar s s₀ z hz
    change ‖E s z - E s₀ z‖ ≤ C * |pulseExponent p - 0| * (1 + |Real.log ‖z‖|) at hvariation
    rwa [sub_zero, abs_of_nonneg hs] at hvariation

end NLW
