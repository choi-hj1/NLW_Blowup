module

public import NLW.Angular.RoundSlowActualWords
public import NLW.Angular.RoundSlowSelectedTrace
import all NLW.Angular.RoundSlowActualWords
import all NLW.Angular.RoundSlowSelectedTrace
import all NLW.Angular.RoundSlowTameMass
import NLW.Angular.LayerRoot
import NLW.Angular.LowTransfer
import NLW.Angular.AdjustedDecay
import NLW.Angular.FirstHeatSolution
import NLW.Angular.TraceErrors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Full round slow comparison on physical disks -/

public section

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff InnerProductSpace Topology

namespace NLW

/-- The local slow-data estimates produce the full finite family of mixed
velocity bounds on a fixed positive-radius disk, hence on each smaller
moving disk. The same solution has the prescribed trace and the positive
first velocity derivative. -/
theorem eventually_exists_roundSlow_full_of_local_data
    {m : ℕ} (hm : 8 ≤ m) {R₀ Γ c₀ M Rcap P₀ : ℝ}
    (hR₀ : 1 ≤ R₀) (hΓ : 0 < Γ) (hM : 0 ≤ M) (hcap₀ : 0 < Rcap) (_hP₀ : 0 ≤ P₀)
    (hlarge : 8 * (|c₀| + Γ * (1 + Real.log R₀)) + 12 * Γ < R₀)
    (hmass : 4 * (4 * (|c₀| + Γ * (1 + Real.log R₀)) + 6 * Γ) *
      (1 + Real.log R₀) ≤ R₀) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {J b : ℝ}, 4 ≤ J →
      Rcap + 2 ≤ J / 2 → (Real.pi / 2) ^ 3 / 24 * (Rcap + 1) ^ 3 ≤ J ^ 2 / 2 →
      ∀ (p : UnitSphere) {U : Set Space}, IsOpen U →
      (∀ y : UnitSphere, J * sphericalArc y p < Rcap + 2 → (y : Space) ∈ U) →
      ∀ (Ri Gi : Space → ℝ) (Astar : ℝ), ContDiffOn ℝ ∞ Ri U → ContDiff ℝ ∞ Gi →
      let D₁ := ε ^ (-1 / 128 : ℝ)
      let a := ε ^ 2 * R₀
      let Rstar := outgoingSlowTrace ε Γ c₀ R₀
      let S (x : UnitSphere) := -(J ^ 2)⁻¹ * sphericalLaplaceAt Gi (x : Space) / 2 - Astar * ε ^ 2
      let D := {x : UnitSphere | J * sphericalArc x p < Rcap}
      a < b → b ≤ 3 / 2 →
      (∀ (x : UnitSphere) (w : List (Fin 3 × Fin 3)), J * sphericalArc x p < Rcap + 2 →
        w.length ≤ m →
        |scaledAngularWord J w (fun y => Ri y - Rstar) (x : Space)| ≤
          M * ε ^ (2 + 1 / 256 : ℝ) ∧
        |scaledAngularWord J w (fun y =>
          -(J ^ 2)⁻¹ * sphericalLaplaceAt Gi y / 2 - Astar * ε ^ 2) (x : Space)| ≤
          M * ε ^ (2 + 1 / 256 : ℝ)) →
      (∀ (x : UnitSphere), x ∈ D → ∀ (w : List (Fin 3 × Fin 3)),
        0 < w.length → w.length ≤ m - 3 →
        |scaledAngularWord J w Gi (x : Space)| ≤ P₀ * ε ^ 2 * D₁ ^ 2) →
      ∃ (r : ℝ → ℝ) (W G : ℝ → C(UnitSphere, ℝ)),
        ContDiff ℝ ∞ r ∧ r a = Rstar ∧ G a = 0 ∧
        EqOn (fun x => r a + W a x) (fun x : UnitSphere => Ri x) D ∧
        (∀ t ∈ Icc a b, ∀ x ∈ D,
          let V (s : ℝ) := r s + W s x
          let P (s : ℝ) := Gi x - (∫ u in a..s, r u) / 2 + G s x
          let Q := (S x + ε ^ 2 * Γ - ((J ^ 2)⁻¹ / 2) * sphereLaplacian (G t) x) /
            outgoingSlowA ε c₀ t (V t)
          HasDerivWithinAt V Q (Icc a b) t ∧
          HasDerivWithinAt P (-(1 / 2 : ℝ) * V t) (Icc a b) t ∧
          P a = Gi x ∧ Γ / 4 * ε ^ 2 / t ≤ Q ∧ Q ≤ (9 * Γ / 4) * ε ^ 2 / t) ∧
        (∀ w : List (Fin 3 × Fin 3), w.length ≤ m - 3 → ∀ t ∈ Icc a b, ∀ x : UnitSphere,
          ‖scaledSphereWord J w (W t) x‖ ≤ 268 * ε ^ (2 + (1 / 256 : ℝ) / 2) ∧
          ‖scaledSphereWord J w (G t) x‖ ≤ 268 * ε ^ (2 + (1 / 256 : ℝ) / 2)) ∧
        (∀ t ∈ Icc a b, ∀ x : UnitSphere,
          |r t + W t x - 1| ≤ C * ε ^ 2 * (1 + Real.log R₀ + Real.log (t / a))) ∧
        (∀ w : List (Fin 3 × Fin 3), 0 < w.length → w.length ≤ m - 3 →
          ∀ t ∈ Icc a b, ∀ x ∈ D,
          |scaledSphereWord J w (fun y => r t + W t y) x| ≤ 268 * ε ^ (2 + (1 / 256 : ℝ) / 2) ∧
          |scaledSphereWord J w (fun y => Gi y - (∫ u in a..t, r u) / 2 + G t y) x| ≤
            (P₀ + 268) * ε ^ 2 * D₁ ^ 2) ∧
        ∀ j (w : List (Fin 3 × Fin 3)), 0 < j + w.length → j + w.length ≤ m - 5 →
          ∀ t ∈ Icc a b, ∀ x ∈ D,
          |iteratedDerivWithin j (fun s =>
            scaledSphereWord J w (fun y => r s + W s y) x) (Icc a b) t| ≤ C * ε ^ 2 / t ^ j := by
  let B := |c₀| + Γ * (1 + Real.log R₀)
  let K := 4 * B + 6 * Γ
  have hB : 0 ≤ B := add_nonneg (abs_nonneg _)
    (mul_nonneg hΓ.le (by linarith only [Real.log_nonneg hR₀]))
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  obtain ⟨N, hN, hcut⟩ := exists_round_slow_data_cutoff Rcap hcap₀.le m
  obtain ⟨C, hC, hsolve⟩ := eventually_exists_roundSlow_classical_on_disks
    hm hR₀ (by norm_num : (0 : ℝ) < 1 / 256) hK (show 0 ≤ 2 * Γ by positivity)
    (mul_nonneg hN hM)
  obtain ⟨D₂, hD₂, hwords₂⟩ := exists_bound_roundSlow_actual_trial_words (m - 5)
    (by norm_num : (0 : ℝ) ≤ 268) (show 0 ≤ 134 * (N * M) by positivity) (Γ := Γ)
  refine ⟨max D₂ (K + 268), hD₂.trans (le_max_left _ _), ?_⟩
  let ν : ℝ := (1 / 256 : ℝ) / 2
  have hν : 0 < ν := by norm_num [ν]
  have htend : Tendsto (fun ε : ℝ => ε ^ ν) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => ε ^ ν) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ ν)) :=
      (Real.continuousAt_rpow_const 0 ν (Or.inr hν.le)).continuousWithinAt (s := Ioi 0)
    rwa [Real.zero_rpow hν.ne'] at h
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ^ ν < min (Γ / (4 * C)) ((3 / 32) / 268) :=
    htend.eventually (gt_mem_nhds (lt_min (div_pos hΓ (by positivity)) (by norm_num)))
  filter_upwards [eventually_mem_nhdsWithin, hsolve, hsmall,
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with ε hε hsolve hsmall hε₁
  intro J b hJ harea hscale p U hU hUcollar Ri Gi Astar hRi hGi D₁ a Rstar S D hab hb hdata hpotential
  have hεpos : 0 < ε := hε
  have hJpos : 0 < J := by linarith only [hJ]
  have haε : ε ^ 2 ≤ a := le_mul_of_one_le_right (sq_nonneg _) hR₀
  have ha : 0 < a := (sq_pos_of_pos hεpos).trans_le haε
  obtain ⟨f, S₀, _, hf, hS₀, _, _, heq, hnorm⟩ :=
    hcut (by linarith only [hJ]) hεpos hM harea hscale p hU hUcollar Ri Gi Rstar Astar hRi hGi.contDiffOn hdata
  obtain ⟨r, hr, hra, href⟩ := exists_contDiff_outgoing_slow_reference hεpos hΓ hR₀ hb hab hlarge
  have href' (t : ℝ) (ht : t ∈ Icc a b) :
      3 / 4 ≤ r t ∧ |deriv r t| ≤ (2 * Γ) * ε ^ 2 / t ∧
        |outgoingSlowA ε c₀ t (r t) - t| ≤ K * ε ^ 2 * (1 + Real.log R₀ + Real.log (t / a)) := by
    obtain ⟨hlo, _, hdlo, hdhi, hlog⟩ := href t ht
    have htpos := ha.trans_le ht.1
    have hratio : 1 ≤ t / a := (le_div_iff₀ ha).2 (by simpa only [one_mul] using ht.1)
    have hL := Real.log_nonneg hratio
    have hL₀ := Real.log_nonneg hR₀
    have hderivpos : 0 ≤ deriv r t := (div_nonneg (by positivity) (by positivity)).trans hdlo
    refine ⟨hlo, by rwa [abs_of_nonneg hderivpos], ?_⟩
    calc
      _ ≤ ε ^ 2 * (4 * B + 6 * Γ * Real.log (t / a)) :=
        (le_add_of_nonneg_left (abs_nonneg (r t - 1))).trans hlog
      _ ≤ ε ^ 2 * (K * (1 + Real.log R₀ + Real.log (t / a))) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        calc
          _ ≤ K + K * Real.log (t / a) :=
            add_le_add (le_add_of_nonneg_right (by positivity))
              (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hL)
          _ = K * (1 + Real.log (t / a)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hL₀]) hK
      _ = _ := by ring
  have hquarter (t : ℝ) (ht : t ∈ Icc a b) :=
    outgoingSlow_reference_quarter_of_log_bound hεpos hR₀ hK hmass ht.1 (href' t ht).2.2
  let ρ := J * Real.sin (Rcap / J)
  have hcap : physicalRoundDisk p J ρ = D := by
    have hle : Rcap / J ≤ 1 / 2 := (div_le_iff₀ hJpos).2 (by linarith only [harea])
    rw [physicalRoundDisk_eq_arcBall hJpos (div_nonneg hcap₀.le hJpos.le)
      (hle.trans_lt (by linarith only [Real.one_le_pi_div_two])) p]
    ext x
    change sphericalArc x p < Rcap / J ↔ J * sphericalArc x p < Rcap
    rw [lt_div_iff₀ hJpos, mul_comm J]
  have hDopen : IsOpen D := isOpen_lt
    (continuous_const.mul (Real.continuous_arccos.comp
      (continuous_subtypeVal.inner continuous_const))) continuous_const
  obtain ⟨z, φ, W, G, _, hz, hconv, hinit, hG, hclass, hwords, _⟩ :=
    hsolve hJ hf hS₀ r hr hab hb href' hquarter
      (fun w hw => (hnorm w hw).1) (fun w hw => (hnorm w hw).2) p (fun _ => ρ)
  have hCpow : C * ε ^ (2 + ν) ≤ Γ / 4 * ε ^ 2 := by
    have hh := (lt_div_iff₀ (show 0 < 4 * C by positivity)).1
      (hsmall.trans_le (min_le_left _ _))
    have hc : C * ε ^ ν ≤ Γ / 4 := (le_div_iff₀ (by norm_num)).2
      (show C * ε ^ ν * 4 ≤ Γ from (by calc
        _ = ε ^ ν * (4 * C) := by ring
        _ ≤ Γ := hh.le))
    rw [Real.rpow_add hεpos, Real.rpow_two]
    calc
      _ = (C * ε ^ ν) * ε ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  have hWsmall (t : ℝ) (ht : t ∈ Icc a b) (x : UnitSphere) :
      |W t x| ≤ (3 / 32) * t := by
    have hE : (268 : ℝ) * ε ^ ν ≤ 3 / 32 := by
      have hh := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 268)).1
        (hsmall.trans_le (min_le_right _ _))
      exact (mul_comm (268 : ℝ) (ε ^ ν)).le.trans hh.le
    calc
      _ ≤ 268 * ε ^ (2 + ν) := by
        simpa only [scaledSphereWord, Real.norm_eq_abs] using
          (hwords [] (Nat.zero_le _) t ht x).1
      _ = (268 * ε ^ ν) * ε ^ 2 := by rw [Real.rpow_add hεpos, Real.rpow_two]; ring
      _ ≤ (3 / 32) * ε ^ 2 := mul_le_mul_of_nonneg_right hE (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (haε.trans ht.1) (by norm_num)
  have hpos (t : ℝ) (ht : t ∈ Icc a b) (x : UnitSphere) :
      1 / 2 ≤ r t + W t x ∧ t / 2 ≤ outgoingSlowA ε c₀ t (r t + W t x) := by
    have hr0 := (href t ht).1
    have hW := hWsmall t ht x
    have hV0 : 1 / 2 ≤ r t + W t x := by
      linarith only [(abs_le.mp hW).1, hr0, ht.2.trans hb]
    refine ⟨hV0, ?_⟩
    have hprod : (3 / 8 : ℝ) ≤ (r t + W t x) * r t := by
      calc
        _ = (1 / 2 : ℝ) * (3 / 4) := by norm_num
        _ ≤ _ := mul_le_mul hV0 hr0 (by norm_num) (by linarith only [hV0])
    have hprodpos := (by norm_num : (0 : ℝ) < 3 / 8).trans_le hprod
    have he : outgoingSlowA ε c₀ t (r t + W t x) - outgoingSlowA ε c₀ t (r t) =
        -(W t x) / ((r t + W t x) * r t) := by
      unfold outgoingSlowA
      field_simp [show r t ≠ 0 by linarith only [hr0], show r t + W t x ≠ 0 by linarith only [hV0]]
      ring
    have hA : |outgoingSlowA ε c₀ t (r t + W t x) - outgoingSlowA ε c₀ t (r t)| ≤ t / 4 := by
      rw [he, abs_div, abs_neg, abs_of_pos hprodpos]
      calc
        _ ≤ ((3 / 32) * t) / (3 / 8) :=
          div_le_div₀ (mul_nonneg (by norm_num) (ha.trans_le ht.1).le) hW (by norm_num) hprod
        _ = _ := by ring
    linarith only [(abs_le.mp hA).1, (abs_le.mp (hquarter t ht)).1]
  have hpde (t : ℝ) (ht : t ∈ Icc a b) (x : UnitSphere) (hx : x ∈ D) :
      let V (s : ℝ) := r s + W s x
      let Q := (S₀ x + ε ^ 2 * Γ - ((J ^ 2)⁻¹ / 2) * sphereLaplacian (G t) x) /
        outgoingSlowA ε c₀ t (V t)
      HasDerivWithinAt V Q (Icc a b) t ∧ Γ / 4 * ε ^ 2 / t ≤ Q ∧ Q ≤ (9 * Γ / 4) * ε ^ 2 / t := by
    have hx' : x ∈ physicalRoundDisk p J ρ := by rwa [hcap]
    obtain ⟨hvel, hlo, _, _, hder, hqbd⟩ := hclass t ht x hx'
    have hr0 := (href t ht).1
    have hAt : 0 < outgoingSlowA ε c₀ t (r t) := by
      linarith only [(abs_le.mp (hquarter t ht)).1, ha.trans_le ht.1]
    have he := roundSlow_velocity_rate_add (ne_of_gt (by linarith only [hr0]))
      (ne_of_gt (by linarith only [hvel])) hAt.ne'
      (ne_of_gt ((half_pos (ha.trans_le ht.1)).trans_le hlo)) (href t ht).2.1
      (F := S₀ x - ((J ^ 2)⁻¹ / 2) * sphereLaplacian (G t) x)
    have htot := (hr.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt.add hder
    have hset : {s ∈ Icc a b | x ∈ physicalRoundDisk p J ((fun _ : ℝ => ρ) s)} = Icc a b := by
      ext s
      exact ⟨And.left, fun hs => ⟨hs, hx'⟩⟩
    rw [hset, he] at htot
    dsimp only
    have harg : S₀ x + ε ^ 2 * Γ - (J ^ 2)⁻¹ / 2 * sphereLaplacian (G t) x =
        S₀ x - (J ^ 2)⁻¹ / 2 * sphereLaplacian (G t) x + ε ^ 2 * Γ := by ring
    rw [harg, ← he]
    refine ⟨htot.congr_deriv he.symm, ?_, ?_⟩
    · have hl := (abs_le.mp (hqbd.trans
        (div_le_div_of_nonneg_right hCpow (ha.trans_le ht.1).le))).1
      have hrl := (href t ht).2.2.1
      calc
        _ = ε ^ 2 * Γ / (2 * t) + -(Γ / 4 * ε ^ 2 / t) := by ring
        _ ≤ _ := add_le_add hrl hl
    · have hu := (abs_le.mp (hqbd.trans
        (div_le_div_of_nonneg_right hCpow (ha.trans_le ht.1).le))).2
      have hru := (href t ht).2.2.2.1
      calc
        _ ≤ 2 * Γ * ε ^ 2 / t + Γ / 4 * ε ^ 2 / t := add_le_add hru hu
        _ = _ := by ring
  have hpow (d : ℝ) (hd : 0 ≤ d) : ε ^ (2 + d) ≤ ε ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hεpos (le_of_lt hε₁) (by linarith only [hd])
  have hWnorm := hwords₂ hab hJpos hεpos haε hb r hr hS₀ hDopen
    (z := z) (φ := φ) (W := W) (G := G)
    (fun n => (hz n).2.2.2.1) (fun w hw => hconv w (by omega))
    (fun w hw t ht x => by
      have h := hwords w (by omega) t ht x
      rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
      exact ⟨h.1.trans (mul_le_mul_of_nonneg_left (hpow ν hν.le) (by norm_num)),
        h.2.trans (mul_le_mul_of_nonneg_left (hpow ν hν.le) (by norm_num))⟩)
    (fun w hw x _ => by
      rw [← Real.norm_eq_abs]
      refine (norm_scaledAngularWord_le_roundPhysicalL2 hJ w hS₀
        (B := N * M * ε ^ (2 + 1 / 256 : ℝ)) ?_ x).trans ?_
      · intro u hu
        rw [roundPhysicalWordL2_eq_localSquareNorm]
        exact (hnorm u (by omega)).2
      · calc
          _ = (134 * (N * M)) * ε ^ (2 + 1 / 256 : ℝ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hpow (1 / 256) (by norm_num)) (by positivity))
    hpos (fun t ht x hx => (hpde t ht x hx).1)
  refine ⟨r, W, G, hr, hra, hG, ?_, ?_, hwords, ?_, ?_, ?_⟩
  · intro x hx
    change r a + W a x = Ri x
    rw [hra, hinit (by rwa [hcap])]
    change Rstar + f x = Ri x
    rw [(heq x (show J * sphericalArc x p < Rcap from hx).le).1]
    ring
  · intro t ht x hx
    have hS := (heq x (show J * sphericalArc x p < Rcap from hx).le).2
    have hh := hpde t ht x hx
    rw [hS] at hh
    have hG' := hasDerivWithinAt_roundSlow_potential_word_of_trials
      (fun n => (hz n).2.2.2.1) [] (hconv [] (Nat.zero_le _)).1 (hconv [] (Nat.zero_le _)).2 ht x
    have hP := integral_hasDerivAt_right (hr.continuous.intervalIntegrable a t)
      hr.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
      (hr.continuous.continuousAt : ContinuousAt r t)
    have hP' := ((hP.div_const 2).const_sub (Gi x)).hasDerivWithinAt.add hG'
    refine ⟨hh.1, ?_, ?_, hh.2.1, hh.2.2⟩
    · convert hP' using 1
      · ext s
        rfl
      · change -(1 / 2 : ℝ) * (r t + W t x) = -(r t / 2) + -(1 / 2 : ℝ) * W t x
        ring
    · change Gi x - (∫ u in a..a, r u) / 2 + G a x = Gi x
      rw [integral_same, zero_div, sub_zero, hG, zero_apply, add_zero]


  · intro t ht x
    have hratio : 1 ≤ t / a := (le_div_iff₀ ha).2 (by simpa only [one_mul] using ht.1)
    have hlog := Real.log_nonneg hratio
    have hlog₀ := Real.log_nonneg hR₀
    have hL : 1 ≤ 1 + Real.log R₀ + Real.log (t / a) := by linarith only [hlog, hlog₀]
    have hrb : |r t - 1| ≤ K * ε ^ 2 * (1 + Real.log R₀ + Real.log (t / a)) := by
      have h := (le_add_of_nonneg_right
        (abs_nonneg (outgoingSlowA ε c₀ t (r t) - t))).trans (href t ht).2.2.2.2
      calc
        _ ≤ ε ^ 2 * (4 * B + 6 * Γ * Real.log (t / a)) := h
        _ ≤ ε ^ 2 * (K * (1 + Real.log R₀ + Real.log (t / a))) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          calc
            _ ≤ K + K * Real.log (t / a) :=
              add_le_add (le_add_of_nonneg_right (by positivity))
                (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hlog)
            _ = K * (1 + Real.log (t / a)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hlog₀]) hK
        _ = _ := by ring
    have hwb : |W t x| ≤ 268 * ε ^ 2 := by
      have h := (hwords [] (Nat.zero_le _) t ht x).1
      rw [scaledSphereWord, Real.norm_eq_abs] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hpow ν hν.le) (by norm_num))
    calc
      _ = |(r t - 1) + W t x| := by rw [show r t + W t x - 1 = (r t - 1) + W t x by ring]
      _ ≤ |r t - 1| + |W t x| := abs_add_le _ _
      _ ≤ K * ε ^ 2 * (1 + Real.log R₀ + Real.log (t / a)) + 268 * ε ^ 2 :=
        add_le_add hrb hwb
      _ ≤ K * ε ^ 2 * (1 + Real.log R₀ + Real.log (t / a)) +
          (268 * ε ^ 2) * (1 + Real.log R₀ + Real.log (t / a)) := by
        exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hL)
      _ = (K + 268) * ε ^ 2 * (1 + Real.log R₀ + Real.log (t / a)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
        (zero_le_one.trans hL)
  · have hzc n := HasDerivWithinAt.continuousOn (hz n).2.2.2.1
    let wF := actualSlowFamilyOfTrial hJpos.ne' (fun n => (hzc n).fst)
      (fun w hw => (hconv w hw).1)
    let gF := actualSlowFamilyOfTrial hJpos.ne' (fun n => (hzc n).snd)
      (fun w hw => (hconv w hw).2)
    let vF := (ActualSlowWordFamily.scalar (m - 3) r hr.continuous.continuousOn).add wF
    let giF := actualSlowFamilyOfSource (a := a) (b := b) hJpos.ne' (m - 3) hGi
    have hrint : Continuous (fun t : ℝ => ∫ s in a..t, r s) :=
      continuous_iff_continuousAt.mpr (fun t => (integral_hasDerivAt_right
        (hr.continuous.intervalIntegrable a t)
        hr.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
        hr.continuous.continuousAt).continuousAt)
    let P := (giF.add (ActualSlowWordFamily.scalar (m - 3)
      (fun t => -(∫ s in a..t, r s) / 2) (hrint.neg.div_const 2).continuousOn)).add gF
    have hD₁ : 1 ≤ D₁ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos
      hεpos hε₁.le (by norm_num)
    have hD₁sq : 1 ≤ D₁ ^ 2 := one_le_pow₀ hD₁
    intro w hw hwN t ht x hx
    have hwNil : w.isEmpty = false := by
      cases w with
      | nil => exact (Nat.lt_irrefl 0 hw).elim
      | cons _ _ => rfl
    have hv := congrFun (vF.eq_word hJpos.ne' w hwN ht) x
    change scaledSphereWord J w (fun y => r t + W t y) x =
      (if w.isEmpty then r t else 0) + scaledSphereWord J w (W t) x at hv
    have hpot := congrFun (P.eq_word hJpos.ne' w hwN ht) x
    change scaledSphereWord J w (fun y => (Gi y + -(∫ s in a..t, r s) / 2) + G t y) x =
      scaledAngularWord J w Gi x + (if w.isEmpty then -(∫ s in a..t, r s) / 2 else 0) +
        scaledSphereWord J w (G t) x at hpot
    simp only [hwNil, Bool.false_eq_true, ite_false, zero_add] at hv
    simp only [hwNil, Bool.false_eq_true, ite_false, add_zero, neg_div, ← sub_eq_add_neg] at hpot
    refine ⟨by rw [hv, ← Real.norm_eq_abs]; exact (hwords w hwN t ht x).1, ?_⟩
    rw [hpot]
    calc
      _ ≤ P₀ * ε ^ 2 * D₁ ^ 2 + 268 * ε ^ 2 := by
        refine (abs_add_le _ _).trans (add_le_add (hpotential x hx w hw hwN) ?_)
        rw [← Real.norm_eq_abs]
        exact ((hwords w hwN t ht x).2).trans
          (mul_le_mul_of_nonneg_left (hpow ν hν.le) (by norm_num))
      _ ≤ P₀ * ε ^ 2 * D₁ ^ 2 + (268 * ε ^ 2) * D₁ ^ 2 :=
        add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hD₁sq)
      _ = _ := by ring
  · intro j w hp hw t ht x hx
    exact (hWnorm j w hp hw t ht x hx).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) (pow_nonneg (ha.trans_le ht.1).le _))

private theorem scaledAngularWord_source_of_sphere_bound {J a M : ℝ}
    {f : ℝ → Space → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry f)) {n : ℕ}
    (hbound : ∀ t ≥ a, ∀ (w : List (Fin 3 × Fin 3)), w.length ≤ n → ∀ y : UnitSphere,
      |iteratedDerivWithin 0 (fun s => scaledSphereWord J w (fun z => f s (z : Space)) y)
        (Ici a) t| ≤ M * ((1 + t) ^ 2)⁻¹) :
    ∀ w : List (Fin 3 × Fin 3), w.length ≤ n → ∀ t ≥ a, ∀ y : UnitSphere,
      |scaledAngularWord J w (f t) (y : Space)| ≤ M * ((1 + t) ^ 2)⁻¹ := by
  intro w hw t ht y
  have hfsl : ContDiff ℝ ∞ (f t) := hf.comp (contDiff_const.prodMk contDiff_id)
  have h := hbound t ht w hw y
  rw [iteratedDerivWithin_zero, scaledSphereWord_restrict J w hfsl] at h
  exact h

/-- The actual selected order-zero heat background has the required
`D₁²` amplitude at radius one. This follows from the same source and
correction budgets as the selected Laplacian trace estimate. -/
theorem exists_round_slow_selected_heat_amplitude_word_bound
    {N Λ : ℕ} (hN : 1 ≤ N) (hΛ : 4 ≤ Λ)
    (B C : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m) :
    ∃ K : ℕ → ℝ, (∀ n, 0 ≤ K n) ∧
      ∀ {ε J d : ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ d →
        let D := ε ^ (-1 / 256 : ℝ)
        let D₁ := ε ^ (-1 / 128 : ℝ)
        let a := 1 - ε ^ (1 / 8 : ℝ)
        120 * D ≤ D₁ → D₁ ≤ J →
        ∀ {aStar : ℝ} (P : InwardPacketData N Λ aStar J D d) (hD : 1 ≤ D),
          (∀ k m x, ‖iteratedFDeriv ℝ m (P.envelope k) x‖ ≤ C m) →
          (∀ m x, ‖iteratedFDeriv ℝ m (fun z : Space =>
            ((Λ : ℝ) ^ 2 * N) * P.correction z) x‖ ≤ B m * ((d / J)⁻¹) ^ m) →
          ∀ H₀ : InwardSmoothBackground a,
            inward_adjusted_heat_rule J D₁ P.correction 0
              (globalFirstHeatSource N Λ P.centers P.envelope P.radius_ge_one hD) H₀ →
            ∀ n (w : List (Fin 3 × Fin 3)), w.length ≤ n → ∀ y : UnitSphere,
              |scaledAngularWord J w (fun z => H₀.value (1, z)) y| ≤ K n * D₁ ^ 2 := by
  obtain ⟨A, hA, hsource⟩ :=
    exists_globalFirstHeatSource_derivative_bounds hN (zero_lt_four.trans_le hΛ) C hC
  choose W hW hword using fun n => exists_bound_scaledSphereWord_of_iteratedFDeriv_const_mul B n
  obtain ⟨T, hT, htrace⟩ := exists_angularHeatAdjusted_word_decay 0
  let K (n : ℕ) := T * (W n + A (n + 2) 0 2)
  refine ⟨K, fun n => mul_nonneg hT (add_nonneg (hW _) (hA _ _ _)), ?_⟩
  intro ε J d hε hε₁ hd D D₁ a _ _ aStar P hD henv hcorr H₀ hactual n w hw y
  have hΛr : (4 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  have hScale : 1 ≤ (Λ : ℝ) ^ 2 * N :=
    one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 4).trans hΛr)) (Nat.one_le_cast.mpr hN)
  obtain ⟨_, _, ha, ha₁, hb⟩ := trace_scales_bounds hε hε₁
  have hlt : a < 1 := sub_lt_self _ (Real.rpow_pos_of_pos hε _)
  let f := globalFirstHeatSource N Λ P.centers P.envelope P.radius_ge_one hD
  have hf : ContDiff ℝ ∞ (Function.uncurry f) :=
    contDiff_globalFirstHeatSource P.envelope_smooth P.radius_ge_one hD
  have hs := hsource P.geometry P.radius_ge_one hD P.envelope_smooth henv a ha
  have hdec : HasScaledSphereSourceDecay J a 1 f := by
    intro w j
    refine ⟨A w.length 0 j, hA _ _ _, fun t ht y => ?_⟩
    simpa only [iteratedDerivWithin_zero, div_one] using
      hs t ht w.length 0 j 0 le_rfl w le_rfl y
  obtain ⟨U, hU, hUi, hvalue⟩ := hactual
  have hFt (z : UnitSphere) : |scaledAngularWord J w P.correction z| ≤ W n + A (n + 2) 0 2 := by
    rw [← congrFun (scaledSphereWord_restrict J w P.correction_smooth) z]
    exact (hword n P.radius_ge_one hd hScale P.correction_smooth
      (fun m _ x => hcorr m x) w hw z).trans (le_add_of_nonneg_right (hA _ _ _))
  have hsrc0 := scaledAngularWord_source_of_sphere_bound (a := a) (n := n + 2) hf
    (fun t ht v hv z => hs t ht (n + 2) 0 2 0 le_rfl v hv z)
  have hsrc (v : List (Fin 3 × Fin 3)) (hv : v.length ≤ w.length + 2) (t : ℝ) (ht : a ≤ t)
      (z : UnitSphere) : |scaledAngularWord J v (f t) (z : Space)| ≤
        (W n + A (n + 2) 0 2) * ((1 + t) ^ (0 + 2 : ℕ))⁻¹ :=
    (hsrc0 v (hv.trans (Nat.add_le_add_right hw 2)) t ht z).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hW n))
        (inv_nonneg.mpr (sq_nonneg _)))
  have hout := (htrace hf P.correction_smooth hU (zero_lt_one.trans_le P.radius_ge_one) ha ha₁ hb
    (add_nonneg (hW n) (hA (n + 2) 0 2)) hdec hUi w hFt hsrc 1 ha₁ y).1
  have he : (fun z : UnitSphere => H₀.value (1, (z : Space))) =
      angularHeatAdjusted J D₁ a f P.correction U 1 := funext (hvalue 1 ha₁)
  rw [← congrFun (scaledSphereWord_restrict J w (contDiff_background_slice hlt H₀)) y, he]
  exact hout.trans_eq (by simp only [pow_zero, inv_one, mul_one, K]; ring)


/-- The selected inward data supply both cutoff error estimates and the full
positive-order initial potential budget at the scale `ε² D₁²`. -/
theorem exists_round_slow_selected_full_trace_collar_bounds
    {N Λ : ℕ} (hN : 1 ≤ N) (hΛ : 4 ≤ Λ)
    (B C : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m)
    (m : ℕ) (R₀ c₀ lo hi K M : ℝ) (hlo : 0 < lo) (hK : 1 ≤ K) (hM : 0 ≤ M) :
    ∃ L P₀ : ℝ, 0 ≤ L ∧ 0 ≤ P₀ ∧ ∀ {ε J d : ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ d →
        let D := ε ^ (-1 / 256 : ℝ)
        let D₁ := ε ^ (-1 / 128 : ℝ)
        let a := 1 - ε ^ (1 / 8 : ℝ)
        120 * D ≤ D₁ → D₁ ≤ J →
        ∀ {aStar : ℝ} (P : InwardPacketData N Λ aStar J D d) (hD : 1 ≤ D),
          (∀ k j x, ‖iteratedFDeriv ℝ j (P.envelope k) x‖ ≤ C j) →
          (∀ j x, ‖iteratedFDeriv ℝ j (fun z : Space ↦
            ((Λ : ℝ) ^ 2 * N) * P.correction z) x‖ ≤ B j * ((d / J)⁻¹) ^ j) →
          ∀ (H₀ : InwardSmoothBackground a) (ℓ Gstar : ℝ),
            let f := globalFirstHeatSource N Λ P.centers P.envelope P.radius_ge_one hD
            let A := aStar / ((Λ : ℝ) ^ 2 * N)
            let ΓStar := A - 2 * ℓ
            inward_adjusted_heat_rule J D₁ P.correction 0 f H₀ →
            SolvesInwardSphericalHeat J f H₀ → ΓStar ∈ Icc lo hi →
            ∀ (p : UnitSphere) (r : ℝ),
              (∀ i q, q ∈ P.packets i → d / 4 ≤ J * dist p q) →
              r + 3 ≤ 3 * d / 20 →
              ∀ {Γ b eV eG u h : Space → ℝ} {V G : ℝ × Space → ℝ},
              ContDiff ℝ ∞ Γ → (∀ x, 0 < Γ x) → ContDiff ℝ ∞ b →
              ContDiff ℝ ∞ eV → ContDiff ℝ ∞ eG → ContDiff ℝ ∞ u → ContDiff ℝ ∞ h →
              ContDiff ℝ ∞ V → ContDiff ℝ ∞ G →
              (∀ x : Space, V (1, J • x) = 1 +
                ε ^ 2 * (2 * ℓ + 2 * fderiv ℝ H₀.value (1, x) (1, 0)) + eV (J • x)) →
              (∀ x : Space, G (1, J • x) = Gstar + ε ^ 2 * H₀.value (1, x) + eG (J • x)) →
              let δ := ε ^ (1 / 256 : ℝ)
              let ρ := 1 - ε ^ 2 * R₀ + ε ^ 2 * c₀
              let Vlin := fun z : ℝ × Space ↦ V z + (z.1 - 1)
              let Glin := fun z : ℝ × Space ↦ G z - (z.1 - 1) / 2
              let n := m + 2
              (∀ y : UnitSphere, J * sphericalArc y p < r + 2 →
                let x := J • (y : Space)
                Γ x ∈ Icc lo hi ∧
                (∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun z ↦ Γ z - ΓStar) x‖ ≤ M * δ) ∧
                (∀ j ≤ n, ‖iteratedFDeriv ℝ j b x‖ ≤ K ∧
                  ‖iteratedFDeriv ℝ j (fun z ↦ b z - 1) x‖ ≤ M * ε ^ 2 ∧
                  ‖iteratedFDeriv ℝ j (fun z ↦ b z - ρ) x‖ ≤ M * ε ^ 3) ∧
                (∀ t ∈ Icc (0 : ℝ) 1, ∀ j ≤ n,
                  ‖iteratedFDeriv ℝ j (fun z ↦ fderiv ℝ Vlin z (1, 0))
                    ((1 - t) + t * b x, x)‖ ≤ M * δ ∧
                  ‖iteratedFDeriv ℝ j (fun z ↦ fderiv ℝ Glin z (1, 0))
                    ((1 - t) + t * b x, x)‖ ≤ M * δ) ∧
                (∀ j ≤ n, ‖iteratedFDeriv ℝ j eV x‖ ≤ M * (ε ^ 2 * δ) ∧
                  ‖iteratedFDeriv ℝ j eG x‖ ≤ M * (ε ^ 2 * δ)) ∧
                (∀ j ≤ n, ‖iteratedFDeriv ℝ j u x‖ ≤ M ∧ ‖iteratedFDeriv ℝ j h x‖ ≤ M)) →
              let Ri (x : Space) := V (b (J • x), J • x) -
                ε ^ 2 * layerRoot (Γ (J • x)) R₀ + ε ^ 3 * u (J • x)
              let Gi (x : Space) := G (b (J • x), J • x) +
                ε ^ 4 * layerPrimitive (Γ (J • x)) R₀ + ε ^ 5 * h (J • x)
              let Rstar := 1 + ε ^ 2 * (R₀ - c₀ - ΓStar - layerRoot ΓStar R₀)
              ContDiff ℝ ∞ Ri ∧ ContDiff ℝ ∞ Gi ∧
              ∀ (y : UnitSphere) (w : List (Fin 3 × Fin 3)), J * sphericalArc y p < r + 2 → w.length ≤ m →
                |scaledAngularWord J w (fun x ↦ Ri x - Rstar) y| ≤ L * ε ^ (2 + 1 / 256 : ℝ) ∧
                |scaledAngularWord J w (fun x ↦
                  -(J ^ 2)⁻¹ * sphericalLaplaceAt Gi x / 2 - A * ε ^ 2) y|
                    ≤ L * ε ^ (2 + 1 / 256 : ℝ) ∧
                (0 < w.length → |scaledAngularWord J w Gi y| ≤ P₀ * ε ^ 2 * D₁ ^ 2) := by
  obtain ⟨L, hL, hbase⟩ := exists_round_slow_selected_trace_collar_bounds hN hΛ B C hC
    m R₀ c₀ lo hi K M hlo hK hM
  obtain ⟨A₀, hA₀, hheat⟩ := exists_round_slow_selected_heat_amplitude_word_bound hN hΛ B C hC
  let n := m + 2
  obtain ⟨E, hE, herr⟩ := exists_round_slow_moving_trace_error_jets n R₀ c₀ lo hi K M hlo hK hM
  let T := ((n : ℝ) + 1) ^ n * E
  have hT : 0 ≤ T := by positivity
  refine ⟨L, A₀ m + T, hL, add_nonneg (hA₀ m) hT, ?_⟩
  intro ε J d hε hε₁ hd D D₁ a hDD₁ hD₁J aStar P hD henv hcorr H₀ ℓ Gstar f A ΓStar
    hsel hsolve hΓStar p r hp hgap Γ b eV eG u h V G hΓ hΓpos hb heV heG hu hh hV hG
    hVone hGone δ ρ Vlin Glin n' hbudget Ri Gi Rstar
  have hroot : ContDiff ℝ ∞ (fun z ↦ layerRoot (Γ z) R₀) := by
    simpa only [Function.comp_def, contDiffOn_univ] using
      (contDiffOn_layer_root_fixed R₀).comp (s := univ) hΓ.contDiffOn (fun z _ ↦ hΓpos z)
  have hprim : ContDiff ℝ ∞ (fun z ↦ layerPrimitive (Γ z) R₀) := by
    simpa only [Function.comp_def, contDiffOn_univ] using
      (contDiffOn_layer_primitive_fixed R₀).comp (s := univ) hΓ.contDiffOn (fun z _ ↦ hΓpos z)
  have hsJ : ContDiff ℝ ∞ (fun x : Space ↦ J • x) := contDiff_id.const_smul J
  have hbJ := hb.comp hsJ
  have hRi : ContDiff ℝ ∞ Ri :=
    ((hV.comp (hbJ.prodMk hsJ)).sub (contDiff_const.mul (hroot.comp hsJ))).add
      (contDiff_const.mul (hu.comp hsJ))
  have hGi : ContDiff ℝ ∞ Gi :=
    ((hG.comp (hbJ.prodMk hsJ)).add (contDiff_const.mul (hprim.comp hsJ))).add
      (contDiff_const.mul (hh.comp hsJ))
  refine ⟨hRi, hGi, ?_⟩
  intro y w hy hw
  have hbase' := hbase hε hε₁ hd hDD₁ hD₁J P hD henv hcorr H₀ ℓ Gstar hsel hsolve hΓStar p r hp
    hgap hΓ hΓpos hb heV heG hu hh hV hG hVone hGone hbudget y w hy hw
  refine ⟨hbase'.1, hbase'.2, ?_⟩
  intro hwp
  let eP := fun z ↦ ((Glin (b z, z) - Glin (1, z) + eG z) + (1 / 2 : ℝ) * (b z - ρ)) +
    ε ^ 4 * layerPrimitive (Γ z) R₀ + ε ^ 5 * h z
  have hsG : ContDiff ℝ ∞ Glin := hG.sub ((contDiff_fst.sub contDiff_const).div_const 2)
  have hsP : ContDiff ℝ ∞ eP :=
    (((((hsG.comp (hb.prodMk contDiff_id)).sub (hsG.comp (contDiff_const.prodMk contDiff_id))).add
      heG).add (contDiff_const.mul (hb.sub contDiff_const))).add
      (contDiff_const.mul hprim)).add (contDiff_const.mul hh)
  obtain ⟨hbox, hΓjet, hbjet, hslope, hejet, hlayerjet⟩ := hbudget y hy
  have hjets : ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j eP (J • (y : Space))‖ ≤ E * (ε ^ 2 * δ) :=
    fun j hj => (herr hε hε₁ hΓStar hΓ hΓpos hb heV heG hu hh hV hG _ hbox
      hΓjet hbjet hslope hejet hlayerjet j hj).2
  have hword : |scaledAngularWord J w (fun z ↦ eP (J • z)) y| ≤ T * (ε ^ 2 * δ) := by
    have hv' : (w.length : ℝ) ≤ n := by exact_mod_cast (show w.length ≤ n from by omega)
    have hn₁ : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hpw : ((w.length : ℝ) + 1) ^ w.length ≤ ((n : ℝ) + 1) ^ n :=
      (pow_le_pow_left₀ (by positivity) (add_le_add hv' le_rfl) _).trans
        (pow_le_pow_right₀ hn₁ (by omega))
    calc
      _ ≤ ((w.length : ℝ) + 1) ^ w.length * (E * (ε ^ 2 * δ)) :=
        abs_scaledAngularWord_physical_pullback_le P.radius_ge_one hsP y w
          (fun j hj ↦ hjets j (by omega))
      _ ≤ ((n : ℝ) + 1) ^ n * (E * (ε ^ 2 * δ)) :=
        mul_le_mul_of_nonneg_right hpw (mul_nonneg hE
          (mul_nonneg (sq_nonneg ε) (Real.rpow_nonneg hε.le _)))
      _ = _ := by rw [mul_assoc]
  have ha : a < 1 := sub_lt_self _ (Real.rpow_pos_of_pos hε _)
  have hH := contDiff_background_slice ha H₀
  have heq : Gi = (fun x ↦ (Gstar + (ρ - 1) / 2) +
      (eP (J • x) + ε ^ 2 * H₀.value (1, x))) := by
    funext x
    dsimp only [Gi, eP, Glin]
    rw [hGone]
    ring
  have heP : ContDiff ℝ ∞ (fun z : Space => eP (J • z)) := hsP.comp hsJ
  rw [heq, scaledAngularWord_const_add J _ w (heP.add (contDiff_const.mul hH)) hwp,
    scaledAngularWord_add_const_mul J (ε ^ 2) w heP hH]
  have hH₀ := hheat hε hε₁ hd hDD₁ hD₁J P hD henv hcorr H₀ hsel m w hw y
  have hb₁ : 1 ≤ D₁ ^ 2 := (trace_scales_bounds hε hε₁).2.2.2.2
  have hδ₁ : δ ≤ 1 := Real.rpow_le_one hε.le hε₁ (by norm_num)
  have hδD : δ ≤ D₁ ^ 2 := hδ₁.trans hb₁
  calc
    _ ≤ T * (ε ^ 2 * δ) + ε ^ 2 * (A₀ m * D₁ ^ 2) := by
      refine (abs_add_le _ _).trans (add_le_add hword ?_)
      rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
      exact mul_le_mul_of_nonneg_left hH₀ (sq_nonneg _)
    _ ≤ T * (ε ^ 2 * D₁ ^ 2) + ε ^ 2 * (A₀ m * D₁ ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδD (sq_nonneg ε)) hT) le_rfl
    _ = _ := by ring



/-- The selected inward collar data instantiate the full slow comparison,
with exact traces and uniform estimates of every retained mixed velocity
derivative on the exterior physical disk. -/
theorem eventually_exists_roundSlow_full_of_selected_traces
    {N Λ : ℕ} (hN : 1 ≤ N) (hΛ : 4 ≤ Λ)
    (B C : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m) {m : ℕ} (hm : 8 ≤ m)
    (R₀ c₀ lo hi K M aStar ℓ Rcap : ℝ)
    (hR₀ : 1 ≤ R₀) (hlo : 0 < lo) (hK : 1 ≤ K) (hM : 0 ≤ M)
    (hcap : 0 < Rcap) :
    let A := aStar / ((Λ : ℝ) ^ 2 * N)
    let ΓStar := A - 2 * ℓ
    ΓStar ∈ Icc lo hi →
    8 * (|c₀| + ΓStar * (1 + Real.log R₀)) + 12 * ΓStar < R₀ →
    4 * (4 * (|c₀| + ΓStar * (1 + Real.log R₀)) + 6 * ΓStar) *
      (1 + Real.log R₀) ≤ R₀ →
    ∃ Csol P₀ : ℝ, 0 ≤ Csol ∧ 0 ≤ P₀ ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {J d b₁ : ℝ},
      1 ≤ d → 4 ≤ J → Rcap + 2 ≤ J / 2 →
      (Real.pi / 2) ^ 3 / 24 * (Rcap + 1) ^ 3 ≤ J ^ 2 / 2 →
        let D := ε ^ (-1 / 256 : ℝ)
        let D₁ := ε ^ (-1 / 128 : ℝ)
        let a := 1 - ε ^ (1 / 8 : ℝ)
        120 * D ≤ D₁ → D₁ ≤ J →
        ∀ (P : InwardPacketData N Λ aStar J D d) (hD : 1 ≤ D),
          (∀ k j x, ‖iteratedFDeriv ℝ j (P.envelope k) x‖ ≤ C j) →
          (∀ j x, ‖iteratedFDeriv ℝ j (fun z : Space ↦
            ((Λ : ℝ) ^ 2 * N) * P.correction z) x‖ ≤ B j * ((d / J)⁻¹) ^ j) →
          ∀ (H₀ : InwardSmoothBackground a) (Gstar : ℝ),
            let f := globalFirstHeatSource N Λ P.centers P.envelope P.radius_ge_one hD
            inward_adjusted_heat_rule J D₁ P.correction 0 f H₀ →
            SolvesInwardSphericalHeat J f H₀ →
            ∀ (p : UnitSphere),
              (∀ i q, q ∈ P.packets i → d / 4 ≤ J * dist p q) →
              Rcap + 3 ≤ 3 * d / 20 →
              ∀ {Γ b eV eG u h : Space → ℝ} {V G : ℝ × Space → ℝ},
              ContDiff ℝ ∞ Γ → (∀ x, 0 < Γ x) → ContDiff ℝ ∞ b →
              ContDiff ℝ ∞ eV → ContDiff ℝ ∞ eG → ContDiff ℝ ∞ u → ContDiff ℝ ∞ h →
              ContDiff ℝ ∞ V → ContDiff ℝ ∞ G →
              (∀ x : Space, V (1, J • x) = 1 +
                ε ^ 2 * (2 * ℓ + 2 * fderiv ℝ H₀.value (1, x) (1, 0)) + eV (J • x)) →
              (∀ x : Space, G (1, J • x) = Gstar + ε ^ 2 * H₀.value (1, x) + eG (J • x)) →
              let δ := ε ^ (1 / 256 : ℝ)
              let ρ := 1 - ε ^ 2 * R₀ + ε ^ 2 * c₀
              let Vlin := fun z : ℝ × Space ↦ V z + (z.1 - 1)
              let Glin := fun z : ℝ × Space ↦ G z - (z.1 - 1) / 2
              let n := m + 2
              (∀ y : UnitSphere, J * sphericalArc y p < Rcap + 2 →
                let x := J • (y : Space)
                Γ x ∈ Icc lo hi ∧
                (∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun z ↦ Γ z - ΓStar) x‖ ≤ M * δ) ∧
                (∀ j ≤ n, ‖iteratedFDeriv ℝ j b x‖ ≤ K ∧
                  ‖iteratedFDeriv ℝ j (fun z ↦ b z - 1) x‖ ≤ M * ε ^ 2 ∧
                  ‖iteratedFDeriv ℝ j (fun z ↦ b z - ρ) x‖ ≤ M * ε ^ 3) ∧
                (∀ t ∈ Icc (0 : ℝ) 1, ∀ j ≤ n,
                  ‖iteratedFDeriv ℝ j (fun z ↦ fderiv ℝ Vlin z (1, 0))
                    ((1 - t) + t * b x, x)‖ ≤ M * δ ∧
                  ‖iteratedFDeriv ℝ j (fun z ↦ fderiv ℝ Glin z (1, 0))
                    ((1 - t) + t * b x, x)‖ ≤ M * δ) ∧
                (∀ j ≤ n, ‖iteratedFDeriv ℝ j eV x‖ ≤ M * (ε ^ 2 * δ) ∧
                  ‖iteratedFDeriv ℝ j eG x‖ ≤ M * (ε ^ 2 * δ)) ∧
                (∀ j ≤ n, ‖iteratedFDeriv ℝ j u x‖ ≤ M ∧ ‖iteratedFDeriv ℝ j h x‖ ≤ M)) →
              let Ri (x : Space) := V (b (J • x), J • x) -
                ε ^ 2 * layerRoot (Γ (J • x)) R₀ + ε ^ 3 * u (J • x)
              let Gi (x : Space) := G (b (J • x), J • x) +
                ε ^ 4 * layerPrimitive (Γ (J • x)) R₀ + ε ^ 5 * h (J • x)
              let aOut := ε ^ 2 * R₀
              let Rstar := outgoingSlowTrace ε ΓStar c₀ R₀
              let S (x : UnitSphere) := -(J ^ 2)⁻¹ * sphericalLaplaceAt Gi (x : Space) / 2 - A * ε ^ 2
              let disk := {x : UnitSphere | J * sphericalArc x p < Rcap}
              aOut < b₁ → b₁ ≤ 3 / 2 →
              ∃ (r : ℝ → ℝ) (W G : ℝ → C(UnitSphere, ℝ)),
                ContDiff ℝ ∞ r ∧ r aOut = Rstar ∧ G aOut = 0 ∧
                EqOn (fun x => r aOut + W aOut x) (fun x : UnitSphere => Ri x) disk ∧
                (∀ t ∈ Icc aOut b₁, ∀ x ∈ disk,
                  let V (s : ℝ) := r s + W s x
                  let P (s : ℝ) := Gi x - (∫ u in aOut..s, r u) / 2 + G s x
                  let Q := (S x + ε ^ 2 * ΓStar - ((J ^ 2)⁻¹ / 2) * sphereLaplacian (G t) x) /
                    outgoingSlowA ε c₀ t (V t)
                  HasDerivWithinAt V Q (Icc aOut b₁) t ∧
                  HasDerivWithinAt P (-(1 / 2 : ℝ) * V t) (Icc aOut b₁) t ∧
                  P aOut = Gi x ∧ ΓStar / 4 * ε ^ 2 / t ≤ Q ∧ Q ≤ (9 * ΓStar / 4) * ε ^ 2 / t) ∧
                (∀ w : List (Fin 3 × Fin 3), w.length ≤ m - 3 → ∀ t ∈ Icc aOut b₁, ∀ x : UnitSphere,
                  ‖scaledSphereWord J w (W t) x‖ ≤ 268 * ε ^ (2 + (1 / 256 : ℝ) / 2) ∧
                  ‖scaledSphereWord J w (G t) x‖ ≤ 268 * ε ^ (2 + (1 / 256 : ℝ) / 2)) ∧
                (∀ t ∈ Icc aOut b₁, ∀ x : UnitSphere,
                  |r t + W t x - 1| ≤ Csol * ε ^ 2 * (1 + Real.log R₀ + Real.log (t / aOut))) ∧
                (∀ w : List (Fin 3 × Fin 3), 0 < w.length → w.length ≤ m - 3 →
                  ∀ t ∈ Icc aOut b₁, ∀ x ∈ disk,
                  |scaledSphereWord J w (fun y => r t + W t y) x| ≤ 268 * ε ^ (2 + (1 / 256 : ℝ) / 2) ∧
                  |scaledSphereWord J w (fun y => Gi y - (∫ u in aOut..t, r u) / 2 + G t y) x| ≤
                    (P₀ + 268) * ε ^ 2 * D₁ ^ 2) ∧
                ∀ j (w : List (Fin 3 × Fin 3)), 0 < j + w.length → j + w.length ≤ m - 5 →
                  ∀ t ∈ Icc aOut b₁, ∀ x ∈ disk,
                  |iteratedDerivWithin j (fun s =>
                    scaledSphereWord J w (fun y => r s + W s y) x) (Icc aOut b₁) t| ≤ Csol * ε ^ 2 / t ^ j := by
  intro A ΓStar hΓStar hlarge hmass
  obtain ⟨L, P₀, hL, hP₀, htrace⟩ := exists_round_slow_selected_full_trace_collar_bounds
    hN hΛ B C hC m R₀ c₀ lo hi K M hlo hK hM
  obtain ⟨C₀, hC₀, hsolve⟩ := eventually_exists_roundSlow_full_of_local_data
    hm hR₀ (hlo.trans_le hΓStar.1) hL hcap hP₀ hlarge hmass
  refine ⟨C₀, P₀, hC₀, hP₀, ?_⟩
  filter_upwards [eventually_mem_nhdsWithin, hsolve,
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with ε hε hsolve hε₁
  intro J d b₁ hd hJ harea hscale D D₁ a hDD₁ hD₁J P hD henv hcorr H₀ Gstar f hsel hheat
    p hp hgap Γ b eV eG u h V G hΓ hΓpos hb heV heG hu hh hV hG hVone hGone δ ρ
    Vlin Glin n hbudget Ri Gi aOut Rstar S disk hab hb₁
  have hεpos : 0 < ε := hε
  have hεle : ε ≤ 1 := le_of_lt hε₁
  obtain ⟨hRi, hGi, hwords⟩ := htrace hεpos hεle hd hDD₁ hD₁J P hD henv hcorr H₀ ℓ Gstar
    hsel hheat hΓStar p Rcap hp hgap hΓ hΓpos hb heV heG hu hh hV hG hVone hGone hbudget
  have hstarEq : Rstar = 1 + ε ^ 2 * (R₀ - c₀ - ΓStar - layerRoot ΓStar R₀) := by
    dsimp only [Rstar, outgoingSlowTrace]
    ring
  exact hsolve hJ harea hscale p isOpen_univ (fun _ _ => mem_univ _) Ri Gi A hRi.contDiffOn hGi
    hab hb₁ (fun x w hx hw => by
      change |scaledAngularWord J w (fun y => Ri y - Rstar) (x : Space)| ≤
        L * ε ^ (2 + 1 / 256 : ℝ) ∧ _
      rw [hstarEq]
      exact ⟨(hwords x w hx hw).1, (hwords x w hx hw).2.1⟩)
    (fun x hx w hp hw => (hwords x w (by
      change J * sphericalArc x p < Rcap at hx
      linarith only [hx]) (hw.trans (Nat.sub_le _ _))).2.2 hp)


end NLW
