module

public import NLW.Acoustic.OuterSlowTrials
public import NLW.Angular.RoundSlowGlobalCutoff
import all NLW.Angular.RoundSlowTameMass
import NLW.Angular.RoundSlowActualWords
import NLW.Angular.RoundSlowMixedRegularity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The slow solution on one disk, with its word system

Lemma 4.7 (Section 4.5) on one disk of the sphere of radius `J`. The estimates are those of
`eventually_exists_roundSlow_full_of_local_data`, whose proof is followed here. That theorem bounds
the rotation words of the solution but does not say that they are derivatives. Here the solution
also carries the word system, which gives the regularity.
-/

public section

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Word" => List (Fin 3 × Fin 3)

/-- The conclusions of Lemma 4.7 on a part `D` of the sphere of radius `J` between the times `a` and
`b`, for the velocity `r + W` and the evolved part `G` of the potential. `S` is the source `-Δ_y Gi
/ 2 - A_* ε²`. The number of retained rotations is `m - 3` for one fixed time and `m - 5` for the
mixed bounds. -/
structure OuterSlowDisk (ε Γ c₀ C R₀ J a b : ℝ) (m : ℕ) (D : Set UnitSphere)
    (Ri : Space → ℝ) (S : UnitSphere → ℝ) (r : ℝ → ℝ) (W G : ℝ → C(UnitSphere, ℝ))
    (S₀ : Space → ℝ) : Prop where
  reference_smooth : ContDiff ℝ ∞ r
  potential_initial : G a = 0
  velocity_initial : ∀ x ∈ D, r a + W a x = Ri x
  source_eq : ∀ x ∈ D, S₀ x = S x
  system : OuterSlowWordSystem a b J (ε ^ 2 * c₀) (ε ^ 2 * Γ) (m - 3) D r
    (fun w y => scaledAngularWord J w S₀ (y : Space))
    (fun w t => scaledSphereWord J w (W t)) (fun w t => scaledSphereWord J w (G t))
  velocity_word : ∀ w : Word, w.length ≤ m - 3 → ∀ t ∈ Icc a b, ∀ x : UnitSphere,
    scaledSphereWord J w (fun y => r t + W t y) x =
      outerSlowVelocityWord r (fun w t => scaledSphereWord J w (W t)) w t x
  mass_word : ∀ w : Word, w.length ≤ m - 3 → ∀ t ∈ Icc a b, ∀ x : UnitSphere,
    scaledSphereWord J w (fun y => outgoingSlowA ε c₀ t (r t + W t y)) x =
      outerSlowMassWord (ε ^ 2 * c₀) r (fun w t => scaledSphereWord J w (W t)) w t x
  potential_word : ∀ f : Space → ℝ, ContDiff ℝ ∞ f → ∀ (c : ℝ) (w : Word), w.length ≤ m - 3 →
    ∀ t ∈ Icc a b, ∀ x : UnitSphere,
    scaledSphereWord J w (fun y : UnitSphere => f y + c + G t y) x =
      scaledAngularWord J w f (x : Space) + (if w.isEmpty then c else 0) +
        scaledSphereWord J w (G t) x
  equation : ∀ t ∈ Icc a b, ∀ x ∈ D,
    let V (s : ℝ) := r s + W s x
    let Q := (S₀ x + ε ^ 2 * Γ - ((J ^ 2)⁻¹ / 2) * sphereLaplacian (G t) x) /
      outgoingSlowA ε c₀ t (V t)
    1 / 2 ≤ V t ∧ t / 2 ≤ outgoingSlowA ε c₀ t (V t) ∧ outgoingSlowA ε c₀ t (V t) ≤ 2 * t ∧
    HasDerivWithinAt V Q (Icc a b) t ∧
    Γ / 4 * ε ^ 2 / t ≤ Q ∧ Q ≤ (9 * Γ / 4) * ε ^ 2 / t
  word_le : ∀ w : Word, w.length ≤ m - 3 → ∀ t ∈ Icc a b, ∀ x : UnitSphere,
    ‖scaledSphereWord J w (W t) x‖ ≤ 268 * ε ^ (2 + (1 / 256 : ℝ) / 2) ∧
    ‖scaledSphereWord J w (G t) x‖ ≤ 268 * ε ^ (2 + (1 / 256 : ℝ) / 2)
  velocity_sub_one_le : ∀ t ∈ Icc a b, ∀ x : UnitSphere,
    |r t + W t x - 1| ≤ C * ε ^ 2 * (1 + Real.log R₀ + Real.log (t / a))
  mixed_le : ∀ j (w : Word), 0 < j + w.length → j + w.length ≤ m - 5 → ∀ t ∈ Icc a b, ∀ x ∈ D,
    |iteratedDerivWithin j (fun s =>
      scaledSphereWord J w (fun y => r s + W s y) x) (Icc a b) t| ≤ C * ε ^ 2 / t ^ j

/-- Lemma 4.7 on one disk, for a reference velocity `r` which solves `A r' = ε² Γ` on `[a, b]`, `a =
ε² R₀`, `b ≤ 3 / 2`, with the logarithmic bound of constant `K`. The hypotheses on the data are
(4.34): on the enlarged disk the velocity trace differs from `r a` by `M ε ^ (2 + 1 / 256)` and `Δ_y
Gi` differs from `-2 A_* ε²` by the same order, through `m` divided rotations. The constant `C` is
independent of `ε`, `J`, `c₀`, the center, the reference and the data. The time coefficient is at
least `5 t / 8` and the rate at most `(9 Γ / 5) ε² / t` on the disk. -/
theorem eventually_exists_outerSlowDisk_of_reference
    {m : ℕ} (hm : 8 ≤ m) {R₀ Γ K M Rcap : ℝ}
    (hR₀ : 1 ≤ R₀) (hΓ : 0 < Γ) (hK : 0 ≤ K) (hM : 0 ≤ M) (hcap₀ : 0 < Rcap)
    (hmass : 4 * K * (1 + Real.log R₀) ≤ R₀) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {J b c₀ : ℝ}, 4 ≤ J →
      Rcap + 2 ≤ J / 2 → (Real.pi / 2) ^ 3 / 24 * (Rcap + 1) ^ 3 ≤ J ^ 2 / 2 →
      ∀ (p : UnitSphere) {U : Set Space}, IsOpen U →
      (∀ y : UnitSphere, J * sphericalArc y p < Rcap + 2 → (y : Space) ∈ U) →
      ∀ (Ri Gi : Space → ℝ) (Astar : ℝ), ContDiffOn ℝ ∞ Ri U → ContDiffOn ℝ ∞ Gi U →
      let a := ε ^ 2 * R₀
      let S (x : UnitSphere) := -(J ^ 2)⁻¹ * sphericalLaplaceAt Gi (x : Space) / 2 - Astar * ε ^ 2
      let D := {x : UnitSphere | J * sphericalArc x p < Rcap}
      a < b → b ≤ 3 / 2 →
      ∀ (r : ℝ → ℝ), ContDiff ℝ ∞ r →
      (∀ t ∈ Icc a b, 3 / 4 ≤ r t ∧ deriv r t = ε ^ 2 * Γ / outgoingSlowA ε c₀ t (r t) ∧
        |r t - 1| + |outgoingSlowA ε c₀ t (r t) - t| ≤
          K * ε ^ 2 * (1 + Real.log R₀ + Real.log (t / a))) →
      (∀ (x : UnitSphere) (w : Word), J * sphericalArc x p < Rcap + 2 → w.length ≤ m →
        |scaledAngularWord J w (fun y => Ri y - r a) (x : Space)| ≤
          M * ε ^ (2 + 1 / 256 : ℝ) ∧
        |scaledAngularWord J w (fun y =>
          -(J ^ 2)⁻¹ * sphericalLaplaceAt Gi y / 2 - Astar * ε ^ 2) (x : Space)| ≤
          M * ε ^ (2 + 1 / 256 : ℝ)) →
      ∃ (W G : ℝ → C(UnitSphere, ℝ)) (S₀ : Space → ℝ),
        OuterSlowDisk ε Γ c₀ C R₀ J a b m D Ri S r W G S₀ ∧
        ∀ t ∈ Icc a b, ∀ x ∈ D, 5 / 8 * t ≤ outgoingSlowA ε c₀ t (r t + W t x) ∧
          ∃ q, HasDerivWithinAt (fun s => r s + W s x) q (Icc a b) t ∧
            q ≤ 9 * Γ / 5 * ε ^ 2 / t := by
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
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ^ ν < min (Γ / (4 * C)) ((3 / 64) / 268) :=
    htend.eventually (gt_mem_nhds (lt_min (div_pos hΓ (by positivity)) (by norm_num)))
  filter_upwards [eventually_mem_nhdsWithin, hsolve, hsmall,
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with ε hε hsolve hsmall hε₁
  intro J b c₀ hJ harea hscale p U hU hUcollar Ri Gi Astar hRi hGi a S D hab hb r hr href hdata
  have hεpos : 0 < ε := hε
  have hJpos : 0 < J := by linarith only [hJ]
  have haε : ε ^ 2 ≤ a := le_mul_of_one_le_right (sq_nonneg _) hR₀
  have ha : 0 < a := (sq_pos_of_pos hεpos).trans_le haε
  obtain ⟨f, S₀, _, hf, hS₀, _, _, heq, hnorm⟩ :=
    hcut (by linarith only [hJ]) hεpos hM harea hscale p hU hUcollar Ri Gi (r a) Astar hRi hGi hdata
  have hquarter (t : ℝ) (ht : t ∈ Icc a b) :=
    outgoingSlow_reference_quarter_of_log_bound hεpos hR₀ hK hmass ht.1
      ((le_add_of_nonneg_left (abs_nonneg _)).trans (href t ht).2.2)
  have hrate (t : ℝ) (ht : t ∈ Icc a b) : ε ^ 2 * Γ / (2 * t) ≤ deriv r t ∧
      deriv r t ≤ 4 / 3 * Γ * ε ^ 2 / t := by
    have htpos := ha.trans_le ht.1
    obtain ⟨h₁, h₂⟩ := abs_le.mp (hquarter t ht)
    have hk : 0 ≤ ε ^ 2 * Γ := mul_nonneg (sq_nonneg _) hΓ.le
    rw [(href t ht).2.1]
    refine ⟨div_le_div_of_nonneg_left hk (by linarith only [h₁, htpos])
      (by linarith only [h₂, htpos]), ?_⟩
    calc
      _ ≤ ε ^ 2 * Γ / (3 / 4 * t) := div_le_div_of_nonneg_left hk (by positivity)
        (by linarith only [h₁])
      _ = _ := by
        field_simp
  have href' (t : ℝ) (ht : t ∈ Icc a b) :
      3 / 4 ≤ r t ∧ |deriv r t| ≤ (2 * Γ) * ε ^ 2 / t ∧
        |outgoingSlowA ε c₀ t (r t) - t| ≤ K * ε ^ 2 * (1 + Real.log R₀ + Real.log (t / a)) := by
    have htpos := ha.trans_le ht.1
    have hderivpos : 0 ≤ deriv r t := (div_nonneg (by positivity) (by positivity)).trans (hrate t ht).1
    refine ⟨(href t ht).1, ?_, (le_add_of_nonneg_left (abs_nonneg _)).trans (href t ht).2.2⟩
    rw [abs_of_nonneg hderivpos]
    refine (hrate t ht).2.trans (div_le_div_of_nonneg_right ?_ htpos.le)
    exact mul_le_mul_of_nonneg_right (by linarith only [hΓ]) (sq_nonneg _)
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
      |W t x| ≤ (3 / 64) * t := by
    have hE : (268 : ℝ) * ε ^ ν ≤ 3 / 64 := by
      have hh := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 268)).1
        (hsmall.trans_le (min_le_right _ _))
      exact (mul_comm (268 : ℝ) (ε ^ ν)).le.trans hh.le
    calc
      _ ≤ 268 * ε ^ (2 + ν) := by
        simpa only [scaledSphereWord, Real.norm_eq_abs] using
          (hwords [] (Nat.zero_le _) t ht x).1
      _ = (268 * ε ^ ν) * ε ^ 2 := by rw [Real.rpow_add hεpos, Real.rpow_two]; ring
      _ ≤ (3 / 64) * ε ^ 2 := mul_le_mul_of_nonneg_right hE (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (haε.trans ht.1) (by norm_num)
  have hpos (t : ℝ) (ht : t ∈ Icc a b) (x : UnitSphere) :
      1 / 2 ≤ r t + W t x ∧ 5 / 8 * t ≤ outgoingSlowA ε c₀ t (r t + W t x) := by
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
    have hA : |outgoingSlowA ε c₀ t (r t + W t x) - outgoingSlowA ε c₀ t (r t)| ≤ t / 8 := by
      rw [he, abs_div, abs_neg, abs_of_pos hprodpos]
      calc
        _ ≤ ((3 / 64) * t) / (3 / 8) :=
          div_le_div₀ (mul_nonneg (by norm_num) (ha.trans_le ht.1).le) hW (by norm_num) hprod
        _ = _ := by ring
    linarith only [(abs_le.mp hA).1, (abs_le.mp (hquarter t ht)).1]
  have hpos' (t : ℝ) (ht : t ∈ Icc a b) (x : UnitSphere) :
      1 / 2 ≤ r t + W t x ∧ t / 2 ≤ outgoingSlowA ε c₀ t (r t + W t x) :=
    ⟨(hpos t ht x).1, by linarith only [(hpos t ht x).2, ha.trans_le ht.1]⟩
  have hpde (t : ℝ) (ht : t ∈ Icc a b) (x : UnitSphere) (hx : x ∈ D) :
      let V (s : ℝ) := r s + W s x
      let Q := (S₀ x + ε ^ 2 * Γ - ((J ^ 2)⁻¹ / 2) * sphereLaplacian (G t) x) /
        outgoingSlowA ε c₀ t (V t)
      HasDerivWithinAt V Q (Icc a b) t ∧ Γ / 4 * ε ^ 2 / t ≤ Q ∧ Q ≤ 9 * Γ / 5 * ε ^ 2 / t := by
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
      have hrl := (hrate t ht).1
      calc
        _ = ε ^ 2 * Γ / (2 * t) + -(Γ / 4 * ε ^ 2 / t) := by ring
        _ ≤ _ := add_le_add hrl hl
    · have hu := (abs_le.mp (hqbd.trans
        (div_le_div_of_nonneg_right hCpow (ha.trans_le ht.1).le))).2
      have hru := (hrate t ht).2
      calc
        _ ≤ 4 / 3 * Γ * ε ^ 2 / t + Γ / 4 * ε ^ 2 / t := add_le_add hru hu
        _ = 19 / 12 * Γ * (ε ^ 2 / t) := by ring
        _ ≤ 9 / 5 * Γ * (ε ^ 2 / t) := mul_le_mul_of_nonneg_right (by linarith only [hΓ])
          (div_nonneg (sq_nonneg _) (ha.trans_le ht.1).le)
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
    hpos' (fun t ht x hx => (hpde t ht x hx).1)
  have hzc n := HasDerivWithinAt.continuousOn (hz n).2.2.2.1
  refine ⟨W, G, S₀, ⟨hr, hG, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hwords, ?_, ?_⟩,
    fun t ht x hx => ⟨(hpos t ht x).2, _, (hpde t ht x hx).1, (hpde t ht x hx).2.2⟩⟩
  · intro x hx
    rw [hinit (by rwa [hcap])]
    change r a + f x = Ri x
    rw [(heq x (show J * sphericalArc x p < Rcap from hx).le).1]
    ring
  · exact fun x hx => (heq x (show J * sphericalArc x p < Rcap from hx).le).2
  · exact outerSlowWordSystem_of_trials hJpos ha hr hS₀ hDopen
      (fun n => (hz n).2.2.2.1) (fun w hw => hconv w hw) hpos' (fun t ht x hx => (hpde t ht x hx).1)
  · intro w hw t ht x
    have h := scaledSphereWord_outerSlow_add_of_trials hJpos (fun n => (hzc n).fst)
      (fun w hw => (hconv w hw).1) (contDiff_const (c := (0 : ℝ))) (r t) hw ht x
    simp only [zero_add] at h
    rw [h, outerSlowVelocityWord]
    have h₀ : scaledAngularWord J w (fun _ => (0 : ℝ)) (x : Space) = 0 := by
      simpa only [mul_zero, zero_mul] using congrFun (scaledAngularWord_const_mul J 0 w
        (contDiff_const (c := (0 : ℝ)))) (x : Space)
    rw [h₀, zero_add]
  · exact fun w hw t ht x => scaledSphereWord_outerSlow_mass_of_trials hJpos (fun n => (hzc n).fst)
      (fun w hw => (hconv w hw).1) hr.continuous
      (fun t ht x => ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hpos t ht x).1).ne') hw ht x
  · exact fun f hf c w hw t ht x => scaledSphereWord_outerSlow_add_of_trials hJpos
      (fun n => (hzc n).snd) (fun w hw => (hconv w hw).2) hf c hw ht x
  · intro t ht x hx
    have hx' : x ∈ physicalRoundDisk p J ρ := by rwa [hcap]
    refine ⟨(hpos' t ht x).1, (hpos' t ht x).2, (hclass t ht x hx').2.2.1, (hpde t ht x hx).1,
      (hpde t ht x hx).2.1, (hpde t ht x hx).2.2.trans ?_⟩
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hΓ])
      (sq_nonneg _)) (ha.trans_le ht.1).le
  · intro t ht x
    have hratio : 1 ≤ t / a := (le_div_iff₀ ha).2 (by simpa only [one_mul] using ht.1)
    have hlog := Real.log_nonneg hratio
    have hlog₀ := Real.log_nonneg hR₀
    have hL : 1 ≤ 1 + Real.log R₀ + Real.log (t / a) := by linarith only [hlog, hlog₀]
    have hrb : |r t - 1| ≤ K * ε ^ 2 * (1 + Real.log R₀ + Real.log (t / a)) :=
      (le_add_of_nonneg_right (abs_nonneg _)).trans (href t ht).2.2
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
  · intro j w hp hw t ht x hx
    exact (hWnorm j w hp hw t ht x hx).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) (pow_nonneg (ha.trans_le ht.1).le _))

end NLW
