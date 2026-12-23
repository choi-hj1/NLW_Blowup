module

public import NLW.Acoustic.SeedModalPhysicalSolve
public import NLW.Radial.BasicBCloseConnectActualClock

import NLW.Radial.BallRadialCutoff
import NLW.Radial.OuterCoefficientExtension
import all NLW.Radial.JoinedPhysicalCoreLinear
import all NLW.Radial.JoinedPhysicalCompletion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The joined energy estimate for the actual radial shoots

Section 5.2, Proposition 5.4 and Section 5.4, (5.40). For the actual radial solution and all small
`ε`, finite real superpositions of the matched Dirichlet shoots are bounded by their physical
sources with the loss `ε ^ (-51)`. The constant is chosen before `ε`, the exponent and the index
set.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

private theorem exists_basicBConnect_cutoff :
    ∃ (ψ : ℝ → ℝ) (M : ℝ), 2 ≤ M ∧ ContDiff ℝ ∞ ψ ∧ Monotone ψ ∧ (∀ x, ψ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ≤ 1, ψ x = 0) ∧ (∀ x ≥ 2, ψ x = 1) ∧ (∀ x, |deriv ψ x| ≤ M) ∧
      ∀ x, |deriv (deriv ψ) x| ≤ M := by
  obtain ⟨D₁, _, hD₁⟩ := exists_abs_iteratedDeriv_ballRadialCutoff_le 1
  obtain ⟨D₂, _, hD₂⟩ := exists_abs_iteratedDeriv_ballRadialCutoff_le 2
  let e := Real.exp (-1)
  have hlog : Real.log e⁻¹ ^ 2 = 1 := by
    simp only [e, Real.log_inv, Real.log_exp, neg_neg, one_pow]
  have hL : 0 < Real.log e⁻¹ ^ 2 := by rw [hlog]; exact one_pos
  let f := ballRadialCutoff e
  have hd : deriv (fun x => f (x - 3)) = fun x => deriv f (x - 3) :=
    funext fun x => deriv_comp_sub_const _ _ _
  refine ⟨fun x => f (x - 3), max 2 (max D₁ D₂), le_max_left _ _,
    (contDiff_ballRadialCutoff e).comp (contDiff_id.sub contDiff_const),
    fun x y h => monotone_ballRadialCutoff e (sub_le_sub_right h 3),
    fun x => ballRadialCutoff_mem_Icc e _, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ballRadialCutoff_eq_zero hL (by rw [hlog]; linarith only [hx])
  · intro x hx
    exact ballRadialCutoff_eq_one hL (by rw [hlog]; linarith only [hx])
  · intro x
    have h := hD₁ e (x - 3)
    rw [hlog, iteratedDeriv_one, inv_one, one_pow, mul_one] at h
    rw [hd]
    exact h.trans ((le_max_left _ _).trans (le_max_right _ _))
  · intro x
    have h := hD₂ e (x - 3)
    rw [hlog, iteratedDeriv_succ, iteratedDeriv_one, inv_one, one_pow, mul_one] at h
    rw [hd, deriv_comp_sub_const]
    exact h.trans ((le_max_right _ _).trans (le_max_right _ _))

private theorem eventually_mul_pow_le {A B : ℝ} (hB : 0 < B) (n : ℕ) (hn : n ≠ 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, A * ε ^ n ≤ B := by
  have h : Tendsto (fun ε : ℝ => A * ε ^ n) (𝓝[>] 0) (𝓝 0) := by
    have := ((continuous_const.mul (continuous_pow n)).tendsto (0 : ℝ)
      (f := fun ε : ℝ => A * ε ^ n))
    rw [zero_pow hn, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact (h.eventually (gt_mem_nhds hB)).mono fun _ h => h.le

/-- Section 5.2, Proposition 5.4 for the actual background. The energy of a finite family of matched
Dirichlet shoots is at most `M ε ^ (-51)` times the unweighted norm of its physical source. The
constant `M` depends only on `ℓ` and the index type, and is fixed before `ε`. -/
theorem exists_eventually_actualShoot_energy_le {ι : Type*} {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, 0 < α → α ≤ ε ^ 5 / 100 →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
      ∀ v : ℝ → ℝ, IsActualRadialSlope α v →
      let c := radialOuterCoefficients ε ℓ α v
      let R := radialXi α (ε ^ 2 * ℓ) (radialCut ε)
      let S := radialOuterRadius ε ℓ α
      let a := -3 * radialCut ε / ε
      ∀ (s : Finset ι) {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ} {Y : ι → Space → ℝ}
        {h g : ι → ℝ → ℂ}
        (f : ∀ i, PhysicalJoinedDirichletMode c.eps α a R c.K S v c (m i) Ω (l i) (Y i) (h i) (g i))
        (hY : ∀ i, IsSolidHarmonic (l i) (Y i)) (_ : ∀ i, ContDiffOn ℝ ∞ (h i) (Icc (-R) R))
        (hg : ∀ i, ContinuousOn (g i) (Icc a c.xc)) (hR : 0 < R) (ha : a < c.xc)
        (hP : ∀ x ∈ Icc a c.xc, DifferentiableAt ℝ c.P x ∧ c.P x ≠ 0)
        (hu : ∀ i, ContinuousOn (fun x => (radialA α (v x) : ℂ) * (x : ℂ) ^ l i * h i x) (Icc 0 R)),
        ‖joinedPhysicalFiniteEnergy f (fun i => (hY i).contDiff) s hR ha hP‖ ≤
          M * ε ^ (-51 : ℝ) * ‖joinedPhysicalModalSource s S m Y
            (fun i x => (radialA α (v x) : ℂ) * (x : ℂ) ^ l i * h i x) g
            (fun i _ => (hY i).contDiff.continuous) (fun i _ => hu i) (fun i _ => hg i)‖ := by
  obtain ⟨D, hD, hEstimate⟩ := physicalJoinedModal_energy_le (ι := ι)
  obtain ⟨Cρ, hCρ, hclock⟩ := exists_eventually_isActualRadialClock
  obtain ⟨ψ, Lψ, hLψ, hψs, hψmono, hψrange, hψzero, hψone, hψL, hψ₂L⟩ :=
    exists_basicBConnect_cutoff
  let a₀ := Real.exp (-2) * ℓ
  let c₀ := min 1 (ℓ / 16)
  have ha₀ : 0 < a₀ := by positivity
  have hc₀ : 0 < c₀ := lt_min one_pos (by positivity)
  let C := 32 + Real.exp 2 + a₀⁻¹ + Cρ
  let L := 32 * Cρ * √3 * (9 * (2 * c₀)⁻¹ + 1) * C ^ 3
  refine ⟨(64 * C ^ 3 + 14) * (8 * (L + 2)), by positivity, ?_⟩
  have hloglarge : ∀ᶠ ε : ℝ in 𝓝[>] 0, 4 ≤ Real.log ε⁻¹ :=
    (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).eventually_ge_atTop 4
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num),
    hclock hℓ, eventually_radialOuterCoefficients hℓ, hloglarge,
    eventually_mul_pow_le (A := 4 * (24 * Real.exp 1) ^ 2) (B := 1 / 32) (by norm_num) 2 two_ne_zero,
    eventually_mul_pow_le (A := (24 * Real.exp 1) * (2 * c₀)⁻¹) (B := 1 / 5) (by norm_num) 2
      two_ne_zero,
    eventually_mul_pow_le (A := D * (2 * c₀)⁻¹) (B := 1 / 20) (by norm_num) 1 one_ne_zero]
    with ε hε hε₂ hclockε houter hlog hpot hZ hDsmall
  intro α hα hαsmall hround v hv c R S a s m Ω l Y h g f hY hh hg hR ha hP hu
  have hε : 0 < ε := hε
  have hε₁ : ε ≤ 1 := hε₂.2.le.trans (by norm_num)
  have hαhalf : α < 1 / 2 := by
    have h5 : ε ^ 5 ≤ 1 := pow_le_one₀ hε.le hε₁
    linarith only [hαsmall, h5]
  have hL₀ : 0 < ε ^ 2 * ℓ := mul_pos (pow_pos hε _) hℓ
  obtain ⟨ξ, q, rc, H⟩ := hclockε α hα hαsmall hround v hv
  obtain ⟨-, -, hlam, hK, hlamK, -, hlength, -, -, -, hk, hB, hcoeff, hphys⟩ :=
    houter α hα hαhalf hround (abs_log_rounded_radial_scale_sub_inv_le hα hαhalf hL₀ hround)
      v hv.smooth hv.equation hv.compare
  have hKpos : 0 < c.K := zero_lt_one.trans_le hK
  have hxc : c.xc ∈ Icc ((1 / 2 - 1) / ε) c.xc := by
    refine ⟨div_le_div_of_nonneg_right ?_ hε.le, le_rfl⟩
    change 1 / 2 - 1 ≤ radialCut ε - 1
    have : 1 ≤ radialCut ε := hK
    linarith only [this]
  have hκ : 1 + ε * c.xc = radialCut ε := by
    change 1 + ε * ((radialCut ε - 1) / ε) = radialCut ε
    field_simp
    ring
  have hseam := hphys _ hxc
  dsimp only at hseam
  rw [hκ] at hseam
  obtain ⟨hPc, hbc, hqc⟩ := hseam
  have hSpos : 0 < S := div_pos (Real.sinh_pos_iff.mpr H.unit_radius_pos) hε
  have hSJ : S ^ 2 * ε ^ 2 = Real.sinh (radialXi α (ε ^ 2 * ℓ) 1) ^ 2 := by
    change (Real.sinh (radialXi α (ε ^ 2 * ℓ) 1) / ε) ^ 2 * ε ^ 2 = _
    field_simp
  have hxcmem : c.xc ∈ Icc a c.xc := ⟨ha.le, le_rfl⟩
  have hden (y : ℝ) : 1 - v y ^ 2 ≠ 0 := (H.coefficient y).1.ne'
  have hA (y : ℝ) : radialA α (v y) ≠ 0 := (H.coefficient y).2.1.ne'
  have hAs : ContDiff ℝ ∞ (fun s => radialA α (v (ξ s))) :=
    ((contDiff_const.sub (contDiff_const.mul (hv.smooth.pow 2))).div
      (contDiff_const.sub (hv.smooth.pow 2)) hden).comp H.smooth
  have hξpos (r : ℝ) (hr : 0 < r) : 0 < ξ r := by
    rw [← H.zero]
    exact H.strictMono hr
  have hlamKeq : c.lam * c.K = ε ^ (1 / 64 : ℝ) := joined_lam_mul_K ε hε
  let e : UnitSphere := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hsmooth1 : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  obtain ⟨_, hF, hX, hU, hW, hG, _, hnorm⟩ := hEstimate s (α := α) (a := a) (R := R) (Rstar := S)
    (rc := rc) (T := rc + 1) (v := v) (ξ := ξ) (q := q) (c := c) f hε hY hh hα hR
    ⟨H.time_pos, lt_add_one _⟩ hv.smooth hv.odd H.smooth H.zero H.seam
    (fun r hr => hξpos r hr.1) (H.strictMono.strictMonoOn _)
    (fun r hr => ⟨(neg_nonpos.mpr hR.le).trans (H.zero ▸ H.strictMono.monotone hr.1),
      (H.strictMono.monotone hr.2).trans_eq H.seam⟩)
    (fun y _ => hden y) (fun y _ => hA y) (fun r _ => hden (ξ r)) (fun r _ => H.hasDerivAt r)
    (fun r hr => hv.ode _ (hξpos r hr.1)) H.remainder_smooth
    (fun u hu => H.remainder_eq u hu.1) ha (fun x hx => (hP x hx).2)
    (fun x hx => (hcoeff x hx).1.of_le hsmooth1) (fun x hx => (hcoeff x hx).2.1.of_le hsmooth1)
    (fun x hx => (hcoeff x hx).2.2.1.of_le hsmooth1) hg hPc hSpos e
    (gap := ε ^ 4 / 1000) (c₀ := c₀) (a₀ := a₀) (Cρ := Cρ) (Lψ := Lψ) (ψ := ψ)
    (γ₀ := joinedClockRate ε (radialConjugationB α) ξ (fun s => radialA α (v (ξ s))))
    hψs (contDiff_joinedClockRate H.smooth hAs) hε₂.2.le hlog rfl
    (congrArg (fun t : ℝ => ε ^ t) (by norm_num)) hlamK hlength hk hB
    (fun x hx => ⟨(hcoeff x hx).2.2.2.2.2.2.1, (hcoeff x hx).2.2.2.2.2.2.2.1⟩)
    (fun x hx => ⟨le_trans (by positivity) (hcoeff x hx).2.2.2.1, (hcoeff x hx).2.2.2.2.1⟩)
    (fun x hx => (hcoeff x hx).2.2.2.2.2.1) (fun x hx => (hcoeff x hx).2.2.2.2.2.2.2.2.1)
    (by positivity) ((hcoeff _ hxcmem).2.2.2.2.2.2.2.2.2.2.2.2 _ le_rfl).1
    (fun x hx => ((hcoeff x hx).2.2.2.2.2.2.2.2.2.2.2.2 _ le_rfl).2) rfl rfl
    (by
      change radialA α (v (ξ rc)) / Real.sinh (ξ rc) ^ 2 * S ^ 2 * ε ^ 2 / c.P c.xc = c.b c.xc
      rw [H.seam, mul_assoc, hSJ]
      exact hbc.symm)
    (by
      change c.q c.xc = ε ^ 2 * radialConjugationQ α (v (ξ rc)) (ξ rc) / (4 * c.P c.xc)
      rw [H.seam]
      exact hqc)
    hαsmall hc₀ (hcoeff _ hxcmem).2.2.2.1 H.two_le_seam H.hasDerivAt
    (fun r => (H.coefficient (ξ r)).2.1)
    (fun r hr => ⟨(H.coefficient (ξ r)).2.2, (H.deriv_coefficient r hr.1).1,
      (H.deriv_coefficient r hr.1).2.trans hLψ⟩)
    (fun r hr => H.center r hr.1) ha₀ H.lower hψmono hψrange hψzero hψone
    (le_trans (by norm_num) hLψ) hψL hψ₂L H.rate_antitone
    (joinedClockRate_of_le (by rw [H.zero]; norm_num)) (fun x hx => joinedClockRate_of_ge hx)
    H.strip hCρ
    (fun r hr => ⟨by
        have h := hv.bounds _ (hξpos r hr.1)
        rw [abs_of_pos h.1]
        linarith only [h.2, hα], by
        rw [hlamKeq]
        exact H.weight r hr⟩)
    hpot hZ (by rw [pow_one] at hDsmall; exact hDsmall)
  have hsrc := norm_joinedPhysicalModalSource s (a := a) (b := c.xc) S m Y
    (fun i x => (radialA α (v x) : ℂ) * (x : ℂ) ^ l i * h i x) g
    (fun i _ => (hY i).contDiff.continuous) (fun i _ => hu i) (fun i _ => hg i)
  change ‖joinedPhysicalFiniteEnergy f (fun i => (hY i).contDiff) s hR ha hP‖ ≤ _ at hnorm
  rw [hsrc]
  exact hnorm

private theorem exists_enumeration {J : Type*} (s : Finset J) (hs : s.Nonempty) :
    ∃ e : ℕ → J, ∀ {E : Type} [AddCommMonoid E] (F : J → E),
      ∑ k ∈ Finset.range s.card, F (e k) = ∑ i ∈ s, F i := by
  obtain ⟨i₀, hi₀⟩ := hs
  let φ := s.equivFin.symm
  refine ⟨fun k => if h : k < s.card then φ ⟨k, h⟩ else i₀, ?_⟩
  intro E _ F
  rw [Finset.sum_range]
  simp only [Fin.is_lt, dite_true, Fin.eta]
  rw [Equiv.sum_comp φ (fun i => F i)]
  exact Finset.sum_coe_sort s F

private theorem joinedPhysicalModalSource_singleton_comp {J : Type*} (e : ℕ → J) (k : ℕ)
    {R a b : ℝ} (S : ℝ) (m : J → ℤ × ℤ) (Y : J → Space → ℝ) (u g : J → ℝ → ℂ)
    (hY : ∀ i, Continuous (Y i)) (hu : ∀ i, ContinuousOn (u i) (Icc 0 R))
    (hg : ∀ i, ContinuousOn (g i) (Icc a b)) :
    joinedPhysicalModalSource {k} S (fun j => m (e j)) (fun j => Y (e j)) (fun j => u (e j))
        (fun j => g (e j)) (fun j _ => hY (e j)) (fun j _ => hu (e j)) (fun j _ => hg (e j)) =
      joinedPhysicalModalSource {e k} S m Y u g (fun i _ => hY i) (fun i _ => hu i)
        (fun i _ => hg i) := by
  unfold joinedPhysicalModalSource
  apply congrArg (WithLp.toLp 1)
  refine Prod.ext (congrArg (ContinuousMap.toLp 2 (ballForcingMeasure R 1) ℝ) ?_)
    (congrArg (ContinuousMap.toLp 2 (shellForcingMeasure a b S 1) ℝ) ?_)
  · ext z
    simp only [ContinuousMap.coe_mk, joinedModalTrace, Finset.sum_singleton]
  · ext z
    simp only [ContinuousMap.coe_mk, joinedModalTrace, Finset.sum_singleton]

/-- Section 5.4, (5.40) at the base background. The compatible jets of the matched Dirichlet shoots
satisfy the basic estimate for every finite real superposition, with the loss `ε ^ (-51)`. The
constant is chosen before `ε`, the exponent, the frequencies and the index set of the shoots. -/
theorem exists_eventually_actualShoot_jet_superposition_le {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, 0 < α → α ≤ ε ^ 5 / 100 →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
      ∀ v : ℝ → ℝ, IsActualRadialSlope α v →
      let c := radialOuterCoefficients ε ℓ α v
      let S := radialOuterRadius ε ℓ α
      ∀ {R a : ℝ}, R = radialXi α (ε ^ 2 * ℓ) (radialCut ε) → a = -3 * radialCut ε / ε →
      ∀ {J : Type*} [DecidableEq J] {m : J → ℤ × ℤ} {Ω : ℝ × ℝ} {l : J → ℕ}
        {Y : J → Space → ℝ} {h g : J → ℝ → ℂ}
        (f : ∀ i, PhysicalJoinedDirichletMode c.eps α a R c.K S v c (m i) Ω (l i) (Y i) (h i) (g i))
        (hY : ∀ i, IsSolidHarmonic (l i) (Y i)) (hh : ∀ i, ContDiffOn ℝ ∞ (h i) (Icc (-R) R))
        (he : ∀ i, Function.Even (h i)) (hg : ∀ i, ContinuousOn (g i) (Icc a c.xc))
        (hR : 0 < R) (ha : a < c.xc)
        (_ : ∀ x ∈ Icc a c.xc, DifferentiableAt ℝ c.P x ∧ c.P x ≠ 0)
        (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v) (hden : ∀ x ∈ Icc (-R) R, 1 - v x ^ 2 ≠ 0)
        (hA : ∀ x ∈ Icc (-R) R, radialA α (v x) ≠ 0)
        (hA₀ : ContinuousOn (fun x => (radialA α (v x) : ℂ)) (Icc 0 R))
        (hh₀ : ∀ i, ContinuousOn (h i) (Icc 0 R)) (w : J →₀ ℝ),
        ‖joinedModalSuperposition (fun i =>
            ((f i).toJoinedSmoothJetMode hR (hY i) hv ho hden hA (hh i) (he i)).jet c.eps Ω S hR ha)
            w‖ ≤
          M * ε ^ (-51 : ℝ) * ‖joinedModalSuperposition (joinedPhysicalModeSource (S := S) m l Y h g
            (fun i => (hY i).contDiff.continuous) hA₀ hh₀ hg) w‖ := by
  classical
  obtain ⟨M, hM, hbound⟩ := exists_eventually_actualShoot_energy_le (ι := ℕ) hℓ
  refine ⟨M, hM, ?_⟩
  filter_upwards [hbound, self_mem_nhdsWithin] with ε hε hpos
  have hpos : 0 < ε := hpos
  intro α hα hαsmall hround v hslope c S R a hRe hae
  subst hRe
  subst hae
  let R := radialXi α (ε ^ 2 * ℓ) (radialCut ε)
  let a := -3 * radialCut ε / ε
  intro J inst m Ω l Y h g f hY hh he hg hR ha hP hv ho hden hA hA₀ hh₀ w
  let jet := fun i =>
    ((f i).toJoinedSmoothJetMode hR (hY i) hv ho hden hA (hh i) (he i)).jet c.eps Ω S hR ha
  let source := joinedPhysicalModeSource (S := S) m l Y h g
    (fun i => (hY i).contDiff.continuous) hA₀ hh₀ hg
  change ‖∑ i ∈ w.support, w i • jet i‖ ≤ M * ε ^ (-51 : ℝ) * ‖∑ i ∈ w.support, w i • source i‖
  rcases w.support.eq_empty_or_nonempty with hs | hs
  · rw [hs, Finset.sum_empty, Finset.sum_empty, norm_zero, norm_zero, mul_zero]
  obtain ⟨e, hsum⟩ := exists_enumeration w.support hs
  rw [← hsum (fun i => w i • jet i), ← hsum (fun i => w i • source i)]
  let F := fun (i : J) (x : ℝ) => (radialA α (v x) : ℂ) * (x : ℂ) ^ l i * h i x
  have hF (i : J) : ContinuousOn (F i) (Icc 0 R) :=
    (hA₀.mul (Complex.continuous_ofReal.pow _).continuousOn).mul (hh₀ i)
  let fe := fun k => f (e k)
  let fw := fun k => (fe k).const_mul (w (e k) : ℂ) hR hv ho hden hA (hY (e k)) (hh (e k))
    (he (e k)) ha (fun x hx => (hP x hx).2)
  have hfactor : (fun k x => (radialA α (v x) : ℂ) * (x : ℂ) ^ l (e k) *
      ((w (e k) : ℂ) * h (e k) x)) = fun k x => (w (e k) : ℂ) * F (e k) x := by
    funext k x
    dsimp only [F]
    ring
  have h := hε α hα hαsmall hround v hslope (Finset.range w.support.card) fw
    (fun k => hY (e k)) (fun k => contDiffOn_const.mul (hh (e k)))
    (fun k => (hg (e k)).const_mul _) hR ha hP
    (fun k => by
      rw [show (fun x : ℝ => (radialA α (v x) : ℂ) * (x : ℂ) ^ l (e k) *
        ((w (e k) : ℂ) * h (e k) x)) = fun x => (w (e k) : ℂ) * F (e k) x from
          congrFun hfactor k]
      exact (hF (e k)).const_mul _)
  have henergy := joinedPhysicalFiniteEnergy_sum_smul fe (fun k => (hY (e k)).contDiff)
    (Finset.range w.support.card) (fun k => w (e k)) hR ha hP hv ho hden hA
    (fun k => hY (e k)) (fun k => hh (e k)) (fun k => he (e k))
  dsimp only at henergy
  have hjet (k : ℕ) : joinedPhysicalFiniteEnergy fe (fun k => (hY (e k)).contDiff) {k} hR ha hP =
      jet (e k) :=
    joinedPhysicalFiniteEnergy_singleton_eq_jet fe (fun k => hY (e k)) hR ha hv ho hden hA
      (fun k => hh (e k)) (fun k => he (e k)) hP k
  simp only [hjet] at henergy
  have hsource := source_sum_smul (Finset.range w.support.card) (fun k => w (e k)) (a := a)
    (b := c.xc) S (fun k => m (e k)) (fun k => Y (e k)) (fun k => F (e k)) (fun k => g (e k))
    (fun k => (hY (e k)).contDiff.continuous) (fun k => hF (e k)) (fun k => hg (e k))
  simp only [joinedPhysicalModalSource_singleton_comp e _ S m Y F g
    (fun i => (hY i).contDiff.continuous) hF hg] at hsource
  change _ = ∑ k ∈ Finset.range w.support.card, w (e k) • source (e k) at hsource
  rw [← henergy, ← hsource]
  refine h.trans (le_of_eq ?_)
  congr 2
  unfold joinedPhysicalModalSource
  apply congrArg (WithLp.toLp 1)
  refine Prod.ext (congrArg (ContinuousMap.toLp 2 (ballForcingMeasure R 1) ℝ) ?_) rfl
  ext z
  simp only [ContinuousMap.coe_mk, joinedModalTrace]
  exact Finset.sum_congr rfl fun k _ => congrArg (matchedTorusPair (m (e k)) z.1.2 (Y (e k) z.2))
    (congrFun (congrFun hfactor k) z.1.1)

end NLW
