module

public import NLW.Angular.AdaptiveIteration
public import NLW.Angular.AdjustedEquation

import NLW.Angular.ResonantDefect

/-! # Adaptive inward iteration with a spherical heat rule

Each insertion retains its heat rule and the corresponding forced heat equation.
The rule can prescribe an initial trace adjustment at the first insertion.
-/

public section

open Set
open scoped ComplexConjugate ContDiff

namespace NLW

open SlowProfile

/-- The forced heat equation on the sphere, using the right time derivative at the base. -/
@[expose] def SolvesInwardSphericalHeat {a : ℝ} (J : ℝ)
    (f : ℝ → Space → ℝ) (G : InwardSmoothBackground a) : Prop :=
  ∀ (t : Ici a) (y : UnitSphere),
    HasDerivWithinAt (fun u : ℝ ↦ G.value (u, y))
      (f t y + (1 / (2 * J)) ^ 2 * sphereLaplacian (fun x ↦ G.value (t, x)) y) (Ici a) t

/-- Stage zero uses the trace-adjusted inverse with a smooth representative of
the inverse's initial trace. Every later stage uses the unadjusted inverse. -/
@[expose] def inward_adjusted_heat_rule {a : ℝ} (J D₁ : ℝ) (F : Space → ℝ) (n : ℕ)
    (f : ℝ → Space → ℝ) (G : InwardSmoothBackground a) : Prop :=
  match n with
  | 0 => ∃ Uₐ : Space → ℝ, ContDiff ℝ ∞ Uₐ ∧
      (∀ y : UnitSphere, Uₐ y = angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f a y) ∧
      ∀ t ≥ a, ∀ y : UnitSphere, G.value (t, y) = angularHeatAdjusted J D₁ a f F Uₐ t y
  | _ + 1 => ∀ t ≥ a, ∀ y : UnitSphere,
      G.value (t, y) = angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f t y

/-- Both branches of the adjusted heat rule satisfy the spherical heat equation
with the same forcing, including at the initial time. -/
theorem inward_adjusted_heat_rule_solves {a J D₁ s : ℝ} {F : Space → ℝ}
    (hF : ContDiff ℝ ∞ F) (hJ : 0 < J) (ha : 0 ≤ a) (hb : 1 ≤ D₁ ^ 2)
    (hs : 0 < s) (hsb : s ≤ D₁ ^ 2) (n : ℕ) (f : ℝ → Space → ℝ)
    (G : InwardSmoothBackground a)
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hdec : HasScaledSphereSourceDecay J a s f)
    (hG : inward_adjusted_heat_rule J D₁ F n f G) :
    SolvesInwardSphericalHeat J f G := by
  intro t y
  cases n with
  | succ n =>
      exact G.hasDerivWithinAt_of_heat_inverse hf hdec hJ ha hb hs hsb hG t y
  | zero =>
      obtain ⟨Uₐ, hUₐ, _, hagree⟩ := hG
      have hw := hdec.exists_heatSourceDecay_one hf hJ ha hs hsb
      obtain ⟨A, hA, h₀⟩ := hw []
      choose B _ h₁ using fun ij : Fin 3 × Fin 3 ↦ hw [ij]
      choose D _ h₂ using fun ij : Fin 3 × Fin 3 ↦ hw [ij, ij]
      obtain ⟨K, hK⟩ := (finite_range fun ij ↦ max (B ij) (D ij)).bddAbove
      have hle {L : ℝ} {g : ℝ → Space → ℝ} (h : HasHeatSourceDecay L a (D₁ ^ 2) g)
          (hLK : L ≤ max A K) : HasHeatSourceDecay (max A K) a (D₁ ^ 2) g := by
        intro x hx z
        have hfac : 0 ≤ ((1 + x / D₁ ^ 2) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
        have hmul := mul_le_mul_of_nonneg_right hLK hfac
        exact ⟨(h x hx z).1.trans hmul, (h x hx z).2.trans hmul⟩
      have hbound (ij : Fin 3 × Fin 3) : max (B ij) (D ij) ≤ max A K :=
        (hK ⟨ij, rfl⟩).trans (le_max_right _ _)
      have hfirst (i j : Fin 3) :
          HasHeatSourceDecay (max A K) a (D₁ ^ 2) (fun x ↦ angularDerivative i j (f x)) := by
        simpa only [scaledAngularWord, inv_one, one_mul] using
          hle (h₁ (i, j)) ((le_max_left _ _).trans (hbound (i, j)))
      have hsecond (i j : Fin 3) :
          HasHeatSourceDecay (max A K) a (D₁ ^ 2)
            (fun x ↦ angularDerivative i j (angularDerivative i j (f x))) := by
        simpa only [scaledAngularWord, inv_one, one_mul] using
          hle (h₂ (i, j)) ((le_max_right _ _).trans (hbound (i, j)))
      have h := hasDerivWithinAt_angularHeatAdjusted_eq_sphereLaplacian (J := J) hf hF hUₐ
        (hA.trans (le_max_left A K)) ha hb t.property (hle h₀ (le_max_left _ _)) hfirst hsecond y
      rw [funext (hagree t t.property)]
      exact h.congr (fun x hx ↦ hagree x hx y) (hagree t t.property y)

section Iteration

variable {ι : Type*} [Fintype ι] {N Λ : ℕ} {a J s r R B C : ℝ}
variable {lam : ι → ℝ × ℝ → ℝ} {ℓ : ℝ} {c : ℕ → ℝ}
variable (hN : 0 < N) (hΛ : 4 ≤ Λ)
variable (p : ∀ k, InitialProfile a (incidentLabels hN hΛ) (lam k))
variable (centers : ι → UnitSphere)
variable (hr : 0 < r) (hrR : r < R) (hB : 0 < B) (hBC : B < C) (hCJ : C < J)

local notation "A" => incidentLabels hN hΛ
local notation "D" => inwardProfileOperators a (IncidentLabels.P A) (IncidentLabels.d A) Λ
local notation "Gb" => radialPotentialCoeff a c ℓ
local notation "Stage" => InwardAdaptiveStage p centers hB hBC hCJ ℓ Gb
local notation "K" => fun (H : ℕ → InwardSmoothBackground a) k j ↦
  InwardSmoothBackground.chart (H j) (centers k) hB hBC hCJ
local notation "Source" => fun (H : ℕ → InwardSmoothBackground a) F ↦
  InwardSmoothBackground.packetSource H (IncidentLabels.P A) (IncidentLabels.d A) Λ c ℓ
    F centers hr hrR hB hBC hCJ

section Step

variable {p centers hB hBC hCJ}

/-- The passage between consecutive adaptive stages records the spherical
source computed before insertion, the rule and equation for the inserted coefficient,
and the normalized chart updates. -/
structure InwardAdjustedStep
    (rule : ℕ → (ℝ → Space → ℝ) → InwardSmoothBackground a → Prop)
    {n : ℕ} (S : Stage n) (T : Stage (n + 1)) where
  /-- A real smooth decaying source extension and the heat rule and equation
  for the newly inserted ambient coefficient. -/
  heat : ∃ f : ℝ → Space → ℝ, ContDiff ℝ ∞ (Function.uncurry f) ∧
    HasScaledSphereSourceDecay J a s f ∧
    (∀ (t : Ici a) (y : UnitSphere), (f t y : ℂ) = Source S.H S.F (n + 2) t y) ∧
    rule n f (T.H n) ∧ SolvesInwardSphericalHeat J f (T.H n)
  /-- Inserting the new slow coefficient preserves the earlier ambient coefficients. -/
  slow : ∀ j < n, T.H j = S.H j
  /-- The previous completed oscillatory coefficients are preserved. -/
  oscillatory : ∀ k j, j ≤ n → T.F k j = S.F k j
  /-- Each chart uses the normalized axial, transport, and principal corrections. -/
  transition : ∀ k, inward_joint_transition A (tsupport (lam k)) ℓ (n + 2)
    (S.F k) (T.F k) (K T.H k) Gb
  /-- Earlier chart residuals and velocities survive both the slow insertion
  and the oscillatory update. -/
  residual_velocity : ∀ k j, j ≤ n + 1 →
    profileResidualCoeff D (kappa a) (ell a ℓ) j (T.F k) (K T.H k) Gb =
        profileResidualCoeff D (kappa a) (ell a ℓ) j (S.F k) (K S.H k) Gb ∧
      profileVelocity D (T.F k) (K T.H k) Gb j =
        profileVelocity D (S.F k) (K S.H k) Gb j

end Step

private theorem regular_zero (a : ℝ) (S : Set (ℝ × ℝ)) :
    RapidProfile a S (0 : SlowProfile a).representative ∧
      ∀ z : profileDomain a, LatticeConjSymmetric ((0 : SlowProfile a) z) := by
  refine ⟨(RapidProfile.zero a S).congr ?_, fun z q ↦ ?_⟩
  · intro z hz
    funext q
    rw [(0 : SlowProfile a).representative_apply ⟨z, hz⟩, SlowProfile.zero_apply]
  · simp only [SlowProfile.zero_apply, map_zero]

omit [Fintype ι] in
private theorem exists_adaptive_stage_zero
    (hbase : ∀ k, resonantModes (A).P (A).d Λ
      (firstInwardForcing (A).P (A).d Λ (p k).F0 (p k).qIn) = 0) :
    Nonempty (Stage 0) := by
  let H : ℕ → InwardSmoothBackground a := fun _ ↦ ⟨0, contDiffOn_const⟩
  choose F hF using fun k ↦ (p k).inward_joint_stage_one (hbase k) ℓ (K H k) Gb
  exact ⟨⟨F, H, fun _ _ ↦ rfl, fun _ j hj ↦ (Nat.not_lt_zero j hj).elim,
    fun k ↦ (hF k).to_defect_stage⟩⟩

private theorem exists_adjusted_successor
    {rule : ℕ → (ℝ → Space → ℝ) → InwardSmoothBackground a → Prop}
    (hlam : ∀ k, ContDiff ℝ ∞ (lam k)) (hcompact : ∀ k, HasCompactSupport (lam k))
    (hquarter : ∀ k (m : AngularIndex N), ∀ t ∈ Ici a, ∀ y,
      |angularTemporal N m * incidentAmplitude N Λ (lam k) y *
        burgIntegral (angularDamping N Λ m) t| ≤ 1 / 4)
    (ha : 0 ≤ a) (hc : c 0 = 1)
    (hrec : ∀ j : ℕ, 0 < j →
      (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0))
    {n : ℕ} (S : Stage n) (f : ℝ → Space → ℝ)
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hdec : HasScaledSphereSourceDecay J a s f)
    (hsource : ∀ (t : Ici a) (y : UnitSphere),
      (f t y : ℂ) = Source S.H S.F (n + 2) t y)
    (G : InwardSmoothBackground a)
    (hG : rule n f G) (hheat : SolvesInwardSphericalHeat J f G)
    (hgrowth : ∀ k, HasPolynomialTimeGrowth (G.chart (centers k) hB hBC hCJ)) :
    ∃ T : Stage (n + 1),
      InwardAdjustedStep hN hΛ hr hrR (s := s) rule S T ∧ T.H n = G := by
  let H := Function.update S.H n G
  have hH (j : ℕ) (hj : j < n) : H j = S.H j := Function.update_of_ne hj.ne _ _
  have hK (k : ι) (j : ℕ) (hj : j < n) : K H k j = K S.H k j :=
    congrArg (fun V : InwardSmoothBackground a ↦ V.chart (centers k) hB hBC hCJ) (hH j hj)
  have hbound (k : ι) (j : ℕ) (hj : j < n + 1) : HasPolynomialTimeGrowth (K H k j) := by
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj'
    · simpa only [H, Function.update_self] using hgrowth k
    · rw [hK k j hj']
      exact S.slow_growth k j hj'
  have hpreslow (k : ι) (j : ℕ) (hj : j < n + 2) :
      profileResidualCoeff D (kappa a) (ell a ℓ) j (S.F k) (K H k) Gb =
          profileResidualCoeff D (kappa a) (ell a ℓ) j (S.F k) (K S.H k) Gb ∧
        profileVelocity D (S.F k) (K H k) Gb j =
          profileVelocity D (S.F k) (K S.H k) Gb j := by
    have h : ∀ m < (n + 2) - 2, K H k m = K S.H k m := hK k
    exact ⟨profileResidualCoeff_eq_of_slow_agree_below D _ _ (S.F k) Gb hj h,
      profileVelocity_eq_of_slow_agree_below D (S.F k) Gb hj h⟩
  have hchart (k : ι) : ∃ F' : ℕ → SlowProfile a,
      InwardDefectStage (p k) ℓ F' (K H k) Gb (n + 2) ∧
      inward_joint_transition A (tsupport (lam k)) ℓ (n + 2) (S.F k) F' (K H k) Gb ∧
      (∀ j ≤ n, F' j = S.F k j) ∧
      ∀ j ≤ n + 1,
        profileResidualCoeff D (kappa a) (ell a ℓ) j F' (K H k) Gb =
            profileResidualCoeff D (kappa a) (ell a ℓ) j (S.F k) (K S.H k) Gb ∧
          profileVelocity D F' (K H k) Gb j =
            profileVelocity D (S.F k) (K S.H k) Gb j := by
    have hF := S.defect k
    obtain ⟨F', U, hupdate, hcancel, hpreserve, hagree, hU, hUreal, hUinit,
        hregular, htop, hjoint, htransport⟩ :=
      (p k).inward_joint_successor_with_defect hN hΛ (hlam k) (hcompact k)
        (hquarter k) ha ℓ hc hrec (S.F k) (K H k) (i := n + 2) (by omega)
        hF.leading (fun j _ ↦ hF.joint_zero j)
        (fun j _ ↦ (hF.regular j).1) (fun j _ ↦ (hF.regular j).2)
        (fun j _ z _ hq ↦ inwardBackgroundProfile_apply_of_ne_zero
          (centers k) hB hBC hCJ (H j).smooth z hq)
        (fun j hj ↦ hbound k j (by omega))
        (fun j _ z ↦ inwardBackgroundProfile_conj_apply
          (centers k) hB hBC hCJ (H j).smooth z 0)
    have hearly (j : ℕ) (hj : j ≤ n) : F' j = S.F k j := hagree j (by omega) (by omega)
    have htail (j : ℕ) (hj : n + 2 < j) : F' j = 0 :=
      (hagree j (by omega) (by omega)).trans (hF.tail_zero j (by omega))
    have hrv (j : ℕ) (hj : j ≤ n + 1) := And.intro
      ((hpreserve j (by omega)).1.trans (hpreslow k j (by omega)).1)
      ((hpreserve j (by omega)).2.trans (hpreslow k j (by omega)).2)
    refine ⟨F', ⟨(hearly 0 (Nat.zero_le _)).trans hF.leading, ?_, ?_, ?_, ?_, htop, htail⟩,
      ⟨U, hupdate, hU, hUreal, hUinit, htransport⟩, hearly, hrv⟩
    · intro j z
      rcases eq_or_ne j (n + 2) with rfl | hj
      · exact htop z 0 (by simp [latticeInwardSymbol, planarNormSq, quadValue])
      · exact (hjoint j hj z).trans (hF.joint_zero j z)
    · intro j
      by_cases hj : j ≤ n + 2
      · exact hregular j hj
      · rw [htail j (by omega)]
        exact regular_zero _ _
    · intro j _ hj
      exact (hrv j (by omega)).1.trans (hF.residual_low_zero j (by omega) hj)
    · intro j hj z q hq
      rcases eq_or_lt_of_le hj with rfl | hj'
      · simpa only [ite_eq_right hq] using hcancel z q
      · rw [(hrv j (by omega)).1]
        exact hF.residual_off_joint_zero j (by omega) z q hq
  choose F' hF' htransition hearly hrv using hchart
  refine ⟨⟨F', H, ?_, hbound, hF'⟩, ⟨⟨f, hf, hdec, hsource, ?_⟩, hH, hearly, htransition, hrv⟩,
    Function.update_self n G S.H⟩
  · intro j hj
    rw [show H j = S.H j from Function.update_of_ne (by omega) _ _]
    exact S.slow_tail_zero j (by omega)
  · simpa only [H, Function.update_self] using And.intro hG hheat


/-- Run the adaptive inward iteration with a selectable spherical heat rule.
The rule supplies the forced heat equation for each insertion. Both the rule
and the equation persist to the final stage with the same source witness. -/
theorem exists_inward_adaptive_iteration_with_heat_rule {M : ℕ}
    (rule : ℕ → (ℝ → Space → ℝ) → InwardSmoothBackground a → Prop)
    (P : ℕ → InwardSmoothBackground a → Prop)
    (solves : ∀ n f G, ContDiff ℝ ∞ (Function.uncurry f) →
      HasScaledSphereSourceDecay J a s f → rule n f G → SolvesInwardSphericalHeat J f G)
    (hlam : ∀ k, ContDiff ℝ ∞ (lam k)) (hcompact : ∀ k, HasCompactSupport (lam k))
    (hquarter : ∀ k (m : AngularIndex N), ∀ t ∈ Ici a, ∀ y,
      |angularTemporal N m * incidentAmplitude N Λ (lam k) y *
        burgIntegral (angularDamping N Λ m) t| ≤ 1 / 4)
    (ha : 0 ≤ a) (hc : c 0 = 1)
    (hrec : ∀ j : ℕ, 0 < j →
      (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0))
    (hbase : ∀ k, resonantModes (A).P (A).d Λ
      (firstInwardForcing (A).P (A).d Λ (p k).F0 (p k).qIn) = 0)
    (build : ∀ n < M, ∀ S : Stage n, (∀ j < n, P j (S.H j)) →
      ∃ (f : ℝ → Space → ℝ) (G : InwardSmoothBackground a),
        ContDiff ℝ ∞ (Function.uncurry f) ∧ HasScaledSphereSourceDecay J a s f ∧
        (∀ (t : Ici a) (y : UnitSphere), (f t y : ℂ) = Source S.H S.F (n + 2) t y) ∧
        rule n f G ∧
        (∀ k, HasPolynomialTimeGrowth (G.chart (centers k) hB hBC hCJ)) ∧ P n G) :
    ∃ stages : ∀ n, n ≤ M → Stage n,
      (∀ n (hn : n < M), InwardAdjustedStep hN hΛ hr hrR (s := s) rule
        (stages n hn.le) (stages (n + 1) (Nat.succ_le_of_lt hn))) ∧
      (∀ n (hn : n ≤ M), ∀ j < n, P j ((stages n hn).H j)) ∧
      (∀ n m (hnm : n ≤ m) (hm : m ≤ M),
        let S := stages n (hnm.trans hm)
        let T := stages m hm
        (∀ j < n, T.H j = S.H j) ∧ (∀ k j, j ≤ n → T.F k j = S.F k j) ∧
        ∀ k j, j ≤ n + 1 →
          profileResidualCoeff D (kappa a) (ell a ℓ) j (T.F k) (K T.H k) Gb =
              profileResidualCoeff D (kappa a) (ell a ℓ) j (S.F k) (K S.H k) Gb ∧
            profileVelocity D (T.F k) (K T.H k) Gb j =
              profileVelocity D (S.F k) (K S.H k) Gb j) ∧
      (∀ n (hn : n < M), ∀ (t : Ici a) (y : UnitSphere),
        let S := stages n hn.le
        let T := stages M le_rfl
        Source S.H S.F (n + 2) t y = Source T.H T.F (n + 2) t y) ∧
      (∀ n < M,
        let T := stages M le_rfl
        ∃ f : ℝ → Space → ℝ, ContDiff ℝ ∞ (Function.uncurry f) ∧
          HasScaledSphereSourceDecay J a s f ∧
          (∀ (t : Ici a) (y : UnitSphere), (f t y : ℂ) = Source T.H T.F (n + 2) t y) ∧
          rule n f (T.H n) ∧ SolvesInwardSphericalHeat J f (T.H n)) ∧
      (∀ k j, j ≤ 1 →
        let T := stages M le_rfl
        profileResidualCoeff D (kappa a) (ell a ℓ) j (T.F k) (K T.H k) Gb = 0) ∧
      ∀ k n, n < M → ∀ (z : profileDomain a) (q : WaveLattice),
        let T := stages M le_rfl
        profileResidualCoeff D (kappa a) (ell a ℓ) (n + 2) (T.F k) (K T.H k) Gb z q =
          if q = 0 then
            2 * (inwardJointHeatSource (n + 2) (profileVelocity D (T.F k) (K T.H k) Gb)
              (profileVelocity D 0 0 Gb) z -
              inwardChartHeatOperator (fun w ↦ (K T.H k n).representative w 0) z)
          else 0 := by
  let ValidStage (n : ℕ) := {S : Stage n // ∀ j < n, P j (S.H j)}
  obtain ⟨S₀⟩ := exists_adaptive_stage_zero hN hΛ p centers hB hBC hCJ hbase
  have hnext (n : ℕ) (hn : n < M) (S : ValidStage n) :
      ∃ T : ValidStage (n + 1),
        InwardAdjustedStep hN hΛ hr hrR (s := s) rule S.val T.val := by
    obtain ⟨f, G, hf, hdec, hsource, hG, hgrowth, hP⟩ := build n hn S.val S.property
    obtain ⟨T, hstep, hinsert⟩ :=
      exists_adjusted_successor hN hΛ p centers hr hrR hB hBC hCJ
        hlam hcompact hquarter ha hc hrec S.val f hf hdec hsource G hG (solves n f G hf hdec hG) hgrowth
    refine ⟨⟨T, ?_⟩, hstep⟩
    intro j hj
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj
    · rwa [hinsert]
    · rw [hstep.slow j hj]
      exact S.property j hj
  let validStages (n : ℕ) : n ≤ M → ValidStage n :=
    Nat.rec (motive := fun m ↦ m ≤ M → ValidStage m)
      (fun _ ↦ ⟨S₀, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩)
      (fun m prev hm ↦ Classical.choose (hnext m (Nat.lt_of_succ_le hm)
        (prev (Nat.le_of_succ_le hm)))) n
  let stages (n : ℕ) (hn : n ≤ M) : Stage n := (validStages n hn).val
  have hstep (n : ℕ) (hn : n < M) :
      InwardAdjustedStep hN hΛ hr hrR (s := s) rule
        (stages n hn.le) (stages (n + 1) (Nat.succ_le_of_lt hn)) :=
    Classical.choose_spec (hnext n hn (validStages n hn.le))
  have hstable (n m : ℕ) (hnm : n ≤ m) (hm : m ≤ M) :
      let S := stages n (hnm.trans hm)
      let T := stages m hm
      (∀ j < n, T.H j = S.H j) ∧ (∀ k j, j ≤ n → T.F k j = S.F k j) ∧
      ∀ k j, j ≤ n + 1 →
        profileResidualCoeff D (kappa a) (ell a ℓ) j (T.F k) (K T.H k) Gb =
            profileResidualCoeff D (kappa a) (ell a ℓ) j (S.F k) (K S.H k) Gb ∧
          profileVelocity D (T.F k) (K T.H k) Gb j =
            profileVelocity D (S.F k) (K S.H k) Gb j := by
    induction m with
    | zero =>
        obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hnm
        exact ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩
    | succ m ih =>
        rcases eq_or_lt_of_le hnm with rfl | hnm'
        · exact ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩
        · obtain ⟨hslow, hosc, hrv⟩ := ih (Nat.le_of_lt_succ hnm') (Nat.le_of_succ_le hm)
          have h := hstep m (Nat.lt_of_succ_le hm)
          refine ⟨fun j hj ↦ (h.slow j (by omega)).trans (hslow j hj),
            fun k j hj ↦ (h.oscillatory k j (by omega)).trans (hosc k j hj), ?_⟩
          intro k j hj
          obtain ⟨hres, hvel⟩ := h.residual_velocity k j (by omega)
          exact ⟨hres.trans (hrv k j hj).1, hvel.trans (hrv k j hj).2⟩
  have hsource (n : ℕ) (hn : n < M) (t : Ici a) (y : UnitSphere) :
      Source (stages n hn.le).H (stages n hn.le).F (n + 2) t y =
        Source (stages M le_rfl).H (stages M le_rfl).F (n + 2) t y := by
    obtain ⟨hslow, hosc, _⟩ := hstable n M hn.le le_rfl
    exact InwardSmoothBackground.packetSource_eq_of_agree_below (A).P (A).d Λ c ℓ
      centers hr hrR hB hBC hCJ t y
      (fun k j hj ↦ (hosc k j (by omega)).symm)
      (fun j hj ↦ (hslow j (by omega)).symm)
  refine ⟨stages, hstep, fun n hn ↦ (validStages n hn).property, hstable, hsource, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨f, hf, hdec, hmatch, hheat⟩ := (hstep n hn).heat
    obtain ⟨hslow, _, _⟩ := hstable (n + 1) M (Nat.succ_le_of_lt hn) le_rfl
    exact ⟨f, hf, hdec, fun t y ↦ (hmatch t y).trans (hsource n hn t y),
      by rwa [hslow n (Nat.lt_succ_self n)]⟩
  · intro k j hj
    exact ((stages M le_rfl).defect k).residual_low_zero j (by omega) hj
  · intro k n hn z q T
    have hT := T.defect k
    by_cases hq : q = 0
    · subst q
      rw [ite_eq_left rfl]
      exact inward_residual_joint_eq_heat_defect (A).P (A).d Λ ℓ hc hrec
        (T.F k) (K T.H k) (i := n + 2) (by omega) (fun j _ ↦ hT.joint_zero j) z
    · rw [ite_eq_right hq]
      exact hT.residual_off_joint_zero (n + 2) (by omega) z q hq

/-- On the projected packet core, the joint residual of a completed order is
twice the round-to-flat metric correction. The strict core margin puts the
projection inside the region where the background cutoff is identically one. -/
theorem InwardAdaptiveStage.residual_joint_eq_round_correction_of_spherical_heat {m n : ℕ}
    (T : Stage m) (hc : c 0 = 1)
    (hrec : ∀ j : ℕ, 0 < j →
      (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0))
    (hrB : J * r < B) (hsep : Pairwise fun k l ↦ r + R ≤ dist (centers k) (centers l))
    {f : ℝ → Space → ℝ} (hheat : SolvesInwardSphericalHeat J f (T.H n))
    (t : Ici a) (k : ι) (y : UnitSphere) (hy : dist y (centers k) ≤ r)
    (hsource : (f t y : ℂ) = Source T.H T.F (n + 2) t y) :
    let w := frameProjection (centers k) (J • (y : Space))
    let z : profileDomain a := ⟨(t, w), t.property, mem_univ _⟩
    let v := fun q ↦ ((T.H n).value (t, J⁻¹ • frameChart (centers k) J q) : ℂ)
    profileResidualCoeff D (kappa a) (ell a ℓ) (n + 2) (T.F k) (K T.H k) Gb z 0 =
      2 * ((1 / 4 : ℝ) • ((J ^ 2)⁻¹ •
        (iteratedFDeriv ℝ 2 v w ![w, w] + (2 : ℝ) • fderiv ℝ v w w))) := by
  intro w z v
  have hJ : 0 < J := (hB.trans hBC).trans hCJ
  have hchart := (T.H n).chart_heat_operator_eq_of_spherical_heat (centers k) y hB hBC hCJ
    ((mul_le_mul_of_nonneg_left hy hJ.le).trans_lt hrB) t (f t y) (hheat t y)
  have hcore := InwardSmoothBackground.packetSource_eq_on_projected_core (A).P (A).d Λ c ℓ
    T.H T.F centers hr hrR hB hBC hCJ hrB.le hsep (n + 2) t k y hy
  have hres := inward_residual_joint_eq_heat_defect (A).P (A).d Λ ℓ hc hrec
    (T.F k) (K T.H k) (i := n + 2) (by omega) (fun j _ ↦ (T.defect k).joint_zero j) z
  change _ = 2 * (inwardJointHeatSource (n + 2) (profileVelocity D (T.F k) (K T.H k) Gb)
    (profileVelocity D 0 0 Gb) z -
      inwardChartHeatOperator (fun x ↦ (K T.H k n).representative x 0) z) at hres
  change inwardChartHeatOperator (fun x ↦ (K T.H k n).representative x 0) z = _ at hchart
  dsimp only at hsource
  rw [hres, hchart, ← hcore, ← hsource, sub_sub_cancel]


end Iteration

end NLW
