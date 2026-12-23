module

public import NLW.Acoustic.OutgoingFiniteBudget
public import NLW.Angular.OutgoingGraphCoefficients

/-! # Outgoing bulk coefficient comparisons

Section 4.4, (4.20), (4.30): compare the finite acoustic transport, reaction, and torus-mean
coefficients against the outgoing model with explicit powers of the small parameter `ε` and the time
weight, then restate `finiteAcoustic_outgoing_corrected_velocity_bulk_le` without the raw comparison
assumptions.
-/

public section

namespace NLW

open Set
open scoped BigOperators

/-- Section 4.4, (4.20): quantitative comparison of the outgoing transport coefficient with its
leading fast-plus-angular part, with an explicit factor of `ε`. -/
theorem outgoing_transport_sub_lead_le
    {ε d₁ D Cd CK CS : ℝ} (hε : 0 < ε) (K S w : ℝ × ℝ)
    (hd₁ : |d₁| ≤ Cd) (hK : |planarDot K w| ≤ CK) (hS : |planarDot S w| ≤ CS) :
    let Y := K + ε • S
    |(1 + ε * d₁) * (D / ε - planarDot (ε ^ 2 * Y.1, ε ^ 2 * Y.2) w / (2 * ε ^ 2)) -
      (D / ε + (d₁ * D - planarDot K w / 2))| ≤
      ε * ((Cd * CK + (1 + ε * Cd) * CS) / 2) := by
  intro Y
  have hCd : 0 ≤ Cd := (abs_nonneg _).trans hd₁
  have hCK : 0 ≤ CK := (abs_nonneg _).trans hK
  have hCS : 0 ≤ CS := (abs_nonneg _).trans hS
  have h1d : |1 + ε * d₁| ≤ 1 + ε * Cd := by
    refine (abs_add_le 1 (ε * d₁)).trans ?_
    rw [abs_one, abs_mul, abs_of_pos hε]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hd₁ hε.le) _
  rw [outgoing_transport_background_expansion hε.ne' K S w]
  rw [show D / ε + (d₁ * D - planarDot K w / 2) -
        ε * (d₁ * planarDot K w + (1 + ε * d₁) * planarDot S w) / 2 -
        (D / ε + (d₁ * D - planarDot K w / 2)) =
      -(ε * (d₁ * planarDot K w + (1 + ε * d₁) * planarDot S w) / 2) by ring]
  rw [abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_of_pos hε,
    mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hε.le
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul hd₁ hK (abs_nonneg _) hCd
  · rw [abs_mul]
    exact mul_le_mul h1d hS (abs_nonneg _) (by positivity)

/-- Section 4.4, (4.20): quantitative comparison of the outgoing reaction coefficient with its
zero-mean leading part `z - L / 4`, with an explicit factor of `ε` and explicit velocity denominator
bound `cR`. -/
theorem outgoing_reaction_sub_lead_le
    {ε d₁ L R z k q u v Cd Cz Cz₀ Ck Cq Cu Cv cR : ℝ}
    (hε : 0 < ε) (hcR : 0 < cR) (hR : R = 1 + ε * q + ε ^ 2 * u) (hRlow : cR ≤ |R|)
    (hd₁ : |d₁| ≤ Cd) (hzL : |z - L / 4| ≤ Cz) (hz : |z| ≤ Cz₀) (hk : |k| ≤ Ck)
    (hq : |q| ≤ Cq) (hu : |u| ≤ Cu) (hv : |v| ≤ Cv) :
    |outgoingReaction ε (1 + ε * d₁) (ε ^ 2 * (L + ε * k)) R R (z + ε * v) -
      (z - L / 4)| ≤
      ε * (Cd * Cz + (1 + ε * Cd) *
        (Cv / cR ^ 2 + Cz₀ * ((Cq + ε * Cu) * (2 + ε * Cq + ε ^ 2 * Cu)) / cR ^ 2 + Ck / 4)) := by
  have hR₀ : R ≠ 0 := abs_pos.mp (hcR.trans_le hRlow)
  have hRsq : cR ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs R]
    exact pow_le_pow_left₀ hcR.le hRlow 2
  have hcRsq : 0 < cR ^ 2 := sq_pos_of_pos hcR
  have hCd : 0 ≤ Cd := (abs_nonneg _).trans hd₁
  have hCq : 0 ≤ Cq := (abs_nonneg _).trans hq
  have hCu : 0 ≤ Cu := (abs_nonneg _).trans hu
  have hCv : 0 ≤ Cv := (abs_nonneg _).trans hv
  have hCz₀ : 0 ≤ Cz₀ := (abs_nonneg _).trans hz
  have h1d : |1 + ε * d₁| ≤ 1 + ε * Cd := by
    refine (abs_add_le 1 (ε * d₁)).trans ?_
    rw [abs_one, abs_mul, abs_of_pos hε]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hd₁ hε.le) _
  have hqu : |q + ε * u| ≤ Cq + ε * Cu := by
    refine (abs_add_le q (ε * u)).trans ?_
    rw [abs_mul, abs_of_pos hε]
    exact add_le_add hq (mul_le_mul_of_nonneg_left hu hε.le)
  have hRup : |R| ≤ 1 + ε * Cq + ε ^ 2 * Cu := by
    rw [hR]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_add_le 1 (ε * q)).trans ?_
      rw [abs_one, abs_mul, abs_of_pos hε]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hq hε.le) _
    · rw [abs_mul, abs_of_pos (sq_pos_of_pos hε)]
      exact mul_le_mul_of_nonneg_left hu (sq_nonneg ε)
  have hR1 : |R + 1| ≤ 2 + ε * Cq + ε ^ 2 * Cu := by
    refine (abs_add_le R 1).trans ?_
    rw [abs_one]
    linarith only [hRup]
  rw [outgoing_reaction_background_expansion hε.ne' hR hR₀, add_sub_cancel_left,
    abs_mul, abs_of_pos hε]
  apply mul_le_mul_of_nonneg_left _ hε.le
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul hd₁ hzL (abs_nonneg _) hCd
  · rw [abs_mul]
    apply mul_le_mul h1d _ (abs_nonneg _) (by positivity)
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_div, abs_of_pos (hcRsq.trans_le hRsq)]
        exact div_le_div₀ hCv hv hcRsq hRsq
      · rw [abs_div, abs_of_pos (hcRsq.trans_le hRsq), abs_mul, abs_mul]
        apply div_le_div₀ (by positivity) _ hcRsq hRsq
        exact mul_le_mul hz (mul_le_mul hqu hR1 (abs_nonneg _) (by positivity))
          (by positivity) hCz₀
    · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      exact div_le_div_of_nonneg_right hk (by norm_num)

/-- Section 4.4, (4.20): when the leading outgoing reaction term `z - L / 4` has zero torus mean,
the torus mean of the full outgoing reaction coefficient is bounded by an explicit multiple of `ε`.
-/
theorem abs_angularMean_outgoing_reaction_le
    {ε Cd Cz Cz₀ Ck Cq Cu Cv cR : ℝ} (hε : 0 < ε) (hcR : 0 < cR)
    {d₁ L k q u z v : ℝ × ℝ → ℝ}
    (hd₁c : Continuous d₁) (hLc : Continuous L) (hkc : Continuous k)
    (hqc : Continuous q) (huc : Continuous u) (hzc : Continuous z) (hvc : Continuous v)
    (hmean : angularMean (fun θ ↦ z θ - L θ / 4) = 0)
    (hRlow : ∀ θ, cR ≤ |1 + ε * q θ + ε ^ 2 * u θ|)
    (hd₁ : ∀ θ, |d₁ θ| ≤ Cd) (hzL : ∀ θ, |z θ - L θ / 4| ≤ Cz)
    (hz : ∀ θ, |z θ| ≤ Cz₀) (hk : ∀ θ, |k θ| ≤ Ck)
    (hq : ∀ θ, |q θ| ≤ Cq) (hu : ∀ θ, |u θ| ≤ Cu) (hv : ∀ θ, |v θ| ≤ Cv) :
    let R θ := 1 + ε * q θ + ε ^ 2 * u θ
    |angularMean (fun θ ↦
      outgoingReaction ε (1 + ε * d₁ θ) (ε ^ 2 * (L θ + ε * k θ)) (R θ) (R θ) (z θ + ε * v θ))| ≤
      ε * (Cd * Cz + (1 + ε * Cd) *
        (Cv / cR ^ 2 + Cz₀ * ((Cq + ε * Cu) * (2 + ε * Cq + ε ^ 2 * Cu)) / cR ^ 2 + Ck / 4)) := by
  intro R
  let lead θ := z θ - L θ / 4
  let rest θ := d₁ θ * (z θ - L θ / 4) + (1 + ε * d₁ θ) *
    (v θ / R θ ^ 2 - z θ * ((q θ + ε * u θ) * (R θ + 1)) / R θ ^ 2 - k θ / 4)
  have hRc : Continuous R :=
    (continuous_const.add (continuous_const.mul hqc)).add (continuous_const.mul huc)
  have hRne (θ : ℝ × ℝ) : R θ ≠ 0 := abs_pos.mp (hcR.trans_le (hRlow θ))
  have hRsqne (θ : ℝ × ℝ) : R θ ^ 2 ≠ 0 := pow_ne_zero 2 (hRne θ)
  have hleadc : Continuous lead := hzc.sub (hLc.div_const 4)
  have hrestc : Continuous rest :=
    (hd₁c.mul hleadc).add
      ((continuous_const.add (continuous_const.mul hd₁c)).mul
        (((hvc.div (hRc.pow 2) hRsqne).sub
          ((hzc.mul ((hqc.add (continuous_const.mul huc)).mul
            (hRc.add continuous_const))).div (hRc.pow 2) hRsqne)).sub (hkc.div_const 4)))
  have heq : (fun θ ↦
      outgoingReaction ε (1 + ε * d₁ θ) (ε ^ 2 * (L θ + ε * k θ)) (R θ) (R θ) (z θ + ε * v θ)) =
      fun θ ↦ lead θ + ε * rest θ := by
    funext θ
    exact outgoing_reaction_background_expansion hε.ne' rfl (hRne θ)
  rw [heq]
  have hb (θ : ℝ × ℝ) : |rest θ| ≤
      Cd * Cz + (1 + ε * Cd) *
        (Cv / cR ^ 2 + Cz₀ * ((Cq + ε * Cu) * (2 + ε * Cq + ε ^ 2 * Cu)) / cR ^ 2 + Ck / 4) := by
    have h := outgoing_reaction_sub_lead_le hε hcR (R := R θ) rfl (hRlow θ)
      (hd₁ θ) (hzL θ) (hz θ) (hk θ) (hq θ) (hu θ) (hv θ)
    rw [outgoing_reaction_background_expansion hε.ne' rfl (hRne θ), add_sub_cancel_left,
      abs_mul, abs_of_pos hε] at h
    exact le_of_mul_le_mul_left h hε
  simpa only [abs_of_pos hε] using
    abs_angularMean_outgoing_coefficient_le (ε := ε) hleadc hrestc hmean hb

/-- Section 4.4, (4.30): bound the defect between the finite transport acting on the scaled
correction `ε K` and its fast directional derivative `D` by the finite-to-model transport error and
the order-one model remainder. -/
theorem outgoing_transport_correction_defect_le
    {ε : ℝ} (hε : 0 < ε)
    (T T_model T_fast dK : ShiftedAcousticTangentialLetter → ℝ)
    (D : ℝ) (hfast : (∑ j, T_fast j * (ε * dK j)) = D)
    {η ρ κ : ShiftedAcousticTangentialLetter → ℝ}
    (hη : ∀ j, |T j - T_model j| ≤ η j)
    (hρ : ∀ j, |T_model j - T_fast j| ≤ ρ j)
    (hκ : ∀ j, |dK j| ≤ κ j) :
    |(∑ j, T j * (ε * dK j)) - D| ≤
      ε * ∑ j, (η j + ρ j) * κ j := by
  rw [← hfast, ← Finset.sum_sub_distrib]
  have hsum : (∑ j, (T j * (ε * dK j) - T_fast j * (ε * dK j))) =
      ε * ∑ j, (T j - T_fast j) * dK j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, abs_mul, abs_of_pos hε]
  apply mul_le_mul_of_nonneg_left _ hε.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul ((abs_sub_le (T j) (T_model j) (T_fast j)).trans (add_le_add (hη j) (hρ j)))
    (hκ j) (abs_nonneg _)
    (add_nonneg ((abs_nonneg _).trans (hη j)) ((abs_nonneg _).trans (hρ j)))

/-- Section 4.4, (4.30): comparison of the finite velocity bulk reaction `V = (∑ j, dS j) + 2 *
c_fin` against `divT + 2 * (z - L / 4)`. -/
theorem outgoing_velocity_reaction_comparison_le
    {ε divFin divT cFin d₁ L R z k q u v : ℝ}
    {Cdiv Cc Cd Cz Cz₀ Ck Cq Cu Cv cR : ℝ}
    (hε : 0 < ε) (hcR : 0 < cR) (hR : R = 1 + ε * q + ε ^ 2 * u) (hRlow : cR ≤ |R|)
    (hdiv : |divFin - divT| ≤ ε * Cdiv)
    (hc : |cFin - outgoingReaction ε (1 + ε * d₁) (ε ^ 2 * (L + ε * k)) R R (z + ε * v)| ≤
      ε * Cc)
    (hd₁ : |d₁| ≤ Cd) (hzL : |z - L / 4| ≤ Cz) (hz : |z| ≤ Cz₀) (hk : |k| ≤ Ck)
    (hq : |q| ≤ Cq) (hu : |u| ≤ Cu) (hv : |v| ≤ Cv) :
    |(divFin + 2 * cFin) - (divT + 2 * (z - L / 4))| ≤
      ε * (Cdiv + 2 * (Cc + (Cd * Cz + (1 + ε * Cd) *
        (Cv / cR ^ 2 + Cz₀ * ((Cq + ε * Cu) * (2 + ε * Cq + ε ^ 2 * Cu)) / cR ^ 2 + Ck / 4)))) := by
  let cMod := outgoingReaction ε (1 + ε * d₁) (ε ^ 2 * (L + ε * k)) R R (z + ε * v)
  have hr := outgoing_reaction_sub_lead_le hε hcR hR hRlow hd₁ hzL hz hk hq hu hv
  have h2 : |2 * ((cFin - cMod) + (cMod - (z - L / 4)))| ≤
      2 * (ε * Cc + ε * (Cd * Cz + (1 + ε * Cd) *
        (Cv / cR ^ 2 + Cz₀ * ((Cq + ε * Cu) * (2 + ε * Cq + ε ^ 2 * Cu)) / cR ^ 2 + Ck / 4))) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hc hr)) (by norm_num)
  rw [show (divFin + 2 * cFin) - (divT + 2 * (z - L / 4)) =
      (divFin - divT) + 2 * ((cFin - cMod) + (cMod - (z - L / 4))) by ring]
  exact ((abs_add_le _ _).trans (add_le_add hdiv h2)).trans_eq (by ring)

/-- Section 4.4, (4.30): direct bound on the finite velocity reaction defect `|V + (2
* (z - L / 4) - divT)|` when the finite reaction approximates the negative outgoing model reaction.
-/
theorem outgoing_velocity_reaction_sub_model_le
    {ε divFin divT cFin d₁ L R z k q u v : ℝ}
    {Cdiv Cc Cd Cz Cz₀ Ck Cq Cu Cv cR : ℝ}
    (hε : 0 < ε) (hcR : 0 < cR) (hR : R = 1 + ε * q + ε ^ 2 * u) (hRlow : cR ≤ |R|)
    (hdiv : |divFin - divT| ≤ ε * Cdiv)
    (hc : |cFin + outgoingReaction ε (1 + ε * d₁) (ε ^ 2 * (L + ε * k)) R R (z + ε * v)| ≤
      ε * Cc)
    (hd₁ : |d₁| ≤ Cd) (hzL : |z - L / 4| ≤ Cz) (hz : |z| ≤ Cz₀) (hk : |k| ≤ Ck)
    (hq : |q| ≤ Cq) (hu : |u| ≤ Cu) (hv : |v| ≤ Cv) :
    |(divFin + 2 * cFin) + (2 * (z - L / 4) - divT)| ≤
      ε * (Cdiv + 2 * (Cc + (Cd * Cz + (1 + ε * Cd) *
        (Cv / cR ^ 2 + Cz₀ * ((Cq + ε * Cu) * (2 + ε * Cq + ε ^ 2 * Cu)) / cR ^ 2 + Ck / 4)))) := by
  let cMod := outgoingReaction ε (1 + ε * d₁) (ε ^ 2 * (L + ε * k)) R R (z + ε * v)
  have hr := outgoing_reaction_sub_lead_le hε hcR hR hRlow hd₁ hzL hz hk hq hu hv
  have h2 : |2 * ((cFin + cMod) - (cMod - (z - L / 4)))| ≤
      2 * (ε * Cc + ε * (Cd * Cz + (1 + ε * Cd) *
        (Cv / cR ^ 2 + Cz₀ * ((Cq + ε * Cu) * (2 + ε * Cq + ε ^ 2 * Cu)) / cR ^ 2 + Ck / 4))) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hc hr)) (by norm_num)
  rw [show (divFin + 2 * cFin) + (2 * (z - L / 4) - divT) =
      (divFin - divT) + 2 * ((cFin + cMod) - (cMod - (z - L / 4))) by ring]
  exact ((abs_add_le _ _).trans (add_le_add hdiv h2)).trans_eq (by ring)

/-- Section 4.4, (4.30): multiplying a bulk estimate by the outgoing time weight `A` with `|A - s| ≤
C_A * (ε ^ 2 + |w|)` yields explicit powers of both `ε` and the time coordinate `s`.
-/
theorem outgoing_time_weight_bulk_le
    {ε s A w bulk C_A C_bulk : ℝ} (hs : 0 ≤ s) (hbulk : |bulk| ≤ ε * C_bulk)
    (hA : |A - s| ≤ C_A * (ε ^ 2 + |w|)) :
    |A * bulk| ≤ (s + C_A * (ε ^ 2 + |w|)) * (ε * C_bulk) := by
  have hAabs : |A| ≤ s + C_A * (ε ^ 2 + |w|) := by
    have h := (abs_add_le (A - s) s).trans (add_le_add hA (by rw [abs_of_nonneg hs]))
    rw [sub_add_cancel] at h
    linarith only [h]
  rw [abs_mul]
  exact mul_le_mul hAabs hbulk (abs_nonneg _) ((abs_nonneg A).trans hAabs)

/-- Section 4.4, (4.30): divided-by-`s` version of `outgoing_time_weight_bulk_le` used for the
zero-time-letter energy. -/
theorem outgoing_time_weight_div_bulk_le
    {ε s A w bulk C_A C_bulk : ℝ} (hs : 0 < s) (hbulk : |bulk| ≤ ε * C_bulk)
    (hA : |A - s| ≤ C_A * (ε ^ 2 + |w|)) :
    |(A / s) * bulk| ≤ (1 + C_A * (ε ^ 2 + |w|) / s) * (ε * C_bulk) := by
  rw [show (A / s) * bulk = (A * bulk) / s by ring, abs_div, abs_of_pos hs]
  refine (div_le_div_of_nonneg_right (outgoing_time_weight_bulk_le hs.le hbulk hA) hs.le).trans_eq ?_
  field_simp

/-- Section 4.4, (4.30) and (4.20): restatement of
`finiteAcoustic_outgoing_corrected_velocity_bulk_le` without the five raw comparison hypotheses
(`mean`, transport, reaction, correction bound, and uncorrected reaction bound). The torus mean
bound follows from `abs_angularMean_outgoing_coefficient_le`, the transport comparison from
`outgoing_transport_correction_defect_le`, the reaction comparison from
`outgoing_velocity_reaction_sub_model_le`, the correction bound uniformly from
`exists_uniform_mixed_jet_outgoingEnergyCorrection_bound`, and the uncorrected reaction bound from
the reaction comparison itself. -/
theorem finiteAcoustic_outgoing_corrected_velocity_bulk_le_of_model
    {a : ℝ} {S : Set (ℝ × ℝ)} {P : ℕ} (hP : 0 < P) {ε : ℝ} (hε : 0 < ε)
    {M : ProfilePoint → WaveLattice → ℂ} (hM : RapidProfile a S M)
    (α ℓ δ γ : ℝ) (p : FiniteAcousticPoint) (Ω : ℝ × ℝ)
    (dS dK : ShiftedAcousticTangentialLetter → ℝ) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧
      ∀ {z : ProfilePoint} (_hz : z ∈ profileDomain a) (θ : ℝ × ℝ)
        (T_model T_fast : ShiftedAcousticTangentialLetter → ℝ)
        {η ρ κ : ShiftedAcousticTangentialLetter → ℝ}
        {lead rest : ℝ × ℝ → ℝ} {C₀ : ℝ}
        {divT d₁ L R z_rad k q u v : ℝ}
        {Cdiv Cc Cd Cz Cz₀ Ck Cq Cu Cv cR : ℝ},
        let coeff := finiteAcousticPointCoefficients .outgoing ε α ℓ δ γ (p.1, 0)
        let T j := finiteAcousticGeneratorFlux Ω coeff.2.1 j 1 1
        let K := outgoingEnergyCorrection P (fun (_ _ : Fin 1) ↦ M) z θ 0 0
        let V := (∑ j, dS j) + 2 * coeff.2.2.1 1 1
        let L_tr := ∑ j, T j * (ε * dK j)
        let C₁ := ∑ j, (η j + ρ j) * κ j
        let C_react := Cd * Cz + (1 + ε * Cd) *
          (Cv / cR ^ 2 + Cz₀ * ((Cq + ε * Cu) * (2 + ε * Cq + ε ^ 2 * Cu)) / cR ^ 2 + Ck / 4)
        let C₂ := Cdiv + 2 * (Cc + C_react)
        let C₄ := ε * C₂ + (2 * Cz + |divT|)
        Continuous lead → Continuous rest →
        angularMean lead = 0 →
        (∀ β, |rest β| ≤ C₀) →
        (angularMeanComplex fun β ↦ latticeReconstruct 1 (M z) β 0).re =
          angularMean (fun β ↦ lead β + ε * rest β) →
        (∑ j, T_fast j * (ε * dK j)) =
          deriv (fun t : ℝ ↦ ε * outgoingEnergyCorrection P (fun (_ _ : Fin 1) ↦ M) z
            (θ + (t / ε) • (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ))) 0 0) 0 →
        (∀ j, |T j - T_model j| ≤ η j) →
        (∀ j, |T_model j - T_fast j| ≤ ρ j) →
        (∀ j, |dK j| ≤ κ j) →
        0 < cR →
        R = 1 + ε * q + ε ^ 2 * u →
        cR ≤ |R| →
        |(∑ j, dS j) - divT| ≤ ε * Cdiv →
        |coeff.2.2.1 1 1 +
          outgoingReaction ε (1 + ε * d₁) (ε ^ 2 * (L + ε * k)) R R (z_rad + ε * v)| ≤ ε * Cc →
        |d₁| ≤ Cd → |z_rad - L / 4| ≤ Cz → |z_rad| ≤ Cz₀ → |k| ≤ Ck →
        |q| ≤ Cq → |u| ≤ Cu → |v| ≤ Cv →
        (latticeReconstruct 1 (M z) θ 0).re = 2 * (z_rad - L / 4) - divT →
        |L_tr + (1 + ε * K) * V| ≤ ε * (C₀ + C₁ + C₂ + C₃ * C₄) := by
  obtain ⟨C₃, hC₃, hKbound⟩ :=
    exists_uniform_mixed_jet_outgoingEnergyCorrection_bound
      (ι := Fin 1) P 0 [] (M := fun (_ _ : Fin 1) ↦ M) (fun _ _ ↦ hM)
  refine ⟨C₃, hC₃, ?_⟩
  intro z hz θ T_model T_fast η ρ κ lead rest C₀
    divT d₁ L R z_rad k q u v Cdiv Cc Cd Cz Cz₀ Ck Cq Cu Cv cR
    coeff T K V L_tr C₁ C_react C₂ C₄
    hleadc hrestc hlead0 hrestb hmean_eq hfast hη hρ hκ hcR hR hRlow
    hdiv hc hd₁ hzL hz_abs hk hq hu hv hF_eq
  have hm : |(angularMeanComplex fun β ↦ latticeReconstruct 1 (M z) β 0).re| ≤ ε * C₀ := by
    rw [hmean_eq]
    simpa only [abs_of_pos hε] using
      abs_angularMean_outgoing_coefficient_le (ε := ε) hleadc hrestc hlead0 hrestb
  have ht : |L_tr - deriv (fun t : ℝ ↦ ε * outgoingEnergyCorrection P (fun (_ _ : Fin 1) ↦ M) z
      (θ + (t / ε) • (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ))) 0 0) 0| ≤ ε * C₁ :=
    outgoing_transport_correction_defect_le hε T T_model T_fast _ _ hfast hη hρ hκ
  have hv_le : |V + (latticeReconstruct 1 (M z) θ 0).re| ≤ ε * C₂ := by
    rw [hF_eq]
    exact outgoing_velocity_reaction_sub_model_le hε hcR hR hRlow hdiv hc hd₁ hzL hz_abs hk hq hu hv
  have hK_le : |K| ≤ C₃ := by
    simpa only [K, norm_iteratedFDerivWithin_zero, latticeAngularWord, Real.norm_eq_abs,
      outgoingEnergyCorrection] using hKbound z hz θ 0 0
  have hF_le : |(latticeReconstruct 1 (M z) θ 0).re| ≤ 2 * Cz + |divT| := by
    rw [hF_eq]
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hzL (by norm_num)
  have hV_le : |V| ≤ C₄ := by
    rw [show V = (V + (latticeReconstruct 1 (M z) θ 0).re) -
        (latticeReconstruct 1 (M z) θ 0).re by ring]
    exact (abs_sub _ _).trans (add_le_add hv_le hF_le)
  exact finiteAcoustic_outgoing_corrected_velocity_bulk_le hP hε hM hz θ α ℓ δ γ p Ω dS dK
    C₀ C₁ C₂ C₃ C₄ hm ht hv_le hK_le hV_le

end NLW
