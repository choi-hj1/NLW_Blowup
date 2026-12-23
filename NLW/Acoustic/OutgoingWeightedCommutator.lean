module

public import NLW.Acoustic.OutgoingFullSlab
public import NLW.Acoustic.OutgoingBulkComparison
public import NLW.Acoustic.FinitePhysicalMixedTame

/-! # Outgoing weighted commutator estimates

Uniform-in-`ε` coefficient bounds for the outgoing background and weighted
spacetime commutator estimates for the finite acoustic mixed source,
structured to supply the lower-spatial-degree forcing bound required by
`outgoing_high_prefix_inequality_of_spacetime_source` in
`NLW.Acoustic.OutgoingFullSlab`.
-/

public section

namespace NLW

open MeasureTheory Set

local notation "X" => OuterTorus × UnitSphere
local notation "Ltr" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "MixedLetter" => AcousticMixedLetter
local notation "Jet" => AcousticJet

/-- Section 4.4, (4.20): uniform-in-`ε` bound on the difference between the outgoing transport
coefficient and its fast part `D / ε` for all `ε ∈ (0, ε₀)`. -/
theorem outgoing_transport_sub_fast_uniform_le
    {ε₀ ε d₁ D Cd CK CS : ℝ} (hε : ε ∈ Ioo 0 ε₀) (K S w : ℝ × ℝ)
    (hd₁ : |d₁| ≤ Cd) (hK : |planarDot K w| ≤ CK) (hS : |planarDot S w| ≤ CS) :
    let Y := K + ε • S
    |(1 + ε * d₁) * (D / ε - planarDot (ε ^ 2 * Y.1, ε ^ 2 * Y.2) w / (2 * ε ^ 2)) -
      D / ε| ≤
      Cd * |D| + CK / 2 + ε * ((Cd * CK + (1 + ε₀ * Cd) * CS) / 2) := by
  intro Y
  have hεp : 0 < ε := hε.1
  have hεle : ε ≤ ε₀ := hε.2.le
  have hCd : 0 ≤ Cd := (abs_nonneg _).trans hd₁
  have hCS : 0 ≤ CS := (abs_nonneg _).trans hS
  have hsub := outgoing_transport_sub_lead_le (D := D) hεp K S w hd₁ hK hS
  have hlead : |d₁ * D - planarDot K w / 2| ≤ Cd * |D| + CK / 2 := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hd₁ (abs_nonneg D)
    · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right hK (by norm_num)
  have hmono : (Cd * CK + (1 + ε * Cd) * CS) / 2 ≤
      (Cd * CK + (1 + ε₀ * Cd) * CS) / 2 := by
    refine div_le_div_of_nonneg_right (add_le_add le_rfl ?_) (by norm_num)
    exact mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hεle hCd)) hCS
  have hsplit :
      (1 + ε * d₁) * (D / ε - planarDot (ε ^ 2 * Y.1, ε ^ 2 * Y.2) w / (2 * ε ^ 2)) - D / ε =
      ((1 + ε * d₁) * (D / ε - planarDot (ε ^ 2 * Y.1, ε ^ 2 * Y.2) w / (2 * ε ^ 2)) -
        (D / ε + (d₁ * D - planarDot K w / 2))) + (d₁ * D - planarDot K w / 2) := by
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  calc
    _ ≤ ε * ((Cd * CK + (1 + ε * Cd) * CS) / 2) + (Cd * |D| + CK / 2) :=
      add_le_add hsub hlead
    _ ≤ ε * ((Cd * CK + (1 + ε₀ * Cd) * CS) / 2) + (Cd * |D| + CK / 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hmono hεp.le) le_rfl
    _ = Cd * |D| + CK / 2 + ε * ((Cd * CK + (1 + ε₀ * Cd) * CS) / 2) := by ring

/-- Section 4.4, (4.20): uniform-in-`ε` bound on the outgoing reaction coefficient for all `ε ∈ (0,
ε₀)`. -/
theorem outgoing_reaction_uniform_le
    {ε₀ ε d₁ L R z k q u v Cd Cz Cz₀ Ck Cq Cu Cv cR : ℝ}
    (hε : ε ∈ Ioo 0 ε₀) (hcR : 0 < cR) (hR : R = 1 + ε * q + ε ^ 2 * u) (hRlow : cR ≤ |R|)
    (hd₁ : |d₁| ≤ Cd) (hzL : |z - L / 4| ≤ Cz) (hz : |z| ≤ Cz₀) (hk : |k| ≤ Ck)
    (hq : |q| ≤ Cq) (hu : |u| ≤ Cu) (hv : |v| ≤ Cv) :
    |outgoingReaction ε (1 + ε * d₁) (ε ^ 2 * (L + ε * k)) R R (z + ε * v)| ≤
      Cz + ε₀ * (Cd * Cz + (1 + ε₀ * Cd) *
        (Cv / cR ^ 2 +
          Cz₀ * ((Cq + ε₀ * Cu) * (2 + ε₀ * Cq + ε₀ ^ 2 * Cu)) / cR ^ 2 + Ck / 4)) := by
  have hεp : 0 < ε := hε.1
  have hεle : ε ≤ ε₀ := hε.2.le
  have hCd : 0 ≤ Cd := (abs_nonneg _).trans hd₁
  have hCz : 0 ≤ Cz := (abs_nonneg _).trans hzL
  have hCz₀ : 0 ≤ Cz₀ := (abs_nonneg _).trans hz
  have hCk : 0 ≤ Ck := (abs_nonneg _).trans hk
  have hCq : 0 ≤ Cq := (abs_nonneg _).trans hq
  have hCu : 0 ≤ Cu := (abs_nonneg _).trans hu
  have hCv : 0 ≤ Cv := (abs_nonneg _).trans hv
  have hε₀ : 0 ≤ ε₀ := hεp.le.trans hεle
  have hcRsq : 0 < cR ^ 2 := sq_pos_of_pos hcR
  have hsub := outgoing_reaction_sub_lead_le hεp hcR hR hRlow hd₁ hzL hz hk hq hu hv
  have hsq : ε ^ 2 ≤ ε₀ ^ 2 := pow_le_pow_left₀ hεp.le hεle 2
  have hinner :
      Cv / cR ^ 2 + Cz₀ * ((Cq + ε * Cu) * (2 + ε * Cq + ε ^ 2 * Cu)) / cR ^ 2 + Ck / 4 ≤
      Cv / cR ^ 2 + Cz₀ * ((Cq + ε₀ * Cu) * (2 + ε₀ * Cq + ε₀ ^ 2 * Cu)) / cR ^ 2 + Ck / 4 := by
    refine add_le_add (add_le_add le_rfl ?_) le_rfl
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCz₀) hcRsq.le
    refine mul_le_mul
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hεle hCu))
      (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hεle hCq))
        (mul_le_mul_of_nonneg_right hsq hCu))
      (by positivity) (by positivity)
  have hbracket :
      Cd * Cz + (1 + ε * Cd) *
        (Cv / cR ^ 2 + Cz₀ * ((Cq + ε * Cu) * (2 + ε * Cq + ε ^ 2 * Cu)) / cR ^ 2 + Ck / 4) ≤
      Cd * Cz + (1 + ε₀ * Cd) *
        (Cv / cR ^ 2 + Cz₀ * ((Cq + ε₀ * Cu) * (2 + ε₀ * Cq + ε₀ ^ 2 * Cu)) / cR ^ 2 + Ck / 4) := by
    refine add_le_add le_rfl (mul_le_mul
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hεle hCd)) hinner
      (by positivity) (by positivity))
  have htri :
      |outgoingReaction ε (1 + ε * d₁) (ε ^ 2 * (L + ε * k)) R R (z + ε * v)| ≤
      |z - L / 4| +
        |outgoingReaction ε (1 + ε * d₁) (ε ^ 2 * (L + ε * k)) R R (z + ε * v) - (z - L / 4)| := by
    have h := abs_add_le (z - L / 4)
      (outgoingReaction ε (1 + ε * d₁) (ε ^ 2 * (L + ε * k)) R R (z + ε * v) - (z - L / 4))
    rwa [add_sub_cancel] at h
  refine htri.trans (add_le_add hzL ?_)
  exact hsub.trans (mul_le_mul hεle hbracket (by positivity) hε₀)

/-- Section 4.4, (4.29): pointwise weighted bound on the finite acoustic mixed commutator source,
obtained from `norm_finiteAcousticMixedSource_le` by scaling with a nonnegative outgoing weight `ω`.
-/
theorem outgoing_weighted_commutator_source_norm_le
    {A R : Jet Mat} {S : Ltr → Jet Mat} {f u : Jet Vec}
    {w : List MixedLetter} {t : ℝ} {x : X} {ω B D M K : ℝ}
    (hω : 0 ≤ ω) (hB : 0 ≤ B) (hD : 0 ≤ D) (hM : 0 ≤ M)
    {low : ℕ} (hcount : w.length + 1 < 2 * (low + 1))
    (hl : ∀ p, p.length ≤ low → ‖A p t x‖ ≤ D * B ∧ ‖R p t x‖ ≤ D * B ∧
      ∀ j, ‖S j p t x‖ ≤ D * B)
    (hh : ∀ p, p.length ≤ w.length → ‖A p t x‖ ≤ D * M ∧ ‖R p t x‖ ≤ D * M ∧
      ∀ j, ‖S j p t x‖ ≤ D * M)
    (hf : ‖f w t x‖ ≤ D * M)
    (hul : ∀ p, p.length ≤ low → ‖u p t x‖ ≤ B)
    (huh : ∀ p, p.length ≤ w.length → ‖u p t x‖ ≤ M)
    (hr : ∀ j, ‖u (some j :: w) t x - u (w ++ [some j]) t x‖ ≤ K * M) :
    ω * ‖finiteAcousticMixedSource A R S f u w t x‖ ≤
      (D + (2 + Fintype.card Ltr) * ((graphWordCoefficientSplits w).length : ℝ) * (6 * D * B) +
        Fintype.card Ltr * (6 * (D * B) * K)) * (ω * M) := by
  have hb := norm_finiteAcousticMixedSource_le hB hD hM hcount hl hh hf hul huh hr
  calc
    ω * ‖finiteAcousticMixedSource A R S f u w t x‖
      ≤ ω * ((D + (2 + Fintype.card Ltr) * ((graphWordCoefficientSplits w).length : ℝ) *
          (6 * D * B) + Fintype.card Ltr * (6 * (D * B) * K)) * M) :=
        mul_le_mul_of_nonneg_left hb hω
    _ = _ := by ring

/-- Section 4.4, (4.31): spacetime `L²` bound from a pointwise commutator bound dominated by a
square-integrable time weight `g` times a lower-degree envelope `1 + M`. -/
theorem outgoing_weighted_commutator_spacetime_le
    {a b C M : ℝ} {s g : ℝ → ℝ}
    (hab : a ≤ b) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hs_int : IntervalIntegrable (fun t ↦ s t ^ 2) volume a b)
    (hg_int : IntervalIntegrable (fun t ↦ g t ^ 2) volume a b)
    (hbound : ∀ t ∈ Icc a b, |s t| ≤ C * g t * (1 + M)) :
    Real.sqrt (∫ t in a..b, s t ^ 2) ≤
      C * Real.sqrt (∫ t in a..b, g t ^ 2) * (1 + M) := by
  have hCM : 0 ≤ C * (1 + M) := mul_nonneg hC (by linarith only [hM])
  have hpt (t : ℝ) (ht : t ∈ Icc a b) : s t ^ 2 ≤ (C * (1 + M)) ^ 2 * g t ^ 2 := by
    have h1 : |s t| ≤ C * (1 + M) * g t := by
      simpa only [mul_assoc, mul_comm (g t) (1 + M)] using hbound t ht
    have h2 : s t ^ 2 ≤ (C * (1 + M) * g t) ^ 2 := by
      rw [← sq_abs (s t)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    simpa only [mul_pow] using h2
  have hint : (∫ t in a..b, s t ^ 2) ≤ (C * (1 + M)) ^ 2 * (∫ t in a..b, g t ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hab hs_int (hg_int.const_mul _) hpt
  calc
    Real.sqrt (∫ t in a..b, s t ^ 2)
      ≤ Real.sqrt ((C * (1 + M)) ^ 2 * (∫ t in a..b, g t ^ 2)) := Real.sqrt_le_sqrt hint
    _ = Real.sqrt ((C * (1 + M)) ^ 2) * Real.sqrt (∫ t in a..b, g t ^ 2) :=
        Real.sqrt_mul (sq_nonneg _) _
    _ = C * (1 + M) * Real.sqrt (∫ t in a..b, g t ^ 2) := by rw [Real.sqrt_sq hCM]
    _ = C * Real.sqrt (∫ t in a..b, g t ^ 2) * (1 + M) := by ring

/-- Section 4.4, (4.31) and `NLW.Acoustic.OutgoingFullSlab`: uniform-in-`ε` spacetime source budget
for the high-order prefix bootstrap. Matches the `hsource` hypothesis of
`outgoing_high_prefix_inequality_of_spacetime_source` once the pointwise weighted commutator
estimate produces the factor `ε ^ 3 * g t * (1 + M)`. -/
theorem outgoing_weighted_commutator_source_budget
    {ε₀ ε a b C Ug A M : ℝ} {f h g : ℝ → ℝ}
    (hε : ε ∈ Ioo 0 ε₀) (hab : a ≤ b)
    (hC : 0 ≤ C) (hUg : 0 ≤ Ug) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hfh_int : IntervalIntegrable (fun t ↦ f t ^ 2 + h t ^ 2) volume a b)
    (hg_int : IntervalIntegrable (fun t ↦ g t ^ 2) volume a b)
    (hg_le : Real.sqrt (∫ t in a..b, g t ^ 2) ≤ Ug * A)
    (hbound : ∀ t ∈ Icc a b,
      Real.sqrt (f t ^ 2 + h t ^ 2) ≤ (C * ε ^ 3) * g t * (1 + M)) :
    (ε ^ 3)⁻¹ * Real.sqrt (∫ t in a..b, f t ^ 2 + h t ^ 2) ≤ (C * Ug) * A * (1 + M) := by
  have hε3 : 0 < ε ^ 3 := pow_pos hε.1 3
  let s (t : ℝ) := Real.sqrt (f t ^ 2 + h t ^ 2)
  have hsq (t : ℝ) : s t ^ 2 = f t ^ 2 + h t ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hs_int : IntervalIntegrable (fun t ↦ s t ^ 2) volume a b := by
    simpa only [hsq] using hfh_int
  have hst := outgoing_weighted_commutator_spacetime_le hab (mul_nonneg hC hε3.le) hM
    hs_int hg_int (fun t ht ↦ by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact hbound t ht)
  have heq : (∫ t in a..b, s t ^ 2) = ∫ t in a..b, f t ^ 2 + h t ^ 2 := by
    simp only [hsq]
  rw [heq] at hst
  calc
    (ε ^ 3)⁻¹ * Real.sqrt (∫ t in a..b, f t ^ 2 + h t ^ 2)
      ≤ (ε ^ 3)⁻¹ * ((C * ε ^ 3) * Real.sqrt (∫ t in a..b, g t ^ 2) * (1 + M)) :=
        mul_le_mul_of_nonneg_left hst (inv_nonneg.mpr hε3.le)
    _ = C * Real.sqrt (∫ t in a..b, g t ^ 2) * (1 + M) := by
        field_simp [hε.1.ne']
    _ ≤ C * (Ug * A) * (1 + M) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg_le hC) (by linarith only [hM])
    _ = (C * Ug) * A * (1 + M) := by ring

/-- Section 4.4, (4.29) and (4.31): uniform-in-`ε` weighted spacetime estimate for
`finiteAcousticMixedSource` along a mixed word `w` with explicit constant determined only by `w`,
the low/high coefficient bounds `B, D`, and the spatial reordering constant `K`. -/
theorem outgoing_weighted_commutator_mixed_source_budget
    {ε₀ a b B D K M : ℝ} {w : List MixedLetter} {low : ℕ}
    (hab : a ≤ b) (hB : 0 ≤ B) (hD : 0 ≤ D) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hcount : w.length + 1 < 2 * (low + 1))
    (x : X) (ω g : ℝ → ℝ) (Mpt : ℝ → ℝ)
    (A R : ℝ → Jet Mat) (S : ℝ → Ltr → Jet Mat) (f u : ℝ → Jet Vec)
    (hω : ∀ t ∈ Icc a b, 0 ≤ ω t)
    (hg_int : IntervalIntegrable (fun t ↦ g t ^ 2) volume a b)
    (hMpt : ∀ t ∈ Icc a b, 0 ≤ Mpt t)
    (hsrc_int : ∀ ε ∈ Ioo 0 ε₀, IntervalIntegrable
      (fun t ↦ (ω t * ‖finiteAcousticMixedSource (A ε) (R ε) (S ε) (f ε) (u ε) w t x‖) ^ 2)
      volume a b)
    (hweight : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc a b, ω t * Mpt t ≤ ε ^ 3 * g t * (1 + M))
    (hl : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc a b, ∀ p, p.length ≤ low →
      ‖A ε p t x‖ ≤ D * B ∧ ‖R ε p t x‖ ≤ D * B ∧ ∀ j, ‖S ε j p t x‖ ≤ D * B)
    (hh : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc a b, ∀ p, p.length ≤ w.length →
      ‖A ε p t x‖ ≤ D * Mpt t ∧ ‖R ε p t x‖ ≤ D * Mpt t ∧ ∀ j, ‖S ε j p t x‖ ≤ D * Mpt t)
    (hf : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc a b, ‖f ε w t x‖ ≤ D * Mpt t)
    (hul : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc a b, ∀ p, p.length ≤ low → ‖u ε p t x‖ ≤ B)
    (huh : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc a b, ∀ p, p.length ≤ w.length → ‖u ε p t x‖ ≤ Mpt t)
    (hr : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc a b, ∀ j,
      ‖u ε (some j :: w) t x - u ε (w ++ [some j]) t x‖ ≤ K * Mpt t) :
    let Ccomm := D + (2 + Fintype.card Ltr) *
      ((graphWordCoefficientSplits w).length : ℝ) * (6 * D * B) +
      Fintype.card Ltr * (6 * (D * B) * K)
    ∀ ε ∈ Ioo 0 ε₀,
      (ε ^ 3)⁻¹ * Real.sqrt
        (∫ t in a..b,
          (ω t * ‖finiteAcousticMixedSource (A ε) (R ε) (S ε) (f ε) (u ε) w t x‖) ^ 2) ≤
      Ccomm * Real.sqrt (∫ t in a..b, g t ^ 2) * (1 + M) := by
  intro Ccomm ε hε
  have hCcomm : 0 ≤ Ccomm := by
    dsimp only [Ccomm]
    positivity
  have hε3 : 0 < ε ^ 3 := pow_pos hε.1 3
  have hpt (t : ℝ) (ht : t ∈ Icc a b) :
      |ω t * ‖finiteAcousticMixedSource (A ε) (R ε) (S ε) (f ε) (u ε) w t x‖| ≤
        (Ccomm * ε ^ 3) * g t * (1 + M) := by
    rw [abs_of_nonneg (mul_nonneg (hω t ht) (norm_nonneg _))]
    have hb := outgoing_weighted_commutator_source_norm_le (hω t ht) hB hD (hMpt t ht)
      hcount (hl ε hε t ht) (hh ε hε t ht) (hf ε hε t ht)
      (hul ε hε t ht) (huh ε hε t ht) (hr ε hε t ht)
    calc
      ω t * ‖finiteAcousticMixedSource (A ε) (R ε) (S ε) (f ε) (u ε) w t x‖
        ≤ Ccomm * (ω t * Mpt t) := hb
      _ ≤ Ccomm * (ε ^ 3 * g t * (1 + M)) :=
          mul_le_mul_of_nonneg_left (hweight ε hε t ht) hCcomm
      _ = (Ccomm * ε ^ 3) * g t * (1 + M) := by ring
  have hst := outgoing_weighted_commutator_spacetime_le hab (mul_nonneg hCcomm hε3.le) hM
    (hsrc_int ε hε) hg_int hpt
  calc
    (ε ^ 3)⁻¹ * Real.sqrt
        (∫ t in a..b,
          (ω t * ‖finiteAcousticMixedSource (A ε) (R ε) (S ε) (f ε) (u ε) w t x‖) ^ 2)
      ≤ (ε ^ 3)⁻¹ * ((Ccomm * ε ^ 3) * Real.sqrt (∫ t in a..b, g t ^ 2) * (1 + M)) :=
        mul_le_mul_of_nonneg_left hst (inv_nonneg.mpr hε3.le)
    _ = Ccomm * Real.sqrt (∫ t in a..b, g t ^ 2) * (1 + M) := by
        field_simp [hε.1.ne']

end NLW
