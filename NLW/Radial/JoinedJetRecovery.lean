module

public import NLW.Radial.JoinedSmoothRadialRange

/-! # Slot-wise recovery estimates for the joined jets

The commuted fields (5.42) of Section 5.5 are bounded slot by slot:

* tangential slots: `norm_iteratedDeriv_joinedInverse_compact_source_le` ASSUMES
  the order-zero bound `hG` and a supplied source curve `F` with its derivative
  family, and differentiates through the bounded linear map. It does NOT prove
  that the equation commutes with tangential words; that commutation must be
  supplied separately by the caller (through the choice of `F`);
* in the shell the equation is solved for the second radial derivative by
  dividing by the principal coefficient `P`
  (`OuterHasDerivatives.abs_radial_velocity_deriv_le`), and the pointwise
  bound integrates to an `L²` bound (`eLpNorm_le_of_ae_norm_le`,
  `Lp.norm_le_of_ae_norm_le`);
* a slot satisfying an almost-everywhere recovery identity in terms of
  strictly lower slots obeys the estimate `hrec` of
  `exists_seedJoinedFrozenInverse_of_lowerRecovery`
  (`norm_le_lower_of_ae_recovery`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace NLW

section Pointwise

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Division by a principal coefficient bounded below: if `P • g = s - ∑ cₖ • hₖ`
with `p₀ ≤ P` and `|cₖ| ≤ M`, then `‖g‖ ≤ p₀⁻¹ (‖s‖ + M ∑ ‖hₖ‖)`. -/
theorem norm_le_of_smul_eq_sub_sum (t : Finset ι) {P p₀ M : ℝ} {g s : E}
    {c : ι → ℝ} {h : ι → E} (hp₀ : 0 < p₀) (hP : p₀ ≤ P) (hc : ∀ k ∈ t, |c k| ≤ M)
    (heq : P • g = s - ∑ k ∈ t, c k • h k) :
    ‖g‖ ≤ p₀⁻¹ * (‖s‖ + M * ∑ k ∈ t, ‖h k‖) := by
  have hsum : ‖∑ k ∈ t, c k • h k‖ ≤ M * ∑ k ∈ t, ‖h k‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hc k hk) (norm_nonneg _)
  have h1 : ‖s - ∑ k ∈ t, c k • h k‖ ≤ ‖s‖ + M * ∑ k ∈ t, ‖h k‖ :=
    (norm_sub_le _ _).trans (add_le_add le_rfl hsum)
  have h2 : P * ‖g‖ = ‖s - ∑ k ∈ t, c k • h k‖ := by
    rw [← heq, norm_smul, Real.norm_of_nonneg (hp₀.le.trans hP)]
  rw [inv_mul_eq_div, le_div_iff₀ hp₀]
  calc ‖g‖ * p₀ ≤ ‖g‖ * P := mul_le_mul_of_nonneg_left hP (norm_nonneg _)
    _ = P * ‖g‖ := mul_comm _ _
    _ ≤ _ := h2 ▸ h1

end Pointwise

section Integrated

variable {X ι E F : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
  [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- A pointwise bound `‖g‖ ≤ A (‖s‖ + M ∑ ‖hₖ‖)` integrates to the same bound in `Lᵖ`,
`p ≥ 1`. -/
theorem eLpNorm_le_of_ae_norm_le (hp : 1 ≤ p) (t : Finset ι) {g : X → E} {s : X → F}
    {h : ι → X → F} {A M : ℝ} (hM : 0 ≤ M)
    (hg : AEStronglyMeasurable g μ) (hs : AEStronglyMeasurable s μ)
    (hh : ∀ k ∈ t, AEStronglyMeasurable (h k) μ)
    (hbound : ∀ᵐ x ∂μ, ‖g x‖ ≤ A * (‖s x‖ + M * ∑ k ∈ t, ‖h k x‖)) :
    eLpNorm g p μ ≤
      ENNReal.ofReal A * (eLpNorm s p μ + ENNReal.ofReal M * ∑ k ∈ t, eLpNorm (h k) p μ) := by
  have hnn : ∀ x, 0 ≤ ‖s x‖ + M * ∑ k ∈ t, ‖h k x‖ := fun x ↦
    add_nonneg (norm_nonneg _) (mul_nonneg hM (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  have hfun : (fun x ↦ M * ∑ k ∈ t, ‖h k x‖) = M • ∑ k ∈ t, (fun x ↦ ‖h k x‖) := by
    funext x
    simp [Finset.sum_apply]
  have hsum : eLpNorm (fun x ↦ M * ∑ k ∈ t, ‖h k x‖) p μ ≤
      ENNReal.ofReal M * ∑ k ∈ t, eLpNorm (h k) p μ := by
    rw [hfun, eLpNorm_const_smul, Real.eNorm_eq_ofReal hM]
    gcongr
    refine (eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    exact (eLpNorm_norm _ (hh k hk)).le
  have hkey : eLpNorm (fun x ↦ ‖s x‖ + M * ∑ k ∈ t, ‖h k x‖) p μ ≤
      eLpNorm s p μ + ENNReal.ofReal M * ∑ k ∈ t, eLpNorm (h k) p μ := by
    refine (eLpNorm_add_le (f := fun x ↦ ‖s x‖) (g := fun x ↦ M * ∑ k ∈ t, ‖h k x‖)
      hp).trans (add_le_add (eLpNorm_norm _ hs).le hsum)
  calc eLpNorm g p μ ≤
        ENNReal.ofReal A * eLpNorm (fun x ↦ ‖s x‖ + M * ∑ k ∈ t, ‖h k x‖) p μ :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul hg (hbound.mono fun x hx ↦
          hx.trans_eq (by rw [Real.norm_of_nonneg (hnn x)])) p
    _ ≤ _ := by gcongr

/-- The `Lᵖ` form of `eLpNorm_le_of_ae_norm_le` for elements of `Lᵖ`. -/
theorem Lp.norm_le_of_ae_norm_le [Fact (1 ≤ p)] (t : Finset ι) {g : Lp E p μ}
    {s : Lp F p μ} {h : ι → Lp F p μ} {A M : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hbound : ∀ᵐ x ∂μ, ‖g x‖ ≤ A * (‖s x‖ + M * ∑ k ∈ t, ‖h k x‖)) :
    ‖g‖ ≤ A * (‖s‖ + M * ∑ k ∈ t, ‖h k‖) := by
  have H := eLpNorm_le_of_ae_norm_le (Fact.out : 1 ≤ p) t hM (Lp.aestronglyMeasurable g)
    (Lp.aestronglyMeasurable s) (fun k _ ↦ Lp.aestronglyMeasurable (h k)) hbound
  have hfin : ∀ k ∈ t, eLpNorm (h k) p μ ≠ ∞ := fun k _ ↦ Lp.eLpNorm_ne_top _
  have hsum : ∑ k ∈ t, eLpNorm (h k) p μ ≠ ∞ := ENNReal.sum_ne_top.2 hfin
  have hM' : ENNReal.ofReal M * ∑ k ∈ t, eLpNorm (h k) p μ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsum
  have hR : ENNReal.ofReal A *
      (eLpNorm s p μ + ENNReal.ofReal M * ∑ k ∈ t, eLpNorm (h k) p μ) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨Lp.eLpNorm_ne_top _, hM'⟩)
  simp only [Lp.norm_def]
  refine (ENNReal.toReal_mono hR H).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA,
    ENNReal.toReal_add (Lp.eLpNorm_ne_top _) hM', ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hM, ENNReal.toReal_sum hfin]

end Integrated

section Recovery

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Section 5.5, normal recovery in `Lᵖ`: a slot `u j` satisfying almost everywhere `P • u j = src -
∑ₖ cₖ • u k` over strictly lower slots, with `p₀ ≤ P` and `|cₖ| ≤ M`, satisfies the slot estimate
`hrec` of `exists_seedJoinedFrozenInverse_of_lowerRecovery` with `C₁ = M / p₀` and `C₀ s = ‖src‖ /
p₀`. -/
theorem norm_le_lower_of_ae_recovery {S : Type*} [Fintype S] (order : S → ℕ)
    (u : S → Lp E p μ) (src : Lp E p μ) (j : S) {P : X → ℝ} {c : S → X → ℝ} {p₀ M : ℝ}
    (hp₀ : 0 < p₀) (hM : 0 ≤ M) (hP : ∀ᵐ x ∂μ, p₀ ≤ P x)
    (hc : ∀ k, ∀ᵐ x ∂μ, |c k x| ≤ M)
    (hrec : ∀ᵐ x ∂μ, P x • u j x = src x -
      ∑ k ∈ Finset.univ.filter (fun k ↦ order k < order j), c k x • u k x) :
    ‖u j‖ ≤ p₀⁻¹ * M * ∑ k ∈ Finset.univ.filter (fun k ↦ order k < order j), ‖u k‖ +
      p₀⁻¹ * ‖src‖ := by
  have hc' : ∀ᵐ x ∂μ, ∀ k, |c k x| ≤ M := ae_all_iff.2 hc
  have H := Lp.norm_le_of_ae_norm_le (Finset.univ.filter (fun k ↦ order k < order j))
    (g := u j) (s := src) (h := u) (inv_nonneg.2 hp₀.le) hM (by
      filter_upwards [hP, hc', hrec] with x hx hcx hx'
      exact norm_le_of_smul_eq_sub_sum _ hp₀ hx (fun k _ ↦ hcx k) hx')
  exact H.trans_eq (by ring)

end Recovery

section Shell

/-- Section 5.5, shell side: the equation solved for the second radial derivative
(`OuterHasDerivatives.radial_velocity_deriv`) gives a pointwise bound by the source and the lower
jets, uniformly where `p₀ ≤ P` and the remaining coefficients are bounded by `M`. -/
theorem OuterHasDerivatives.abs_radial_velocity_deriv_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : OuterCoefficients} {f : OuterFields E} {x t s p₀ M : ℝ}
    (h : OuterHasDerivatives c f x t) (hp₀ : 0 < p₀) (hP : p₀ ≤ c.P x)
    (heq : c.operator f x t = s)
    (hP' : |deriv c.P x| ≤ M) (hk : |c.k| ≤ M) (hB : |c.eps * c.B| ≤ M)
    (hb : |c.b x / 4| ≤ M) (hq : |c.q x| ≤ M) :
    |deriv (fun y ↦ f.U y t) x| ≤ p₀⁻¹ * (|s| + M * (|f.U x t| + |deriv (f.U x) t| +
      |f.U x t| + |f.lap x t| + |f.F x t|)) := by
  have hPpos : 0 < c.P x := hp₀.trans_le hP
  have hD := h.radial_velocity_deriv hPpos heq
  let cf : Fin 5 → ℝ := ![deriv c.P x, c.k, -(c.eps * c.B), c.b x / 4, -c.q x]
  let hf : Fin 5 → ℝ := ![f.U x t, deriv (f.U x) t, f.U x t, f.lap x t, f.F x t]
  have hid : c.P x • deriv (fun y ↦ f.U y t) x = s - ∑ k, cf k • hf k := by
    have e : ∑ k, cf k • hf k = deriv c.P x * f.U x t + c.k * deriv (f.U x) t +
        -(c.eps * c.B) * f.U x t + c.b x / 4 * f.lap x t + -c.q x * f.F x t := by
      rw [Fin.sum_univ_five]
      rfl
    rw [hD, smul_eq_mul, mul_div_cancel₀ _ hPpos.ne', e]
    ring
  have hcb : ∀ k ∈ (Finset.univ : Finset (Fin 5)), |cf k| ≤ M := by
    intro k _
    fin_cases k
    · exact hP'
    · exact hk
    · simpa [cf, abs_neg] using hB
    · exact hb
    · simpa [cf, abs_neg] using hq
  have H := norm_le_of_smul_eq_sub_sum _ hp₀ hP hcb hid
  have e2 : ∑ k, ‖hf k‖ = ‖f.U x t‖ + ‖deriv (f.U x) t‖ + ‖f.U x t‖ + ‖f.lap x t‖ +
      ‖f.F x t‖ := by
    rw [Fin.sum_univ_five]
    rfl
  rw [e2] at H
  simpa only [Real.norm_eq_abs] using H

end Shell

section Tangential

variable {K V : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Section 5.5, tangential slots: along a compact source curve with jointly continuous pointwise
derivatives, every tangential derivative of the inverse is bounded by the order-zero estimate
applied to the differentiated source. -/
theorem norm_iteratedDeriv_joinedInverse_compact_source_le
    {S E : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : S →L[ℝ] E) {C₀ : ℝ} (hG : ∀ y, ‖G y‖ ≤ C₀ * ‖y‖)
    (toSource : C(K, V) →L[ℝ] S) (F : ℕ → ℝ → C(K, V))
    (hc : ∀ n, Continuous (Function.uncurry fun t x ↦ F n t x))
    (hd : ∀ n t x, HasDerivAt (fun s ↦ F n s x) (F (n + 1) t x) t) (n : ℕ) (t : ℝ) :
    ‖iteratedDeriv n (fun t ↦ G (toSource (F 0 t))) t‖ ≤ C₀ * ‖toSource (F n t)‖ := by
  rw [iteratedDeriv_joinedInverse_compact_source G toSource F hc hd n]
  exact hG _

end Tangential

end NLW
