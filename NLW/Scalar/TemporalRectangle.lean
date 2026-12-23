module

public import NLW.Scalar.TemporalWeightedCell
public import NLW.Scalar.TemporalFrozenMap
public import NLW.Scalar.TemporalMovingCell
import NLW.Scalar.TemporalGluing

/-! # Frozen Fourier rectangle estimates

The weak time equation is taken in order-minus-two Fourier coordinates. One joint
velocity profile represents the resulting derivative on the whole time tail and
satisfies the frozen estimate on every scheduled time and frequency rectangle.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal RealInnerProductSpace

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "ST" => ℝ × Space

variable {A t K : ℕ → ℝ} {γ h δ s a : ℝ}

/-- An almost everywhere strongly measurable curve in the order-minus-two chart
has a jointly measurable unweighted Fourier profile, obtained by multiplying
a measurable representative of its coordinates by the squared Japanese bracket. -/
theorem exists_measurable_temporal_fourier_profile {v : ℝ → L²}
    (hv : AEStronglyMeasurable v (volume.restrict (Ioi a))) :
    ∃ V : ST → ℂ, Measurable V ∧
      ∀ᵐ x ∂volume.restrict (Ioi a),
        v x =ᵐ[volume] fun ξ ↦ (japaneseBracket ξ ^ (2 : ℕ))⁻¹ • V (x, ξ) := by
  obtain ⟨Q, hQ, hrep⟩ := exists_measurable_prod_representative hv
  refine ⟨fun z ↦ japaneseBracket z.2 ^ (2 : ℕ) • Q z, ?_, ?_⟩
  · exact ((lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd).pow_const
      (2 : ℕ)).smul hQ
  · filter_upwards [hrep] with x hx
    filter_upwards [hx] with ξ hξ
    rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (japaneseBracket_pos ξ).ne'), one_smul]
    exact hξ.symm

private theorem aestronglyMeasurable_tail_of_local_memLp {v : ℝ → L²}
    (hv : ∀ b, a < b → MemLp v 2 (volume.restrict (Ioo a b))) :
    AEStronglyMeasurable v (volume.restrict (Ioi a)) := by
  have hcover : (⋃ n : ℕ, Ioo a (n : ℝ)) = Ioi a := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact hn.1
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt x
      exact mem_iUnion.mpr ⟨n, hx, hn⟩
  rw [← hcover, aestronglyMeasurable_iUnion_iff]
  intro n
  by_cases hn : a < (n : ℝ)
  · exact (hv n hn).aestronglyMeasurable
  · rw [Ioo_eq_empty hn, Measure.restrict_empty]
    exact aestronglyMeasurable_zero_measure _

/-- The squared time norm of a frozen shell map, with any power of the constant
inverse cell scale, is exactly the squared mass of the frozen joint profile. -/
theorem lintegral_sq_temporalFrozenShellMap_scaled_eq_rect
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    {b M : ℝ} {k : ℕ} {J : Set ℝ} {u : ℝ → L²} {F : ST → ℂ} (p : ℕ)
    (hF : AEMeasurable F ((volume.prod volume).restrict (J ×ˢ sourceDyadicShell japaneseBracket k)))
    (hu : ∀ᵐ x ∂volume.restrict J,
      u x =ᵐ[volume] fun ξ ↦ (japaneseBracket ξ ^ (2 : ℕ))⁻¹ • F (x, ξ)) :
    (∫⁻ x in J, ‖M⁻¹ ^ p • temporalFrozenShellMap hB t K γ h δ s b k (u x)‖ₑ ^ (2 : ℕ)) =
      ∫⁻ z in J ×ˢ sourceDyadicShell japaneseBracket k,
        ‖sourceTemporalFrozenProfile hB t K γ h δ s b M p F z‖ₑ ^ (2 : ℕ)
          ∂volume.prod volume := by
  let c : ℝ := M⁻¹ ^ p
  have hrep : ∀ᵐ x ∂volume.restrict J, c • u x =ᵐ[volume]
      fun ξ ↦ (japaneseBracket ξ ^ (2 : ℕ))⁻¹ • (c • F (x, ξ)) := by
    filter_upwards [hu] with x hx
    filter_upwards [Lp.coeFn_smul c (u x), hx] with ξ hξ hux
    rw [hξ]
    change c • u x ξ = _
    rw [hux, smul_comm c]
  have hscaledF : AEMeasurable (fun z ↦ c • F z)
      ((volume.prod volume).restrict (J ×ˢ temporalShell k)) :=
    (aemeasurable_const (b := c)).smul hF
  have hscaled := lintegral_sq_temporalFrozenShellMap_eq_rect hB t K γ h δ s b
    (k := k) (J := J) (F := fun z ↦ c • F z) hscaledF hrep
  simp only [map_smul] at hscaled
  convert hscaled using 1
  apply lintegral_congr
  intro z
  rw [sourceTemporalFrozenProfile, ← smul_smul]
  rfl

/-- A Bochner weak second time identity in the order-minus-two chart yields
one weak velocity Fourier profile for all schedule parameters and cells.
The rectangle inequality is expressed with the frozen profiles used by the
moving cell comparison, at scales `1`, `M⁻¹`, and `M⁻²`. -/
theorem exists_temporal_fourier_velocity_with_frozen_rect_bound
    {g h₁ h₂ : ℝ → L²} {gF h₁F h₂F : ST → ℂ}
    (hg : ∀ b, a < b → MemLp g 2 (volume.restrict (Ioo a b)))
    (hh₁ : ∀ b, a < b → MemLp h₁ 2 (volume.restrict (Ioo a b)))
    (hh₂ : ∀ b, a < b → MemLp h₂ 2 (volume.restrict (Ioo a b)))
    (hsecond : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
      (∫ x, deriv (deriv φ) x • g x) + (∫ x, deriv φ x • h₁ x) = ∫ x, φ x • h₂ x)
    (hgF : AEMeasurable gF ((volume.restrict (Ioi a)).prod volume))
    (hh₁F : AEMeasurable h₁F ((volume.restrict (Ioi a)).prod volume))
    (hh₂F : AEMeasurable h₂F ((volume.restrict (Ioi a)).prod volume))
    (hg_rep : ∀ᵐ x ∂volume.restrict (Ioi a),
      g x =ᵐ[volume] fun ξ ↦ (japaneseBracket ξ ^ (2 : ℕ))⁻¹ • gF (x, ξ))
    (hh₁_rep : ∀ᵐ x ∂volume.restrict (Ioi a),
      h₁ x =ᵐ[volume] fun ξ ↦ (japaneseBracket ξ ^ (2 : ℕ))⁻¹ • h₁F (x, ξ))
    (hh₂_rep : ∀ᵐ x ∂volume.restrict (Ioi a),
      h₂ x =ᵐ[volume] fun ξ ↦ (japaneseBracket ξ ^ (2 : ℕ))⁻¹ • h₂F (x, ξ)) :
    ∃ (C : L²) (G : ℝ → L²) (V : ST → ℂ),
      let v (x : ℝ) := h₁ x + (∫ y in a..x, h₂ y) + C
      Measurable V ∧
      (∀ᵐ x ∂volume.restrict (Ioi a),
        v x =ᵐ[volume] fun ξ ↦ (japaneseBracket ξ ^ (2 : ℕ))⁻¹ • V (x, ξ)) ∧
      (∀ b, a < b → MemLp v 2 (volume.restrict (Ioo a b))) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
        (∫ x, deriv φ x • g x) = -(∫ x, φ x • v x)) ∧
      G =ᵐ[volume.restrict (Ioi a)] g ∧
      (∀ l r, a ≤ l → a ≤ r → AbsolutelyContinuousOnInterval G l r) ∧
      (∀ᵐ x ∂volume.restrict (Ioi a), HasDerivAt G (v x) x) ∧
      ∀ {A : ℕ → ℝ} (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
        (t K : ℕ → ℝ) (γ h δ s : ℝ), 0 < h →
        ∀ (m k : ℕ) (j : Fin (sourceCellCount h δ a m k)),
          let R := sourceTimeCell h δ a m k j ×ˢ sourceDyadicShell japaneseBracket k
          let b := sourceTimeNode h δ a m
          let M := sourceCellFrequency h δ a m k
          let F := sourceTemporalFrozenProfile hB t K γ h δ s b M
          let μ := (volume : Measure ℝ).prod (volume : Measure Space)
          (∫⁻ z in R, ‖F 1 V z‖ₑ ^ (2 : ℕ) ∂μ) ≤
            108 * (∫⁻ z in R, ‖F 0 gF z‖ₑ ^ (2 : ℕ) ∂μ) +
            432 * (∫⁻ z in R, ‖F 1 h₁F z‖ₑ ^ (2 : ℕ) ∂μ) +
            1728 * (∫⁻ z in R, ‖F 2 h₂F z‖ₑ ^ (2 : ℕ) ∂μ) := by
  obtain ⟨C, G, hG, hW⟩ := exists_time_primitive_with_weighted_source_cell_estimate hg hh₁ hh₂ hsecond
  obtain ⟨hv, _, hweak, hAC, hderiv, _⟩ := hW (ContinuousLinearMap.id ℝ L²)
  simp only [ContinuousLinearMap.id_apply] at hv hweak hAC hderiv
  obtain ⟨V, hV, hV_rep⟩ :=
    exists_measurable_temporal_fourier_profile (aestronglyMeasurable_tail_of_local_memLp hv)
  refine ⟨C, G, V, hV, hV_rep, hv, hweak, hG, hAC, hderiv, ?_⟩
  intro A hB t K γ h δ s hh m k j R b M F μ
  let J := sourceTimeCell h δ a m k j
  let W := temporalFrozenShellMap hB t K γ h δ s b k
  have hsub : J ⊆ Ioi a := by
    have hJ : J ⊆ sourceTimeInterval h δ a m := by
      change sourceTimeCell h δ a m k j ⊆ _
      rw [← iUnion_sourceTimeCell hh m k]
      exact subset_iUnion (sourceTimeCell h δ a m k) j
    have hab : a ≤ b := by
      rw [← sourceTimeNode_zero h δ a]
      exact (strictMono_sourceTimeNode hh).monotone (Nat.zero_le m)
    exact hJ.trans (fun _ hx ↦ hab.trans_lt hx.1)
  have htime := Measure.restrict_mono_set (volume : Measure ℝ) hsub
  have hrect : μ.restrict R ≤ (volume.restrict (Ioi a)).prod volume := by
    change (volume.prod volume).restrict (J ×ˢ sourceDyadicShell japaneseBracket k) ≤ _
    rw [← Measure.prod_restrict]
    exact Measure.prod_mono htime Measure.restrict_le_self
  have hmass {u : ℝ → L²} {P : ST → ℂ}
      (hP : AEMeasurable P ((volume.restrict (Ioi a)).prod volume))
      (hP_rep : ∀ᵐ x ∂volume.restrict (Ioi a),
        u x =ᵐ[volume] fun ξ ↦ (japaneseBracket ξ ^ (2 : ℕ))⁻¹ • P (x, ξ)) (p : ℕ) :
      (∫⁻ x in J, ‖M⁻¹ ^ p • W (u x)‖ₑ ^ (2 : ℕ)) =
        ∫⁻ z in R, ‖F p P z‖ₑ ^ (2 : ℕ) ∂μ :=
    lintegral_sq_temporalFrozenShellMap_scaled_eq_rect hB p
      (hP.mono_measure hrect) (ae_mono htime hP_rep)
  have hcell := (hW W).2.2.2.2.2 hh m k j
  simpa only [← hmass hV.aemeasurable hV_rep 1, ← hmass hgF hg_rep 0,
    ← hmass hh₁F hh₁_rep 1, ← hmass hh₂F hh₂_rep 2, pow_zero, one_smul, pow_one] using hcell

end NLW
