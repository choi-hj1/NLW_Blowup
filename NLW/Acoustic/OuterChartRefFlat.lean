module

public import NLW.Acoustic.OuterChartRefGraphWords
import all NLW.Acoustic.OuterChartRefGraphWords
import all NLW.Acoustic.OuterSlowRetract
import all NLW.Acoustic.OuterSlowFlatJet
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalTensorSolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The background of a height against its flat part

Section 6.3, for the proof of (6.9), and Section 4.5. In every word through a fixed order the
background of a height, without a comparison potential, differs from its flat part by at most a
constant times `ε⁻² (σ (1 + σ)³ + J⁻¹)`, where `σ` bounds the derivatives of the height in the sense
of `OuterChartRefHeightWords` and `J` is the radius.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Angles" => ℝ × ℝ
local notation "Bg" => FiniteAcousticBackground
local notation "MixedLetter" => AcousticMixedLetter
local notation "ω" => mixedWordWeight

private theorem word_shift {J a : ℝ} {f : ℝ × E → ℝ} {q : ℝ × E} (hf : ContDiff ℝ ∞ f) (w : List MixedLetter) :
    dampingAmbientWord J (fun z ↦ f z + a) w q = dampingAmbientWord J f w q + if w = [] then a else 0 := by
  have h := outerSlowWord_affine (J := J) (A := f) (q := q) (Eventually.of_forall fun _ ↦ hf.contDiffAt) a (1 : ℝ) w
  have e : (fun z ↦ f z + a) = fun z ↦ a + f z • (1 : ℝ) := funext fun z ↦ by
    rw [smul_eq_mul, mul_one, add_comm]
  rw [e, h, smul_eq_mul, mul_one, add_comm]

/-- The words of the background of a height against those of its flat part, with weights. -/
theorem exists_outerChartRef_flatPart_words {pole : UnitSphere} {ρ : Space → UnitSphere}
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) {r : ℝ}
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap pole r) (Ω : Angles) (M : ℕ) :
    ∃ K ≥ (1 : ℝ), ∀ {ε J lam σ : ℝ} {h : Phys → ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ J → 0 < lam → lam ≤ 1 →
      ContDiff ℝ ∞ h → (∀ x, fderiv ℝ h x (1, (0, 0), 0) ≠ 0) → ∀ (t : ℝ) (θ : Angles) (y : UnitSphere),
      OuterChartRefHeightWords J lam σ M h (t, (θ, (ρ (y : Space) : Space))) →
      let b := outerExactCapWord .outgoing ε J Ω h (fun _ ↦ 0) pole ρ (t, (θ, (y : Space)))
      ∀ w, w.length ≤ M → ω lam lam w * ‖b w - outerSlowFlatWord b w‖ ≤
        K * (ε⁻¹ ^ 2 * (σ * (1 + σ) ^ 3 + J⁻¹)) := by
  obtain ⟨c, hc₁, hbounds⟩ := exists_outerChartRef_heightBounds hρ hcap Ω M
  have hc₀ : 0 ≤ c := zero_le_one.trans hc₁
  let K₀ := 5 * (2 ^ M * ((1 + c + 2 ^ M * c + 3 * (2 ^ M * (2 ^ M * c * c))) * (2 ^ M * (2 ^ M * (c * c)) +
        (1 + 3 * (2 ^ M * c)) * (2 ^ M * c + 2 ^ M * (2 ^ M * (2 ^ M * (c * c))))))) +
          3 * (2 ^ M * (2 ^ M * c * c)) + c
  have hK₀ : 1 ≤ K₀ := by
    refine hc₁.trans (le_add_of_nonneg_left ?_)
    positivity
  refine ⟨K₀ * c ^ 4, one_le_mul_of_one_le_of_one_le hK₀ (one_le_pow₀ hc₁), ?_⟩
  intro ε J lam σ h hε hε₁ hJ hl hl₁ hh hrate t θ y H b w hw
  obtain ⟨B, hB₁⟩ := hbounds hJ hl hl₁ hh hrate t θ y H
  set q : ℝ × E := (t, (θ, (y : Space))) with hq
  let F := outerExactCapBackground .outgoing ε J Ω h (fun _ ↦ 0) pole ρ
  have hF : ContDiff ℝ ∞ F := contDiff_outerExactCapBackground hε.ne' hh contDiff_const hrate hρ hcap
  have hσ : 0 ≤ σ := H.rate_one.nonneg
  have hεi : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε₁
  have hJp : 0 ≤ J⁻¹ := (inv_pos.mpr (zero_lt_one.trans_le hJ)).le
  have hω : 0 < ω lam lam w := mixedWordWeight_pos hl hl w
  set U := K₀ * c ^ 4 * (ε⁻¹ ^ 2 * (σ * (1 + σ) ^ 3 + J⁻¹)) with hU
  have hU₀ : 0 ≤ U := by positivity
  -- The two sizes.
  have hs : K₀ * (ε⁻¹ ^ 2 * (c * σ * (1 + c * σ) * (1 + c * σ * (1 + c * σ)) + J⁻¹)) ≤ U := by
    have h₁ : 1 + c * σ ≤ c * (1 + σ) := by linarith only [hc₁]
    have hcσ : 0 ≤ c * σ := mul_nonneg hc₀ hσ
    have h₂ : 1 + c * σ * (1 + c * σ) ≤ (1 + c * σ) ^ 2 := by linarith only [hcσ, mul_nonneg hcσ hcσ]
    have h₃ : c * σ * (1 + c * σ) * (1 + c * σ * (1 + c * σ)) ≤
        c * σ * (c * (1 + σ)) * (c * (1 + σ)) ^ 2 := by gcongr; exact h₂.trans (by gcongr)
    have h₄ : J⁻¹ ≤ c ^ 4 * J⁻¹ := le_mul_of_one_le_left hJp (one_le_pow₀ hc₁)
    calc _ ≤ K₀ * (ε⁻¹ ^ 2 * (c * σ * (c * (1 + σ)) * (c * (1 + σ)) ^ 2 + c ^ 4 * J⁻¹)) := by gcongr
      _ = U := by
        rw [hU]
        ring
  have hsmall : ε⁻¹ * (c * σ) ≤ U := by
    have hcσ : 0 ≤ c * σ := mul_nonneg hc₀ hσ
    refine le_trans ?_ hs
    have h₁ : c * σ ≤ c * σ * (1 + c * σ) * (1 + c * σ * (1 + c * σ)) + J⁻¹ := by
      refine le_add_of_le_of_nonneg ?_ hJp
      rw [mul_assoc]
      refine le_mul_of_one_le_right hcσ (one_le_mul_of_one_le_of_one_le (by linarith only [hcσ]) ?_)
      exact le_add_of_nonneg_right (by positivity)
    have h₂ : ε⁻¹ ≤ ε⁻¹ ^ 2 := by
      rw [sq]
      exact le_mul_of_one_le_left (by positivity) hεi
    calc ε⁻¹ * (c * σ) ≤ ε⁻¹ ^ 2 * (c * σ * (1 + c * σ) * (1 + c * σ * (1 + c * σ)) + J⁻¹) :=
          mul_le_mul h₂ h₁ hcσ (by positivity)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hK₀
  have hsmall₁ : c * σ ≤ U := (le_mul_of_one_le_left (mul_nonneg hc₀ hσ) hεi).trans hsmall
  -- The entries.
  have key (T : Bg →L[ℝ] ℝ) {f : ℝ × E → ℝ} {C : ℝ} (hT : ∀ z, T (F z) = f z)
      (hf : OuterChartRefTame J lam lam 1 M C f q) (hC : C ≤ U) : ‖T (b w)‖ ≤ U / ω lam lam w := by
    have h₁ : T (b w) = dampingAmbientWord J f w q := by
      have h₂ := congrFun (outerExactWord_clm (J := J) T hF w) q
      rw [show (fun z ↦ T (F z)) = f from funext hT] at h₂
      exact h₂.symm
    rw [h₁, le_div_iff₀' hω, Real.norm_eq_abs]
    exact (hf.all le_rfl w hw).trans hC
  let π₁ := ContinuousLinearMap.fst ℝ (((ℝ × ℝ) × ((Fin 4 → ℝ) × (Fin 2 → Fin 3 → ℝ))) ×
    (((Fin 4 → ℝ) × ℝ) × ((Fin 4 → Fin 4 → Fin 5 → ℝ) × Space))) ((AcousticOuterFirstJet × AcousticOuterSecondJet) × ℝ)
  let π₂ := (ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × ((Fin 4 → ℝ) × (Fin 2 → Fin 3 → ℝ)))
    (((Fin 4 → ℝ) × ℝ) × ((Fin 4 → Fin 4 → Fin 5 → ℝ) × Space))).comp π₁
  let π₃ := (ContinuousLinearMap.snd ℝ ((ℝ × ℝ) × ((Fin 4 → ℝ) × (Fin 2 → Fin 3 → ℝ)))
    (((Fin 4 → ℝ) × ℝ) × ((Fin 4 → Fin 4 → Fin 5 → ℝ) × Space))).comp π₁
  let Td : Bg →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.fst ℝ _ _).comp π₂)
  let Ts (k : Fin 4) : Bg →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp π₂))
  let Tg (k : Fin 4) : Bg →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.fst ℝ _ _).comp π₃))
  let Tt : Bg →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.fst ℝ _ _).comp π₃)
  let TΓ (i j : Fin 4) (a : Fin 5) : Bg →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) a).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ Fin 5 → ℝ) j).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ Fin 4 → Fin 5 → ℝ) i).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp π₃))))
  have hweight (z : ℝ × E) (a : Fin 5) : fderiv ℝ (fun x ↦ FiniteGraphNormalization.outgoing.b ε
      (acousticPhysicalHeightSpeed .outgoing ε h x)) (outerSlowRetract ρ z)
        (acousticPhysicalSectionGenerators J Ω (ρ z.2.2 : Space) a) =
          -(2 * ε)⁻¹ * outerChartRefGen J Ω (outerChartRefRate h) a (outerSlowRetract ρ z) := by
    have e : (fun x ↦ FiniteGraphNormalization.outgoing.b ε (acousticPhysicalHeightSpeed .outgoing ε h x)) =
        fun x ↦ -(2 * ε)⁻¹ * outerChartRefRate h x := funext fun x ↦ by
      change -outerChartRefRate h x / (2 * ε) = _
      ring
    rw [e, fderiv_const_mul ((contDiff_outerChartRefRate hh).contDiffAt.differentiableAt (by simp))]
    rfl
  have hgen (a : Fin 5) : OuterChartRefTame J lam lam 1 M (ε⁻¹ * (c * σ)) (fun z ↦
      -(2 * ε)⁻¹ * outerChartRefGen J Ω (outerChartRefRate h) a (outerSlowRetract ρ z)) q := by
    refine ((B.rate_gen a).const_mul _).mono zero_le_one (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hc₀ hσ))
    rw [abs_neg, abs_of_pos (by positivity), mul_inv]
    exact mul_le_of_le_one_left (inv_pos.mpr hε).le (by norm_num)
  have h₁ : ‖Td (b w) - if w = [] then 1 else 0‖ ≤ U / ω lam lam w := by
    have h₂ : Td (b w) - (if w = [] then 1 else 0) =
        dampingAmbientWord J (fun z ↦ -(outerChartRefRate h (outerSlowRetract ρ z) + 1)) w q := by
      have h₃ := congrFun (outerExactWord_clm (J := J) Td hF w) q
      have h₄ := word_shift (J := J) (a := -1) (q := q) (Td.contDiff.comp hF) w
      have h₅ : (fun z ↦ -(outerChartRefRate h (outerSlowRetract ρ z) + 1)) = fun z ↦ (Td ∘ F) z + -1 := by
        funext z
        change _ = -outerChartRefRate h (outerSlowRetract ρ z) + -1
        ring
      rw [h₅, h₄]
      change _ = dampingAmbientWord J (fun z ↦ Td (F z)) w q + _
      rw [h₃]
      change _ = Td (b w) + _
      split_ifs <;> ring
    rw [h₂, le_div_iff₀' hω, Real.norm_eq_abs]
    exact (hB₁.neg.all le_rfl w hw).trans hsmall₁
  have h₂ (k : Fin 4) : ‖Ts k (b w)‖ ≤ U / ω lam lam w := key (Ts k) (fun z ↦ rfl) (B.shear k) hsmall₁
  have h₃ (k : Fin 4) : ‖Tg k (b w)‖ ≤ U / ω lam lam w :=
    key (Tg k) (fun z ↦ hweight z k.succ) (hgen k.succ) hsmall
  have h₄ : ‖Tt (b w)‖ ≤ U / ω lam lam w := key Tt (fun z ↦ hweight z 0) (hgen 0) hsmall
  have h₅ (i j : Fin 4) (a : Fin 5) : ‖TΓ i j a (b w)‖ ≤ U / ω lam lam w :=
    key (TΓ i j a) (fun z ↦ outerChartRef_connection_eq hh hrate pole (ρ z.2.2) (hcap z.2.2) z.1 z.2.1 i j a)
      (B.gamma hl hε hε₁ hJ i j a) ((mul_left_comm _ _ _).le.trans hs)
  rw [← le_div_iff₀' hω]
  have hV₀ : 0 ≤ U / ω lam lam w := div_nonneg hU₀ hω.le
  have hz {V : Type} [NormedAddCommGroup V] (v : V) : ‖v - (v + 0)‖ ≤ U / ω lam lam w := by
    rw [add_zero, sub_self, norm_zero]
    exact hV₀
  have hD : b w - outerSlowFlatWord b w = ((((Td (b w) - if w = [] then 1 else 0, 0),
      ((fun k ↦ Ts k (b w)), 0)), (((fun k ↦ Tg k (b w)), Tt (b w)), ((fun i j a ↦ TΓ i j a (b w)), 0))), 0) := by
    by_cases h₀ : w = []
    · simp only [outerSlowFlatWord, outerSlowFlatPart, outerSlowFlatConst, ite_eq_left h₀]
      ext <;> simp <;> rfl
    · simp only [outerSlowFlatWord, outerSlowFlatPart, ite_eq_right h₀]
      ext <;> simp <;> rfl
  rw [hD]
  have hzero {V : Type} [NormedAddCommGroup V] : ‖(0 : V)‖ ≤ U / ω lam lam w := by
    rw [norm_zero]
    exact hV₀
  refine norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨h₁, hzero⟩,
    norm_prod_le_iff.mpr ⟨(pi_norm_le_iff_of_nonneg hV₀).mpr h₂, hzero⟩⟩, norm_prod_le_iff.mpr
      ⟨norm_prod_le_iff.mpr ⟨(pi_norm_le_iff_of_nonneg hV₀).mpr h₃, h₄⟩, norm_prod_le_iff.mpr
        ⟨(pi_norm_le_iff_of_nonneg hV₀).mpr fun i ↦ (pi_norm_le_iff_of_nonneg hV₀).mpr fun j ↦
          (pi_norm_le_iff_of_nonneg hV₀).mpr fun a ↦ h₅ i j a, hzero⟩⟩⟩, hzero⟩

end NLW
