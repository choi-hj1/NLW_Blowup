module

public import NLW.Acoustic.SeedInnerBounds
public import NLW.Acoustic.SeedTaperMain
import NLW.Acoustic.SeedTaperMeanRot
import NLW.Acoustic.SeedTaperGood
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform bounds of `Γ` and `R̂₀`

Proposition 4.3. The coefficient `Γ` and the leading velocity `R̂₀` ((4.11)) on the logarithmic
interval, `(Γ + R̂₀)⁻¹`, and the first slow derivatives of `Γ` and `R̂₀` are bounded for small `ε`
by a constant which depends on the bounds of the traces at `κ = 1` and on the right end of the
interval, not on its length. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

universe u v

namespace SeedTaperTraces

open SeedTaperAtlas

private theorem abs_mul_log_le {u R : ℝ} (hu : 0 < u) (hR : u ≤ R) : |u * Real.log u| ≤ 1 + R ^ 2 := by
  have hR₀ : 0 ≤ R ^ 2 := sq_nonneg R
  rcases le_total u 1 with h | h
  · have h₁ := Real.abs_log_mul_self_lt u hu h
    rw [mul_comm]
    linarith only [h₁, hR₀]
  · have h₁ := Real.log_nonneg h
    have h₂ := Real.log_le_sub_one_of_pos hu
    rw [abs_of_nonneg (mul_nonneg hu.le h₁)]
    have h₃ : u * Real.log u ≤ u * u := mul_le_mul_of_nonneg_left (by linarith only [h₂]) hu.le
    have h₄ : u * u ≤ R * R := mul_le_mul hR hR hu.le (hu.le.trans hR)
    rw [sq]
    linarith only [h₃, h₄]

/-- Proposition 4.3: for small `ε` the coefficient `Γ` is at least `c`, the leading velocity `R̂₀`
and `(Γ + R̂₀)⁻¹` are positive, and `Γ`, `R̂₀`, `(Γ + R̂₀)⁻¹` and the first derivatives of `Γ` and
`R̂₀` in the radius and in the chart position are at most `C₀`. The constant `C₀` depends on the
bounds `B` and `c > 0` of the traces and on the right end `hi` only; the threshold for `ε` may
depend on the traces. -/
theorem exists_seedInner_root_bound (B : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (hi : ℝ) : ∃ C₀ ≥ (0 : ℝ),
    ∀ {ι : Type u} {K : Type v} {S : SeedTaperAtlas ι K} {T : SeedTaperTraces S} {M ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi}
      {hε₀ : ε₀ < 1}, T.SeedInnerBounds B c → ∀ hs : T.Small M hi ε₀ hM hhi hε₀, ∃ ε₁ > (0 : ℝ),
        ∀ k : {k // S.eps (S.base k) ≤ ε₀}, S.eps (S.base k.1) ≤ ε₁ → ∀ q ∈ (S.layer M hi ε₀ hM hhi hε₀).dom k,
          (c ≤ hs.coeff.gap k q ∧ 0 < hs.coeff.root k q ∧ 0 < hs.coeff.rate k q) ∧
          (|hs.coeff.gap k q| ≤ C₀ ∧ |hs.coeff.root k q| ≤ C₀ ∧ |hs.coeff.rate k q| ≤ C₀) ∧
          (seedTaperDir ((1, 0), 0) hs.coeff.gap k q = 0 ∧ |seedTaperDir ((1, 0), 0) hs.coeff.root k q| ≤ C₀) ∧
          ∀ a : Plane, |(S.layer M hi ε₀ hM hhi hε₀).slowRot a hs.coeff.gap k q| ≤ C₀ ∧
            |(S.layer M hi ε₀ hM hhi hε₀).slowRot a hs.coeff.root k q| ≤ C₀ := by
  let R := Real.exp (|hi| / c)
  have hR : 0 < R := Real.exp_pos _
  let b := |B 0| + |B 1|
  have hb₀ : 0 ≤ |B 0| := abs_nonneg _
  have hb₁ : 0 ≤ |B 1| := abs_nonneg _
  let X := (1 + R ^ 2) * |B 1| * c⁻¹
  have hX : 0 ≤ X := by positivity
  have hci : 0 < c⁻¹ := inv_pos.mpr hc
  refine ⟨b + R + 1 + X + c⁻¹, by positivity, ?_⟩
  intro ι K S T M ε₀ hM hhi hε₀ hT hs
  obtain ⟨e₁, he₁, hlow⟩ := hT.gap_lower
  obtain ⟨e₂, he₂, hval⟩ := hT.gap 0
  obtain ⟨e₃, he₃, hslow⟩ := hT.gap_slow
  refine ⟨min e₁ (min e₂ e₃), by positivity, fun k hk q hq ↦ ?_⟩
  let A := S.layer M hi ε₀ hM hhi hε₀
  let C := hs.coeff
  have hgap : S.Good T.gap := ⟨T.gap_prop.cls, T.gap_global⟩
  have hgq : c ≤ C.gap k q := hlow k.1 (hk.trans (min_le_left _ _)) q.1.2 hq.1.2 q.2
  have hgv : |C.gap k q| ≤ |B 0| := (hval k.1 (hk.trans ((min_le_right _ _).trans (min_le_left _ _))) q.1.2 hq.1.2 q.2 []
    le_rfl).trans (le_abs_self _)
  have hgpos := hc.trans_le hgq
  have hroot : 0 < C.root k q := C.gap_prop.root_pos hq
  have hrootR : C.root k q ≤ R := by
    refine (layer_root_le_exp hgpos).trans (Real.exp_le_exp.mpr ?_)
    have h1 : q.1.1 < hi := hq.1.1.2
    have h3 : 0 ≤ |hi| := abs_nonneg hi
    rcases le_total q.1.1 0 with h2 | h2
    · exact (div_nonpos_of_nonpos_of_nonneg h2 hgpos.le).trans (div_nonneg h3 hc.le)
    · exact div_le_div₀ h3 (h1.le.trans (le_abs_self hi)) hc hgq
  have hrate : 0 < C.rate k q := C.gap_prop.rate_pos hq
  have hratec : C.rate k q ≤ c⁻¹ := inv_anti₀ hc (hgq.trans (le_add_of_nonneg_right hroot.le))
  have hgr : seedTaperDir ((1, 0), 0) C.gap k q = 0 := C.gap_prop.dir_radial hq
  have hsg (a : Plane) : |A.slowRot a C.gap k q| ≤ |B 1| := by
    have h₁ : A.slowRot a C.gap k q = S.slowRot a T.gap k.1 ((0, q.1.2), q.2) := by
      rw [slowRot_eq, slowRot_eq]
      exact dir_traceAt T.lo_eq hgap hq _
    rw [h₁]
    exact (hslow k.1 (hk.trans ((min_le_right _ _).trans (min_le_right _ _))) q.1.2 hq.1.2 q.2 a).trans (le_abs_self _)
  have hC : 0 ≤ X + c⁻¹ := by positivity
  refine ⟨⟨hgq, hroot, hrate⟩, ⟨?_, ?_, ?_⟩, ⟨hgr, ?_⟩, fun a ↦ ⟨?_, ?_⟩⟩
  · simp only [b]
    linarith only [hgv, hR, hC, hb₁]
  · rw [abs_of_pos hroot]
    simp only [b]
    linarith only [hrootR, hC, hb₀, hb₁]
  · rw [abs_of_pos hrate]
    simp only [b]
    linarith only [hratec, hX, hR, hb₀, hb₁]
  · have h₁ : seedTaperDir ((1, 0), 0) C.root k q = C.root k q * C.rate k q := C.gap_prop.dir_radial_root hq
    have h₂ := C.gap_prop.rate_mul hq
    have h₃ : C.root k q * C.rate k q ≤ 1 := by
      have h₄ : C.gap k q * C.rate k q + C.root k q * C.rate k q = 1 := by
        rw [← add_mul]
        exact h₂
      linarith only [h₄, mul_pos hgpos hrate]
    rw [h₁, abs_of_pos (mul_pos hroot hrate)]
    simp only [b]
    linarith only [h₃, hR, hC, hb₀, hb₁]
  · refine (hsg a).trans ?_
    simp only [b]
    linarith only [hR, hC, hb₀]
  · -- The derivative of `R̂₀` in a chart direction.
    have h₁ : A.slowRot a C.root k q = -(C.root k q * Real.log (C.root k q) * (A.slowRot a C.gap k q * C.rate k q)) := by
      rw [slowRot_eq, slowRot_eq]
      refine (C.gap_prop.dir_root _ hq).trans ?_
      change C.root k q * ((0 - Real.log (C.root k q) * _) * C.rate k q) = _
      ring
    have h₂ : |A.slowRot a C.root k q| ≤ X := by
      rw [h₁, abs_neg, abs_mul, abs_mul (A.slowRot a C.gap k q), abs_of_pos hrate]
      change _ ≤ (1 + R ^ 2) * |B 1| * c⁻¹
      rw [mul_assoc (1 + R ^ 2)]
      exact mul_le_mul (abs_mul_log_le hroot hrootR) (mul_le_mul (hsg a) hratec hrate.le hb₁) (by positivity) (by positivity)
    refine h₂.trans ?_
    simp only [b]
    linarith only [hR, hb₀, hb₁, hci]

end SeedTaperTraces

end NLW
