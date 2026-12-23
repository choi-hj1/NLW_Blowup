module

public import NLW.Acoustic.OuterFlatCauchyNorm

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Embedding on the flat torus

Appendix B.2: a smooth periodic function in dimension four is bounded by the square integral norms
of its derivatives through order four. At most one derivative in each variable is used.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped Topology ContDiff

private theorem abs_le_unit {φ φ' : ℝ → ℝ} (h : ∀ s, HasDerivAt φ (φ' s) s) (hc : Continuous φ')
    (hp : Function.Periodic φ 1) (a : ℝ) : |φ a| ≤ ∫ s, (|φ s| + |φ' s|) ∂flatUnit := by
  have hφ : Continuous φ := continuous_iff_continuousAt.mpr fun s ↦ (h s).continuousAt
  have int {g : ℝ → ℝ} (hg : Continuous g) : Integrable g flatUnit :=
    hg.continuousOn.integrableOn_compact isCompact_Icc
  obtain ⟨b, hb, hab⟩ := hp.exists_mem_Ico₀ one_pos a
  rw [hab]
  have key : ∀ s ∈ Icc (0 : ℝ) 1, |φ b| ≤ |φ s| + ∫ r, |φ' r| ∂flatUnit := by
    intro s hs
    have h₁ : ∫ r in s..b, φ' r = φ b - φ s :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ h r) (hc.intervalIntegrable _ _)
    have h₂ : |∫ r in s..b, φ' r| ≤ ∫ r, |φ' r| ∂flatUnit := by
      have h₀ := intervalIntegral.norm_integral_le_integral_norm_uIoc (f := φ') (a := s) (b := b)
        (μ := volume)
      simp only [Real.norm_eq_abs] at h₀
      refine h₀.trans ?_
      refine setIntegral_mono_set (int hc.abs) (ae_of_all _ fun r ↦ abs_nonneg _)
        (ae_of_all _ fun r hr ↦ ?_)
      rw [mem_uIoc] at hr
      rcases hr with hr | hr
      · exact ⟨hs.1.trans hr.1.le, hr.2.trans hb.2.le⟩
      · exact ⟨hb.1.trans hr.1.le, hr.2.trans hs.2⟩
    rw [h₁] at h₂
    have h₃ := abs_sub_abs_le_abs_sub (φ b) (φ s)
    linarith only [h₂, h₃]
  have hi : Integrable (fun _ : ℝ ↦ |φ b|) flatUnit := integrable_const _
  have h₁ : ∫ _, |φ b| ∂flatUnit ≤ ∫ s, (|φ s| + ∫ r, |φ' r| ∂flatUnit) ∂flatUnit :=
    setIntegral_mono_on hi (int (hφ.abs.add continuous_const)) measurableSet_Icc key
  have h₂ : ∫ s, (|φ s| + ∫ r, |φ' r| ∂flatUnit) ∂flatUnit =
      ∫ s, |φ s| ∂flatUnit + ∫ _, (∫ r, |φ' r| ∂flatUnit) ∂flatUnit :=
    integral_add (int hφ.abs) (integrable_const _)
  have h₃ : ∫ s, (|φ s| + |φ' s|) ∂flatUnit = ∫ s, |φ s| ∂flatUnit + ∫ s, |φ' s| ∂flatUnit :=
    integral_add (int hφ.abs) (int hc.abs)
  rw [integral_const, probReal_univ, one_smul] at h₁
  rw [h₂, integral_const, probReal_univ, one_smul] at h₁
  rwa [h₃]

private theorem integrable_square {h : ℝ × ℝ → ℝ} (hh : Continuous h) :
    Integrable h (flatUnit.prod flatUnit) := by
  have e : flatUnit.prod flatUnit = volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    unfold flatUnit
    rw [Measure.prod_restrict, Measure.volume_eq_prod]
  rw [e]
  exact hh.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

/-- Embedding in two variables. -/
private theorem abs_le_square {g g₁ g₂ g₁₂ : ℝ × ℝ → ℝ}
    (h₁ : ∀ a b, HasDerivAt (fun s ↦ g (s, b)) (g₁ (a, b)) a)
    (h₂ : ∀ a b, HasDerivAt (fun s ↦ g (a, s)) (g₂ (a, b)) b)
    (h₁₂ : ∀ a b, HasDerivAt (fun s ↦ g₁ (a, s)) (g₁₂ (a, b)) b)
    (hg : Continuous g) (c₁ : Continuous g₁) (c₂ : Continuous g₂) (c₁₂ : Continuous g₁₂)
    (p₁ : ∀ b, Function.Periodic (fun s ↦ g (s, b)) 1)
    (p₂ : ∀ a, Function.Periodic (fun s ↦ g (a, s)) 1)
    (p₁₂ : ∀ a, Function.Periodic (fun s ↦ g₁ (a, s)) 1) (p : ℝ × ℝ) :
    |g p| ≤ ∫ q, (|g q| + |g₂ q| + (|g₁ q| + |g₁₂ q|)) ∂(flatUnit.prod flatUnit) := by
  have hc : Continuous fun q ↦ |g q| + |g₂ q| + (|g₁ q| + |g₁₂ q|) := by fun_prop
  have int {g : ℝ → ℝ} (hg : Continuous g) : Integrable g flatUnit :=
    hg.continuousOn.integrableOn_compact isCompact_Icc
  rw [integral_prod _ (integrable_square hc)]
  have h₀ := abs_le_unit (φ := fun s ↦ g (s, p.2)) (φ' := fun s ↦ g₁ (s, p.2))
    (fun s ↦ h₁ s p.2) (by fun_prop) (p₁ p.2) p.1
  refine h₀.trans (integral_mono (int (by fun_prop)) (integrable_square hc).integral_prod_left
    fun s ↦ ?_)
  have k₁ := abs_le_unit (φ := fun r ↦ g (s, r)) (φ' := fun r ↦ g₂ (s, r)) (h₂ s) (by fun_prop)
    (p₂ s) p.2
  have k₂ := abs_le_unit (φ := fun r ↦ g₁ (s, r)) (φ' := fun r ↦ g₁₂ (s, r)) (h₁₂ s)
    (by fun_prop) (p₁₂ s) p.2
  have e : ∫ r, (|g (s, r)| + |g₂ (s, r)| + (|g₁ (s, r)| + |g₁₂ (s, r)|)) ∂flatUnit =
      ∫ r, (|g (s, r)| + |g₂ (s, r)|) ∂flatUnit + ∫ r, (|g₁ (s, r)| + |g₁₂ (s, r)|) ∂flatUnit :=
    integral_add (int (by fun_prop)) (int (by fun_prop))
  exact (add_le_add k₁ k₂).trans_eq e.symm

variable {f : FlatPoint → ℝ}

private theorem deriv_line (hf : IsFlat f) (l : BootLetter) (x : FlatPoint) {γ : ℝ → FlatPoint}
    {s : ℝ} (hγ : ∀ r, γ r = x + r • flatDir l) :
    HasDerivAt (fun r ↦ f (γ r)) (flatWord [l] f (γ s)) s := by
  have h := hasDerivAt_flatWord hf l x s
  rw [hγ s]
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by simp only [hγ r])

private theorem periodic_line (hf : IsFlat f) (l : BootLetter) (x : FlatPoint) {γ : ℝ → FlatPoint}
    (hγ : ∀ r, γ r = x + r • flatDir l) : Function.Periodic (fun r ↦ f (γ r)) 1 := fun r ↦ by
  have h := hf.periodic l (x + r • flatDir l)
  change f (γ (r + 1)) = f (γ r)
  rw [hγ, hγ, add_smul, one_smul, ← add_assoc]
  exact h

private theorem line_inl (p : ℝ × ℝ) (a : ℝ) (r : ℝ) :
    ((p, (r, a)) : FlatPoint) = (p, (0, a)) + r • flatDir (Sum.inl 0) := by simp [flatDir]

private theorem line_inl' (p : ℝ × ℝ) (a : ℝ) (r : ℝ) :
    ((p, (a, r)) : FlatPoint) = (p, (a, 0)) + r • flatDir (Sum.inl 1) := by simp [flatDir]

private theorem line_inr (q : ℝ × ℝ) (a : ℝ) (r : ℝ) :
    (((r, a), q) : FlatPoint) = ((0, a), q) + r • flatDir (Sum.inr 0) := by simp [flatDir]

private theorem line_inr' (q : ℝ × ℝ) (a : ℝ) (r : ℝ) :
    (((a, r), q) : FlatPoint) = ((a, 0), q) + r • flatDir (Sum.inr 1) := by simp [flatDir]

private theorem abs_le_angles (hf : IsFlat f) (p q : ℝ × ℝ) :
    |f (p, q)| ≤ ∫ r, (|f (p, r)| + |flatWord [Sum.inl 1] f (p, r)| +
      (|flatWord [Sum.inl 0] f (p, r)| + |flatWord [Sum.inl 1, Sum.inl 0] f (p, r)|))
        ∂(flatUnit.prod flatUnit) := by
  have c (w : List BootLetter) : Continuous fun r ↦ flatWord w f (p, r) :=
    (hf.word w).continuous.comp (by fun_prop)
  exact abs_le_square (g := fun r ↦ f (p, r)) (g₁ := fun r ↦ flatWord [Sum.inl 0] f (p, r))
    (g₂ := fun r ↦ flatWord [Sum.inl 1] f (p, r))
    (g₁₂ := fun r ↦ flatWord [Sum.inl 1, Sum.inl 0] f (p, r))
    (fun a b ↦ deriv_line hf _ _ (line_inl p b)) (fun a b ↦ deriv_line hf _ _ (line_inl' p a))
    (fun a b ↦ deriv_line (hf.word [Sum.inl 0]) _ _ (line_inl' p a)) (c []) (c _) (c _) (c _)
    (fun b ↦ periodic_line hf _ _ (line_inl p b)) (fun a ↦ periodic_line hf _ _ (line_inl' p a))
    (fun a ↦ periodic_line (hf.word [Sum.inl 0]) _ _ (line_inl' p a)) q

private theorem abs_le_slow (hf : IsFlat f) (p q : ℝ × ℝ) :
    |f (p, q)| ≤ ∫ r, (|f (r, q)| + |flatWord [Sum.inr 1] f (r, q)| +
      (|flatWord [Sum.inr 0] f (r, q)| + |flatWord [Sum.inr 1, Sum.inr 0] f (r, q)|))
        ∂(flatUnit.prod flatUnit) := by
  have c (w : List BootLetter) : Continuous fun r ↦ flatWord w f (r, q) :=
    (hf.word w).continuous.comp (by fun_prop)
  exact abs_le_square (g := fun r ↦ f (r, q)) (g₁ := fun r ↦ flatWord [Sum.inr 0] f (r, q))
    (g₂ := fun r ↦ flatWord [Sum.inr 1] f (r, q))
    (g₁₂ := fun r ↦ flatWord [Sum.inr 1, Sum.inr 0] f (r, q))
    (fun a b ↦ deriv_line hf _ _ (line_inr q b)) (fun a b ↦ deriv_line hf _ _ (line_inr' q a))
    (fun a b ↦ deriv_line (hf.word [Sum.inr 0]) _ _ (line_inr' q a)) (c []) (c _) (c _) (c _)
    (fun b ↦ periodic_line hf _ _ (line_inr q b)) (fun a ↦ periodic_line hf _ _ (line_inr' q a))
    (fun a ↦ periodic_line (hf.word [Sum.inr 0]) _ _ (line_inr' q a)) p

/-- Four words suffice in the slow variables; after them the angles are used. -/
private theorem abs_le_integral (hf : IsFlat f) {K : ℝ}
    (hK : ∀ w : List BootLetter, w.length ≤ 4 → flatNorm (flatWord w f) ≤ K) (x : FlatPoint) :
    |f x| ≤ 16 * K := by
  let G : FlatPoint → ℝ := fun y ↦ |f y| + |flatWord [Sum.inr 1] f y| +
    (|flatWord [Sum.inr 0] f y| + |flatWord [Sum.inr 1, Sum.inr 0] f y|)
  have c (w : List BootLetter) : Continuous (flatWord w f) := (hf.word w).continuous
  let H (u : List BootLetter) : FlatPoint → ℝ := fun y ↦ |flatWord u f y| +
    |flatWord ([Sum.inl 1] ++ u) f y| + (|flatWord ([Sum.inl 0] ++ u) f y| +
      |flatWord ([Sum.inl 1, Sum.inl 0] ++ u) f y|)
  have hH (u : List BootLetter) : Continuous (H u) := by
    have h₀ := c u
    have h₁ := c ([Sum.inl 1] ++ u)
    have h₂ := c ([Sum.inl 0] ++ u)
    have h₃ := c ([Sum.inl 1, Sum.inl 0] ++ u)
    dsimp only [H]
    fun_prop
  -- The integral of the four functions with one word in the slow variables.
  have hint (u : List BootLetter) (hu : u.length ≤ 2) : ∫ y, H u y ∂flatMeasure ≤ 4 * K := by
    have n (v : List BootLetter) (hv : v.length ≤ 2) :
        ∫ y, |flatWord (v ++ u) f y| ∂flatMeasure ≤ K :=
      (integral_abs_le_flatNorm (c _)).trans (hK _ (by rw [List.length_append]; omega))
    have i (v : List BootLetter) : Integrable (fun y ↦ |flatWord (v ++ u) f y|) flatMeasure :=
      integrable_flat (c _).abs
    have e₁ : ∫ y, H u y ∂flatMeasure = ∫ y, (|flatWord ([] ++ u) f y| +
        |flatWord ([Sum.inl 1] ++ u) f y|) ∂flatMeasure + ∫ y, (|flatWord ([Sum.inl 0] ++ u) f y| +
          |flatWord ([Sum.inl 1, Sum.inl 0] ++ u) f y|) ∂flatMeasure :=
      integral_add ((i []).add (i [Sum.inl 1])) ((i [Sum.inl 0]).add (i [Sum.inl 1, Sum.inl 0]))
    have e₂ := integral_add (i []) (i [Sum.inl 1])
    have e₃ := integral_add (i [Sum.inl 0]) (i [Sum.inl 1, Sum.inl 0])
    have n₀ := n [] (by simp)
    have n₁ := n [Sum.inl 1] (by simp)
    have n₂ := n [Sum.inl 0] (by simp)
    have n₃ := n [Sum.inl 1, Sum.inl 0] (by simp)
    rw [e₁]
    exact (add_le_add (e₂.le.trans (add_le_add n₀ n₁)) (e₃.le.trans (add_le_add n₂ n₃))).trans_eq
      (by ring)
  have hslow := abs_le_slow hf x.1 x.2
  refine hslow.trans ?_
  have hpt (r : ℝ × ℝ) : |f (r, x.2)| + |flatWord [Sum.inr 1] f (r, x.2)| +
      (|flatWord [Sum.inr 0] f (r, x.2)| + |flatWord [Sum.inr 1, Sum.inr 0] f (r, x.2)|) ≤
      ∫ q, (H [] (r, q) + H [Sum.inr 1] (r, q) + (H [Sum.inr 0] (r, q) +
        H [Sum.inr 1, Sum.inr 0] (r, q))) ∂(flatUnit.prod flatUnit) := by
    have i (u : List BootLetter) : Integrable (fun q ↦ H u (r, q)) (flatUnit.prod flatUnit) :=
      integrable_square ((hH u).comp (by fun_prop))
    have k (u : List BootLetter) : |flatWord u f (r, x.2)| ≤
        ∫ q, H u (r, q) ∂(flatUnit.prod flatUnit) := abs_le_angles (hf.word u) r x.2
    have e₁ : ∫ q, (H [] (r, q) + H [Sum.inr 1] (r, q) + (H [Sum.inr 0] (r, q) +
        H [Sum.inr 1, Sum.inr 0] (r, q))) ∂(flatUnit.prod flatUnit) =
        ∫ q, (H [] (r, q) + H [Sum.inr 1] (r, q)) ∂(flatUnit.prod flatUnit) +
          ∫ q, (H [Sum.inr 0] (r, q) + H [Sum.inr 1, Sum.inr 0] (r, q))
            ∂(flatUnit.prod flatUnit) :=
      integral_add ((i []).add (i [Sum.inr 1])) ((i [Sum.inr 0]).add (i [Sum.inr 1, Sum.inr 0]))
    have e₂ := integral_add (i []) (i [Sum.inr 1])
    have e₃ := integral_add (i [Sum.inr 0]) (i [Sum.inr 1, Sum.inr 0])
    rw [e₁]
    exact add_le_add ((add_le_add (k []) (k _)).trans e₂.ge)
      ((add_le_add (k _) (k _)).trans e₃.ge)
  have hS : Continuous fun y ↦ H [] y + H [Sum.inr 1] y + (H [Sum.inr 0] y +
      H [Sum.inr 1, Sum.inr 0] y) := ((hH _).add (hH _)).add ((hH _).add (hH _))
  have hSi := integrable_flat hS
  rw [flatMeasure_eq] at hSi
  have hc₀ := c []
  have hc₁ := c [Sum.inr 1]
  have hc₂ := c [Sum.inr 0]
  have hc₃ := c [Sum.inr 1, Sum.inr 0]
  rw [flatWord_nil] at hc₀
  refine (integral_mono (integrable_square (by fun_prop)) hSi.integral_prod_left hpt).trans ?_
  have e₀ := integral_prod _ hSi
  rw [← flatMeasure_eq] at e₀
  refine e₀.symm.le.trans ?_
  have i (u : List BootLetter) : Integrable (H u) flatMeasure := integrable_flat (hH u)
  have e₁ : ∫ y, (H [] y + H [Sum.inr 1] y + (H [Sum.inr 0] y + H [Sum.inr 1, Sum.inr 0] y))
      ∂flatMeasure = ∫ y, (H [] y + H [Sum.inr 1] y) ∂flatMeasure +
        ∫ y, (H [Sum.inr 0] y + H [Sum.inr 1, Sum.inr 0] y) ∂flatMeasure :=
    integral_add ((i []).add (i [Sum.inr 1])) ((i [Sum.inr 0]).add (i [Sum.inr 1, Sum.inr 0]))
  have e₂ := integral_add (i []) (i [Sum.inr 1])
  have e₃ := integral_add (i [Sum.inr 0]) (i [Sum.inr 1, Sum.inr 0])
  refine e₁.le.trans ((add_le_add (e₂.le.trans (add_le_add (hint _ (by simp)) (hint _ (by simp))))
    (e₃.le.trans (add_le_add (hint _ (by simp)) (hint _ (by simp))))).trans_eq (by ring))

/-- Embedding in dimension four: a smooth periodic function is bounded by the
square integral norms of its derivatives through order four. -/
theorem IsFlat.abs_le (hf : IsFlat f) {K : ℝ}
    (hK : ∀ w : List BootLetter, w.length ≤ 4 → flatNorm (flatWord w f) ≤ K) (x : FlatPoint) :
    |f x| ≤ 16 * K := abs_le_integral hf hK x

end NLW
