module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith

/-! # Periodic analytic extension from a rectangle

Integer translates of the rectangle cover the strip. Every nonempty overlap
is convex and contains a real point. The identity theorem turns compatibility
of the real traces into compatibility throughout each overlap.
-/

public section

open Filter Set
open scoped Topology

namespace NLW

/-- The open horizontal strip with imaginary coordinate of absolute value less than `H`. -/
@[expose] def horizontalStrip (H : ℝ) : Set ℂ := {z | |z.im| < H}

/-- The open rectangle centered at zero with half-width `R` and half-height `H`. -/
@[expose] def centeredOpenRectangle (R H : ℝ) : Set ℂ := {z | |z.re| < R ∧ |z.im| < H}

/-- The centered complex rectangle is open. -/
theorem isOpen_centeredOpenRectangle (R H : ℝ) : IsOpen (centeredOpenRectangle R H) :=
  (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)

/-- The centered complex rectangle is convex over the reals. -/
theorem convex_centeredOpenRectangle (R H : ℝ) : Convex ℝ (centeredOpenRectangle R H) := by
  have h : centeredOpenRectangle R H =
      Complex.reLm ⁻¹' Ioo (-R) R ∩ Complex.imLm ⁻¹' Ioo (-H) H := by
    ext z
    change (|z.re| < R ∧ |z.im| < H) ↔ z.re ∈ Ioo (-R) R ∧ z.im ∈ Ioo (-H) H
    simp only [abs_lt, mem_Ioo]
  rw [h]
  exact ((convex_Ioo (-R) R).linear_preimage Complex.reLm).inter
    ((convex_Ioo (-H) H).linear_preimage Complex.imLm)

private theorem eqOn_of_eqOn_real {U : Set ℂ} {A B : ℂ → ℂ} {x : ℝ}
    (hU : IsOpen U) (hconn : IsPreconnected U) (hx : (x : ℂ) ∈ U)
    (hA : AnalyticOnNhd ℂ A U) (hB : AnalyticOnNhd ℂ B U)
    (hreal : ∀ t : ℝ, (t : ℂ) ∈ U → A (t : ℂ) = B (t : ℂ)) : EqOn A B U := by
  have hcast : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] x) (𝓝[≠] (x : ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun t ht heq => ht (Complex.ofReal_injective heq)
  have hnear : ∀ᶠ t : ℝ in 𝓝[≠] x, (t : ℂ) ∈ U :=
    eventually_nhdsWithin_of_eventually_nhds
      (Complex.continuous_ofReal.continuousAt.tendsto (hU.mem_nhds hx))
  exact hA.eqOn_of_preconnected_of_frequently_eq hB hconn hx
    (hcast.frequently (hnear.mono hreal).frequently)

/-- An analytic function on a rectangle of half-width greater than `T` whose
real trace is `2T`-periodic extends analytically to the full strip. The
extension has period `2T` on its entire domain of definition `ℂ`. -/
theorem exists_analyticOnNhd_periodic_strip {T R H : ℝ}
    (hT : 0 < T) (hTR : T < R) (hH : 0 < H) {F : ℂ → ℂ} {f : ℝ → ℂ}
    (hF : AnalyticOnNhd ℂ F (centeredOpenRectangle R H))
    (hf : Function.Periodic f (2 * T))
    (hreal : ∀ x : ℝ, |x| < R → F (x : ℂ) = f x) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (horizontalStrip H) ∧
      Function.Periodic G (↑(2 * T) : ℂ) ∧
      EqOn G F (centeredOpenRectangle R H) ∧ ∀ x : ℝ, G (x : ℂ) = f x := by
  have hp : 0 < 2 * T := mul_pos two_pos hT
  let shift (n : ℤ) : ℝ := (n : ℝ) * (2 * T)
  let D (n : ℤ) : Set ℂ := (fun z : ℂ => z - (shift n : ℂ)) ⁻¹' centeredOpenRectangle R H
  let A (n : ℤ) (z : ℂ) : ℂ := F (z - (shift n : ℂ))
  have hDopen (n : ℤ) : IsOpen (D n) :=
    (isOpen_centeredOpenRectangle R H).preimage (continuous_id.sub continuous_const)
  have hDconvex (n : ℤ) : Convex ℝ (D n) := by
    simpa only [D, sub_eq_add_neg] using
      (convex_centeredOpenRectangle R H).translate_preimage_left (-(shift n : ℂ))
  have hA (n : ℤ) : AnalyticOnNhd ℂ (A n) (D n) := by
    intro z hz
    change AnalyticAt ℂ (F ∘ fun w : ℂ => w - (shift n : ℂ)) z
    have htranslate : AnalyticAt ℂ (fun w : ℂ => w - (shift n : ℂ)) z :=
      analyticAt_id.sub analyticAt_const
    exact AnalyticAt.comp (f := fun w : ℂ => w - (shift n : ℂ)) (x := z)
      (hF _ hz) htranslate
  have hAreal (n : ℤ) (x : ℝ) (hx : (x : ℂ) ∈ D n) : A n (x : ℂ) = f x := by
    have hxR : |x - shift n| < R := by
      simpa only [Complex.sub_re, Complex.ofReal_re] using
        (show |((x : ℂ) - (shift n : ℂ)).re| < R from hx.1)
    change F ((x : ℂ) - (shift n : ℂ)) = f x
    rw [← Complex.ofReal_sub, hreal _ hxR]
    exact hf.sub_int_mul_eq n
  have hoverlap (m n : ℤ) : EqOn (A m) (A n) (D m ∩ D n) := by
    intro z hz
    have hre (k : ℤ) (hk : z ∈ D k) : (z.re : ℂ) ∈ D k := by
      change |((z.re : ℂ) - (shift k : ℂ)).re| < R ∧
        |((z.re : ℂ) - (shift k : ℂ)).im| < H
      exact ⟨by simpa only [Complex.sub_re, Complex.ofReal_re] using hk.1,
        by simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero, abs_zero] using hH⟩
    exact eqOn_of_eqOn_real ((hDopen m).inter (hDopen n))
      (((hDconvex m).inter (hDconvex n)).isPreconnected)
      ⟨hre m hz.1, hre n hz.2⟩ ((hA m).mono inter_subset_left) ((hA n).mono inter_subset_right)
      (fun x hx => (hAreal m x hx.1).trans (hAreal n x hx.2).symm) hz
  let G (z : ℂ) : ℂ := F ⟨toIcoMod hp (-T) z.re, z.im⟩
  have hGrep (z : ℂ) :
      G z = A (toIcoDiv hp (-T) z.re) z := by
    apply congrArg F
    apply Complex.ext
    · exact (self_sub_toIcoDiv_mul hp (-T) z.re).symm
    · simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]
  have hcover (z : ℂ) (hz : z ∈ horizontalStrip H) : z ∈ D (toIcoDiv hp (-T) z.re) := by
    have hmem := toIcoMod_mem_Ico hp (-T) z.re
    change |z.re - (toIcoDiv hp (-T) z.re : ℝ) * (2 * T)| < R ∧ |z.im - 0| < H
    rw [self_sub_toIcoDiv_mul, sub_zero]
    exact ⟨abs_lt.mpr ⟨by linarith only [hmem.1, hTR], by linarith only [hmem.2, hTR]⟩, hz⟩
  have hG (n : ℤ) : EqOn G (A n) (D n) := by
    intro z hz
    have hzStrip : z ∈ horizontalStrip H := by
      change |z.im| < H
      simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
        (show |(z - (shift n : ℂ)).im| < H from hz.2)
    exact (hGrep z).trans (hoverlap _ n ⟨hcover z hzStrip, hz⟩)
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact ((hA _).congr (hDopen _) (hG _).symm) z (hcover z hz)
  · intro z
    simp only [G, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      add_zero, toIcoMod_add_right]
  · simpa only [A, D, shift, Int.cast_zero, zero_mul, Complex.ofReal_zero, sub_zero,
      preimage_id'] using hG 0
  · intro x
    have hx : (x : ℂ) ∈ horizontalStrip H := by
      simpa only [horizontalStrip, mem_ofPred_eq, Complex.ofReal_im, abs_zero] using hH
    exact (hGrep (x : ℂ)).trans (hAreal _ x (hcover _ hx))

/-- A real-valued `2T`-periodic trace on the rectangle of half-width `T + 1/4`
extends analytically to the full strip, without changing the given function
anywhere on the rectangle. -/
theorem exists_analyticOnNhd_periodic_strip_of_real {T H : ℝ}
    (hT : 1 < T) (hH : 0 < H) {F : ℂ → ℂ} {f : ℝ → ℝ}
    (hF : AnalyticOnNhd ℂ F (centeredOpenRectangle (T + 1 / 4) H))
    (hf : Function.Periodic f (2 * T))
    (hreal : ∀ x : ℝ, |x| < T + 1 / 4 → F (x : ℂ) = (f x : ℂ)) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (horizontalStrip H) ∧
      Function.Periodic G (↑(2 * T) : ℂ) ∧
      EqOn G F (centeredOpenRectangle (T + 1 / 4) H) ∧
      ∀ x : ℝ, G (x : ℂ) = (f x : ℂ) :=
  exists_analyticOnNhd_periodic_strip (by linarith only [hT]) (by linarith) hH hF
    (fun x => congrArg ((↑) : ℝ → ℂ) (hf x)) hreal

end NLW
