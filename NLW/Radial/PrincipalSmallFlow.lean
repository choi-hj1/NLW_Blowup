module

public import NLW.Radial.PrincipalSmallCore
public import NLW.Acoustic.AcousticMultiplierAveraging

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.Compact
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Derivatives along translation flows and Lipschitz operators

Section 5.3 (the fields `Y_i`), and Lemma 5.6. A derivative along a strongly continuous isometric
flow `T` is its generator. For fields multiplied by a density `ω` it is corrected by the bounded
operator `L`, the logarithmic derivative of `ω`: the relation `flowDeriv T L u u'` says that `ω F =
u` and `ω (Y F) = u'`.

A bounded operator whose commutators with `T_t` are at most `c |t|` preserves the
domain of the generator, and its commutator with the generator is at most `c`.
This is the only regularity used for the coefficients and for the test fields, so
Lipschitz multipliers are allowed, in particular the joined multiplier across the
interface.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NLW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The derivative along the flow `T` corrected by the bounded operator `L`. -/
@[expose] def flowDeriv (T : AcousticTranslationFlow H) (L : H →L[ℝ] H) (u u' : H) : Prop :=
  HasDerivAt (fun t => T.act t u) (u' + L u) 0

/-- The commutators of `A` with the flow are at most `c |t|`. -/
@[expose] def SmallLip (T : AcousticTranslationFlow H) (A : H →L[ℝ] H) (c : ℝ) : Prop :=
  ∀ (t : ℝ) (u : H), ‖T.act t (A u) - A (T.act t u)‖ ≤ c * |t| * ‖u‖

section Lip

variable {T : AcousticTranslationFlow H} {A B : H →L[ℝ] H} {a b c : ℝ}

theorem SmallLip.mono (h : SmallLip T A a) (hab : a ≤ b) : SmallLip T A b := fun t u =>
  (h t u).trans (by gcongr)

theorem smallLip_zero_of_comm (h : ∀ t u, T.act t (A u) = A (T.act t u)) : SmallLip T A 0 :=
  fun t u => by rw [h, sub_self, norm_zero, zero_mul, zero_mul]

theorem SmallLip.comp (hA : SmallLip T A a) (hB : SmallLip T B b) (ha : 0 ≤ a) :
    SmallLip T (A.comp B) (a * ‖B‖ + ‖A‖ * b) := fun t u => by
  have h₁ := hA t (B u)
  have h₂ := (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hB t u) (norm_nonneg A))
  have h₃ : a * |t| * ‖B u‖ ≤ a * |t| * (‖B‖ * ‖u‖) :=
    mul_le_mul_of_nonneg_left (B.le_opNorm u) (by positivity)
  calc
    _ = ‖(T.act t (A (B u)) - A (T.act t (B u))) + A (T.act t (B u) - B (T.act t u))‖ := by
      rw [map_sub, sub_add_sub_cancel]
      rfl
    _ ≤ a * |t| * (‖B‖ * ‖u‖) + ‖A‖ * (b * |t| * ‖u‖) :=
      (norm_add_le _ _).trans (add_le_add (h₁.trans h₃) h₂)
    _ = _ := by ring

end Lip

section Generator

variable {T : AcousticTranslationFlow H}

private theorem continuous_act_left (T : AcousticTranslationFlow H) (u : H) :
    Continuous fun t => T.act t u :=
  T.continuous_act.comp (continuous_id.prodMk continuous_const)

private theorem inner_act_left (T : AcousticTranslationFlow H) (t : ℝ) (u v : H) :
    ⟪T.act t u, v⟫_ℝ = ⟪u, T.act (-t) v⟫_ℝ := by
  have h : T.act t (T.act (-t) v) = v := by rw [← T.act_add, add_neg_cancel, T.act_zero]
  rw [← (T.act t).inner_map_map u (T.act (-t) v), h]

/-- The derivative corrected by `L` is antisymmetric up to a form of size `2 ‖L‖`. -/
theorem smallSkew_flowDeriv (T : AcousticTranslationFlow H) (L : H →L[ℝ] H) :
    SmallSkew (flowDeriv T L) (2 * ‖L‖) := by
  intro u u' v v' hu hv
  have h := HasDerivAt.inner ℝ hu hv
  have hc : (fun t => ⟪T.act t u, T.act t v⟫_ℝ) = fun _ => ⟪u, v⟫_ℝ :=
    funext fun t => (T.act t).inner_map_map u v
  rw [hc] at h
  have h₀ := h.unique (hasDerivAt_const (0 : ℝ) ⟪u, v⟫_ℝ)
  rw [T.act_zero, T.act_zero, inner_add_left, inner_add_right] at h₀
  have he : ⟪u', v⟫_ℝ + ⟪u, v'⟫_ℝ = -(⟪L u, v⟫_ℝ + ⟪u, L v⟫_ℝ) := by linarith only [h₀]
  rw [he, abs_neg]
  have h₁ : |⟪L u, v⟫_ℝ| ≤ ‖L‖ * (‖u‖ * ‖v‖) := (abs_real_inner_le_norm _ _).trans <| by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (L.le_opNorm u) (norm_nonneg v)
  have h₂ : |⟪u, L v⟫_ℝ| ≤ ‖L‖ * (‖u‖ * ‖v‖) := (abs_real_inner_le_norm _ _).trans <| by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (L.le_opNorm v) (norm_nonneg u)
  exact (abs_add_le _ _).trans (by linarith only [h₁, h₂])

variable [CompleteSpace H]

/-- A bounded family of vectors has a weak limit along an ultrafilter. -/
private theorem exists_weak_limit {q : ℝ → H} {C : ℝ} (hq : ∀ t, ‖q t‖ ≤ C)
    (l : Ultrafilter ℝ) : ∃ v : H, ∀ w, Tendsto (fun t => ⟪q t, w⟫_ℝ) l (𝓝 ⟪v, w⟫_ℝ) := by
  have hb (w : H) : ∃ y : ℝ, |y| ≤ C * ‖w‖ ∧ Tendsto (fun t => ⟪q t, w⟫_ℝ) l (𝓝 y) := by
    have hm : ∀ᶠ t in (l : Filter ℝ), ⟪q t, w⟫_ℝ ∈ Icc (-(C * ‖w‖)) (C * ‖w‖) :=
      Eventually.of_forall fun t => abs_le.1 ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hq t) (norm_nonneg w)))
    obtain ⟨y, hy, hle⟩ := (isCompact_Icc (a := -(C * ‖w‖)) (b := C * ‖w‖)).ultrafilter_le_nhds
      (l.map fun t => ⟪q t, w⟫_ℝ) (by rwa [Ultrafilter.coe_map, le_principal_iff, mem_map])
    exact ⟨y, abs_le.2 hy, hle⟩
  choose y hy hlim using hb
  let f : H →ₗ[ℝ] ℝ :=
    { toFun := y
      map_add' := fun w z => tendsto_nhds_unique (hlim (w + z)) <| by
        simpa only [inner_add_right] using (hlim w).add (hlim z)
      map_smul' := fun r w => tendsto_nhds_unique (hlim (r • w)) <| by
        simpa only [real_inner_smul_right, RingHom.id_apply, smul_eq_mul] using
          (hlim w).const_mul r }
  let g : H →L[ℝ] ℝ := f.mkContinuous C fun w => hy w
  refine ⟨(InnerProductSpace.toDual ℝ H).symm g, fun w => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact hlim w

/-- A vector whose increments along the flow are at most `C |t|` is in the domain
of the generator. -/
theorem exists_hasDerivAt_act_of_le (T : AcousticTranslationFlow H) {u : H} {C : ℝ}
    (h : ∀ t, ‖T.act t u - u‖ ≤ C * |t|) :
    ∃ u', HasDerivAt (fun t => T.act t u) u' 0 := by
  let q : ℝ → H := fun t => t⁻¹ • (T.act t u - u)
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (h 1)
    simpa using this
  have hq (t : ℝ) : ‖q t‖ ≤ C := by
    rcases eq_or_ne t 0 with rfl | ht
    · simpa [q] using hC
    · rw [norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ (abs_pos.2 ht), mul_comm]
      exact h t
  let l : Ultrafilter ℝ := Ultrafilter.of (𝓝[≠] (0 : ℝ))
  have hl : (l : Filter ℝ) ≤ 𝓝[≠] (0 : ℝ) := Ultrafilter.of_le _
  obtain ⟨v, hv⟩ := exists_weak_limit hq l
  refine ⟨v, ?_⟩
  have hcont (z : H) : Continuous fun t => T.act t z := continuous_act_left T z
  have hint (z : H) (a b : ℝ) : IntervalIntegrable (fun t => T.act t z) volume a b :=
    (hcont z).intervalIntegrable a b
  -- the increment is the integral of the translates of the weak limit
  have hinc (s : ℝ) : T.act s u - u = ∫ r in (0 : ℝ)..s, T.act r v := by
    refine ext_inner_right ℝ fun w => ?_
    let z : H := ∫ r in (0 : ℝ)..s, T.act (-r) w
    have hzi : IntervalIntegrable (fun r => T.act (-r) w) volume 0 s :=
      ((hcont w).comp continuous_neg).intervalIntegrable 0 s
    have h₁ : ⟪∫ r in (0 : ℝ)..s, T.act r v, w⟫_ℝ = ⟪v, z⟫_ℝ := by
      rw [real_inner_comm]
      change (innerSL ℝ w) (∫ r in (0 : ℝ)..s, T.act r v) =
        (innerSL ℝ v) (∫ r in (0 : ℝ)..s, T.act (-r) w)
      rw [← (innerSL ℝ w).intervalIntegral_comp_comm (hint v 0 s),
        ← (innerSL ℝ v).intervalIntegral_comp_comm hzi]
      refine intervalIntegral.integral_congr fun r _ => ?_
      change ⟪w, T.act r v⟫_ℝ = ⟪v, T.act (-r) w⟫_ℝ
      rw [real_inner_comm, inner_act_left]
    rw [h₁]
    refine tendsto_nhds_unique ?_ (hv z)
    -- the Steklov averages of the orbit
    let f : ℝ → ℝ := fun r => ⟪T.act r u, w⟫_ℝ
    have hf : Continuous f := (hcont u).inner continuous_const
    have hfi (a b : ℝ) : IntervalIntegrable f volume a b := hf.intervalIntegrable a b
    have hqz (t : ℝ) : ⟪q t, z⟫_ℝ =
        t⁻¹ * ((∫ r in s..s + t, f r) - ∫ r in (0 : ℝ)..t, f r) := by
      have h₂ : ⟪T.act t u - u, z⟫_ℝ = (∫ r in (0 : ℝ)..s, f (r + t)) - ∫ r in (0 : ℝ)..s, f r := by
        change (innerSL ℝ (T.act t u - u)) (∫ r in (0 : ℝ)..s, T.act (-r) w) = _
        rw [← (innerSL ℝ (T.act t u - u)).intervalIntegral_comp_comm hzi,
          ← intervalIntegral.integral_sub (f := fun r => f (r + t))
            ((hf.comp (continuous_id.add continuous_const)).intervalIntegrable 0 s) (hfi 0 s)]
        refine intervalIntegral.integral_congr fun r _ => ?_
        change ⟪T.act t u - u, T.act (-r) w⟫_ℝ = ⟪T.act (r + t) u, w⟫_ℝ - ⟪T.act r u, w⟫_ℝ
        rw [T.act_add, inner_act_left T r (T.act t u), inner_act_left T r u, inner_sub_left]
      rw [real_inner_smul_left, h₂, intervalIntegral.integral_comp_add_right, zero_add]
      congr 1
      rw [intervalIntegral.integral_interval_sub_interval_comm (hfi _ _) (hfi _ _) (hfi _ _),
        intervalIntegral.integral_symm t 0, intervalIntegral.integral_symm (s + t) s]
      ring
    have hd (a : ℝ) : Tendsto (fun t => t⁻¹ * ∫ r in a..a + t, f r) l (𝓝 (f a)) := by
      have h₃ := (intervalIntegral.integral_hasDerivAt_right (hfi a a)
        (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt)
      have h₄ := (hasDerivAt_iff_tendsto_slope_zero.1 h₃).mono_left hl
      simpa only [intervalIntegral.integral_same, sub_zero, smul_eq_mul] using h₄
    have h₅ := (hd s).sub (hd 0)
    simp only [zero_add] at h₅
    have h₆ : ⟪T.act s u - u, w⟫_ℝ = f s - f 0 := by
      simp only [f, T.act_zero, inner_sub_left]
    rw [h₆]
    refine h₅.congr fun t => ?_
    rw [hqz, mul_sub]
  have hder := (intervalIntegral.integral_hasDerivAt_right (hint v 0 0)
    ((hcont v).stronglyMeasurableAtFilter _ _) (hcont v).continuousAt).const_add u
  rw [T.act_zero] at hder
  refine hder.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  change T.act s u = u + ∫ r in (0 : ℝ)..s, T.act r v
  rw [← hinc s, add_sub_cancel]

/-- An operator with Lipschitz commutators along the flow preserves the domain of
the generator, and its commutator with the generator has the same bound. -/
theorem SmallLip.smallComm_zero {A : H →L[ℝ] H} {c : ℝ} (h : SmallLip T A c) :
    SmallComm (fun u u' => HasDerivAt (fun t => T.act t u) u' 0) A c := by
  intro u u' hu
  have hinc : ∀ t, ‖T.act t u - u‖ ≤ ‖u'‖ * |t| := fun t => by
    have hd (s : ℝ) : HasDerivAt (fun r => T.act r u) (T.act s u') s := by
      have h₀ : HasDerivAt (fun r => T.act r u) u' (s - s) := by rwa [sub_self]
      have h₁ := (T.act s).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
        (h₀.comp_sub_const s s)
      refine h₁.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
      change T.act r u = T.act s (T.act (r - s) u)
      rw [← T.act_add, add_sub_cancel]
    have h₂ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
      (f := fun r => T.act r u) (f' := fun r => T.act r u') (C := ‖u'‖) (s := univ) (x := 0)
      (y := t) (fun r _ => (hd r).hasDerivWithinAt) (fun r _ => ((T.act r).norm_map u').le)
      convex_univ (mem_univ _) (mem_univ _)
    simpa only [T.act_zero, sub_zero, Real.norm_eq_abs] using h₂
  obtain ⟨v, hv⟩ := exists_hasDerivAt_act_of_le T (u := A u) (C := c * ‖u‖ + ‖A‖ * ‖u'‖)
    fun t => by
      have h₁ := (A.le_opNorm (T.act t u - u)).trans
        (mul_le_mul_of_nonneg_left (hinc t) (norm_nonneg A))
      calc
        _ = ‖(T.act t (A u) - A (T.act t u)) + A (T.act t u - u)‖ := by
          rw [map_sub, sub_add_sub_cancel]
        _ ≤ c * |t| * ‖u‖ + ‖A‖ * (‖u'‖ * |t|) := (norm_add_le _ _).trans (add_le_add (h t u) h₁)
        _ = _ := by ring
  refine ⟨v, hv, ?_⟩
  -- the commutator with the difference quotient
  have hlim : Tendsto (fun t : ℝ => t⁻¹ • (T.act t (A u) - A (T.act t u))) (𝓝[≠] 0)
      (𝓝 (v - A u')) := by
    have h₁ := hasDerivAt_iff_tendsto_slope_zero.1 (hv.sub (A.hasFDerivAt.comp_hasDerivAt 0 hu))
    refine h₁.congr fun t => ?_
    simp only [Pi.sub_apply, Function.comp_apply, zero_add, T.act_zero, sub_self, sub_zero]
  refine le_of_tendsto hlim.norm ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < |t| := abs_pos.2 ht
  rw [norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ ht']
  exact (h t u).trans_eq (by ring)

/-- The commutator with the corrected derivative. The correction costs the
commutator with the logarithmic derivative of the density. -/
theorem SmallLip.smallComm {A L : H →L[ℝ] H} {c d : ℝ} (h : SmallLip T A c)
    (hL : ∀ u, ‖A (L u) - L (A u)‖ ≤ d * ‖u‖) : SmallComm (flowDeriv T L) A (c + d) := by
  intro u u' hu
  obtain ⟨v, hv, hvn⟩ := h.smallComm_zero hu
  refine ⟨v - L (A u), ?_, ?_⟩
  · change HasDerivAt _ (v - L (A u) + L (A u)) 0
    rwa [sub_add_cancel]
  · calc
      _ = ‖(v - A (u' + L u)) + (A (L u) - L (A u))‖ := by
        rw [map_add]
        congr 1
        abel
      _ ≤ c * ‖u‖ + d * ‖u‖ := (norm_add_le _ _).trans (add_le_add hvn (hL u))
      _ = _ := by ring

end Generator

end NLW
