module

public import NLW.Acoustic.OuterFlatCauchyChart
public import NLW.Acoustic.OuterFlatCauchyDifference

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outgoing difference system on the flat torus

Section 4.4, (4.19), and Lemma B.4(iii): the difference system is extended to a symmetric system on
the torus. The time matrix is modified where it is small and the reciprocal of `R` where the unknown
is large, so the extension has smooth periodic coefficients and a positive time matrix. Where
neither modification is active the two systems coincide.
-/

public section

namespace NLW

open Set
open scoped Topology ContDiff

namespace IsFlatCoefficient

variable {A : Type*} [Fintype A] {Φ Ψ : ℝ × FlatPoint × (A → ℝ) → ℝ}

theorem const (r : ℝ) : IsFlatCoefficient fun _ : ℝ × FlatPoint × (A → ℝ) ↦ r :=
  ⟨contDiff_const, fun _ _ _ _ ↦ rfl⟩

theorem add (hΦ : IsFlatCoefficient Φ) (hΨ : IsFlatCoefficient Ψ) :
    IsFlatCoefficient fun p ↦ Φ p + Ψ p :=
  ⟨hΦ.smooth.add hΨ.smooth, fun t l x z ↦ by rw [hΦ.periodic, hΨ.periodic]⟩

theorem sub (hΦ : IsFlatCoefficient Φ) (hΨ : IsFlatCoefficient Ψ) :
    IsFlatCoefficient fun p ↦ Φ p - Ψ p :=
  ⟨hΦ.smooth.sub hΨ.smooth, fun t l x z ↦ by rw [hΦ.periodic, hΨ.periodic]⟩

theorem mul (hΦ : IsFlatCoefficient Φ) (hΨ : IsFlatCoefficient Ψ) :
    IsFlatCoefficient fun p ↦ Φ p * Ψ p :=
  ⟨hΦ.smooth.mul hΨ.smooth, fun t l x z ↦ by rw [hΦ.periodic, hΨ.periodic]⟩

theorem sum {κ : Type*} (s : Finset κ) {F : κ → ℝ × FlatPoint × (A → ℝ) → ℝ}
    (hF : ∀ k, IsFlatCoefficient (F k)) : IsFlatCoefficient fun p ↦ ∑ k ∈ s, F k p :=
  ⟨ContDiff.sum fun k _ ↦ (hF k).smooth, fun t l x z ↦
    Finset.sum_congr rfl fun k _ ↦ (hF k).periodic t l x z⟩

theorem comp {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hΦ : IsFlatCoefficient Φ) :
    IsFlatCoefficient fun p ↦ g (Φ p) :=
  ⟨hg.comp hΦ.smooth, fun t l x z ↦ by rw [hΦ.periodic]⟩

theorem coord (a : A) : IsFlatCoefficient fun p : ℝ × FlatPoint × (A → ℝ) ↦ p.2.2 a :=
  ⟨contDiff_pi.mp (contDiff_snd.comp contDiff_snd :
    ContDiff ℝ ∞ fun p : ℝ × FlatPoint × (A → ℝ) ↦ p.2.2) a, fun _ _ _ _ ↦ rfl⟩

theorem time {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    IsFlatCoefficient fun p : ℝ × FlatPoint × (A → ℝ) ↦ g p.1 :=
  ⟨hg.comp contDiff_fst, fun _ _ _ _ ↦ rfl⟩

theorem pull (o : ℝ × ℝ) (L : ℝ) {f : OuterChartPoint → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : OuterChartPeriodic f) :
    IsFlatCoefficient fun p : ℝ × FlatPoint × (A → ℝ) ↦ flatPull o L f p.1 p.2.1 :=
  ⟨(contDiff_flatPull hf).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)),
    fun t l x _ ↦ flatPull_periodic hp t l x⟩

end IsFlatCoefficient

/-- Periodicity of the profile functions in the angles. -/
structure OuterProfile.Periodic (O : OuterProfile) : Prop where
  Q : OuterChartPeriodic O.Q
  r : OuterChartPeriodic O.r
  e : OuterChartPeriodic O.e

namespace OuterProfile

variable {O : OuterProfile} {F : OuterFrame} {ε : ℝ}

theorem Periodic.speed (h : O.Periodic) : OuterChartPeriodic (O.speed F ε) :=
  (h.Q.directional (0, F.D)).map₂ h.r fun a b ↦ 1 + ε * a + ε ^ 2 * b

theorem Periodic.d₁ (h : O.Periodic) : OuterChartPeriodic (O.d₁ ε) :=
  (h.Q.directional (1, 0)).map₂ (outerChartPeriodic_const (0 : ℝ)) fun a _ ↦ -(ε * a)

theorem Periodic.d (h : O.Periodic) : OuterChartPeriodic (O.d ε) :=
  h.d₁.map₂ (outerChartPeriodic_const (0 : ℝ)) fun a _ ↦ 1 + ε * a

theorem Periodic.dir (h : O.Periodic) (V : InwardTraceParameters) :
    OuterChartPeriodic (outerDir V O.Q) := h.Q.directional _

theorem Periodic.a₁ (h : O.Periodic) : OuterChartPeriodic (O.a₁ F ε) := by
  have hsum : OuterChartPeriodic fun z ↦ ∑ v, outerDir (F.Y ε v) O.Q z * outerDir (F.Y ε v) O.Q z :=
    OuterChartPeriodic.sum _ fun v ↦ (h.dir _).map₂ (h.dir _) (· * ·)
  have h₁ := (h.dir F.D).map₂ (h.r.map₂ (h.speed (F := F) (ε := ε)) fun a b ↦ (a, b)) fun a b ↦
    (a * a + ε * a * b.1 - b.1) * b.2⁻¹
  exact (h₁.map₂ h.Q (· - ·)).map₂ hsum fun a b ↦ a - 1 / 4 * b

theorem Periodic.T₁ (h : O.Periodic) (j : BootLetter) : OuterChartPeriodic (O.T₁ F ε j) := by
  have hs : OuterChartPeriodic fun z ↦ ∑ v, outerCoeff (F.Y ε v) j * outerDir (F.Y ε v) O.Q z :=
    OuterChartPeriodic.sum _ fun v ↦ (h.dir _).map₂ (outerChartPeriodic_const (0 : ℝ))
      fun b _ ↦ outerCoeff (F.Y ε v) j * b
  exact (h.d₁ (ε := ε)).map₂ hs fun x y ↦ outerCoeff F.D j * x - 1 / 2 * ((1 + ε * x) * y)

theorem Periodic.reaction (h : O.Periodic) : OuterChartPeriodic (O.reaction F ε) := by
  have hsum : OuterChartPeriodic fun z ↦ ∑ v, outerDir (F.Y ε v) (outerDir (F.Y ε v) O.Q) z :=
    OuterChartPeriodic.sum _ fun v ↦ (h.dir _).directional (0, F.Y ε v)
  have h₁ := (h.d (ε := ε)).map₂ hsum fun a b ↦ 1 / 4 * (a * b)
  have h₂ := ((h.speed (F := F) (ε := ε)).directional (1, 0)).map₂ (h.speed (F := F) (ε := ε))
    fun a b ↦ a * (b⁻¹ * b⁻¹)
  exact h₁.map₂ h₂ fun a b ↦ -a - b

/-- The extension of the difference system to the flat torus. The component
`none` is the velocity difference and `some v` are the gradient differences. -/
@[expose] noncomputable def flatSystem (O : OuterProfile) (F : OuterFrame) (ε : ℝ) (o : ℝ × ℝ)
    (L c : ℝ) : FlatSystem (Option (Fin 2)) where
  mass a p := match a with
    | none => flatFloor c (p.1 + ε ^ 2 * flatPull o L (O.a₁ F ε) p.1 p.2.1 -
        flatPull o L (fun z ↦ (O.speed F ε z)⁻¹) p.1 p.2.1 *
          flatQuotient (flatPull o L (fun z ↦ (O.speed F ε z)⁻¹) p.1 p.2.1 * p.2.2 none))
    | some _ => 1
  flux i a b p := match a, b with
    | none, none => (flatScale L i)⁻¹ * (outerCoeff F.D i / ε + flatPull o L (O.T₁ F ε i) p.1 p.2.1)
    | none, some v => (flatScale L i)⁻¹ *
        (outerCoeff (F.Y ε v) i / (2 * ε) * flatPull o L (O.d ε) p.1 p.2.1)
    | some v, none => (flatScale L i)⁻¹ *
        (outerCoeff (F.Y ε v) i / (2 * ε) * flatPull o L (O.d ε) p.1 p.2.1)
    | some _, some _ => 0
  source a p := match a with
    | none => -ε ^ 2 * (flatPull o L (O.d ε) p.1 p.2.1 * flatPull o L O.e p.1 p.2.1) -
        (flatPull o L (O.reaction F ε) p.1 p.2.1 +
          flatPull o L (outerChartTime (O.speed F ε)) p.1 p.2.1 *
            flatPull o L (fun z ↦ (O.speed F ε z)⁻¹) p.1 p.2.1 *
              (flatPull o L (fun z ↦ (O.speed F ε z)⁻¹) p.1 p.2.1 *
                flatQuotient (flatPull o L (fun z ↦ (O.speed F ε z)⁻¹) p.1 p.2.1 * p.2.2 none))) *
          p.2.2 none
    | some v => ∑ i, (-(outerCoeff (F.Y ε v) i / (2 * ε)) *
        flatPull o L (outerChartSpace i (O.d ε)) p.1 p.2.1) * p.2.2 none

/-- The extended system has smooth periodic coefficients and a positive time
matrix. -/
theorem isRegular_flatSystem (hO : O.Smooth) (hp : O.Periodic) (hU : ∀ z, O.speed F ε z ≠ 0)
    (o : ℝ × ℝ) (L : ℝ) {c : ℝ} (hc : 0 < c) :
    (O.flatSystem F ε o L c).IsRegular (min c 1) := by
  have hsys := hO.system (F := F) (ε := ε) (w := fun _ ↦ 0) (p := fun _ _ ↦ 0) hU contDiff_const
    (fun _ ↦ contDiff_const) fun z ↦ by simpa using hU z
  have hUi : ContDiff ℝ ∞ fun z ↦ (O.speed F ε z)⁻¹ := hO.speed.inv hU
  have hUp : OuterChartPeriodic fun z ↦ (O.speed F ε z)⁻¹ :=
    (hp.speed (F := F) (ε := ε)).map₂ (outerChartPeriodic_const (0 : ℝ)) fun a _ ↦ a⁻¹
  have hD := contDiff_outerDir hO.Q F.D
  have hY (v) := contDiff_outerDir hO.Q (F.Y ε v)
  have ha : ContDiff ℝ ∞ (O.a₁ F ε) :=
    (((((hD.mul hD).add ((contDiff_const.mul hD).mul hO.r)).sub hO.r).mul hUi).sub hO.Q).sub
      (contDiff_const.mul (ContDiff.sum fun v _ ↦ (hY v).mul (hY v)))
  have kU := IsFlatCoefficient.pull (A := Option (Fin 2)) o L hUi hUp
  have kq := (kU.mul (IsFlatCoefficient.coord none)).comp contDiff_flatQuotient
  have kd := IsFlatCoefficient.pull (A := Option (Fin 2)) o L (hO.d (ε := ε)) hp.d
  refine ⟨lt_min hc one_pos, fun a ↦ ?_, fun a p ↦ ?_, fun i a b ↦ ?_, fun i a b t x z z' ↦ ?_,
    fun i a b p ↦ ?_, fun a ↦ ?_⟩
  · rcases a with _ | v
    · have k := ((IsFlatCoefficient.time (A := Option (Fin 2)) contDiff_id).add
        ((IsFlatCoefficient.const (ε ^ 2)).mul (IsFlatCoefficient.pull o L ha hp.a₁))).sub
          (kU.mul kq)
      exact IsFlatCoefficient.comp (g := flatFloor c) (contDiff_flatFloor c) k
    · exact IsFlatCoefficient.const 1
  · rcases a with _ | v
    · exact (min_le_left _ _).trans (le_flatFloor hc _)
    · exact min_le_right _ _
  · rcases a with _ | v <;> rcases b with _ | v'
    · exact (IsFlatCoefficient.const _).mul ((IsFlatCoefficient.const _).add
        (IsFlatCoefficient.pull o L (hsys.T₁ i) (hp.T₁ i)))
    · exact (IsFlatCoefficient.const _).mul ((IsFlatCoefficient.const _).mul kd)
    · exact (IsFlatCoefficient.const _).mul ((IsFlatCoefficient.const _).mul kd)
    · exact IsFlatCoefficient.const 0
  · rcases a with _ | v <;> rcases b with _ | v' <;> rfl
  · rcases a with _ | v <;> rcases b with _ | v' <;> rfl
  · rcases a with _ | v
    · exact ((IsFlatCoefficient.const _).mul (kd.mul (IsFlatCoefficient.pull o L hO.e hp.e))).sub
        (((IsFlatCoefficient.pull o L hsys.c₀ hp.reaction).add (((IsFlatCoefficient.pull o L
          (contDiff_outerChartTime hO.speed) ((hp.speed (F := F) (ε := ε)).directional (1, 0))).mul
            kU).mul (kU.mul kq))).mul (IsFlatCoefficient.coord none))
    · exact IsFlatCoefficient.sum Finset.univ (F := fun i p ↦ (-(outerCoeff (F.Y ε v) i /
        (2 * ε)) * flatPull o L (outerChartSpace i (O.d ε)) p.1 p.2.1) * p.2.2 none) fun i ↦
          ((IsFlatCoefficient.const _).mul (IsFlatCoefficient.pull o L
            (contDiff_outerChartSpace hO.d i) (hp.d.directional (0, outerChartDirection i)))).mul
              (IsFlatCoefficient.coord none)

/-- Where the modifications are not active, the first equation of the extended system is the
velocity equation of (4.19). -/
theorem flatSystem_defect_none {o : ℝ × ℝ} {L c : ℝ} (hc : 0 < c) {t : ℝ}
    {u q : Option (Fin 2) → FlatPoint → ℝ} {x : FlatPoint} {w : ℝ} (hw : u none x = w)
    (hU : O.speed F ε (t, flatChart o L x) ≠ 0)
    (hsmall : |(O.speed F ε (t, flatChart o L x))⁻¹ * w| ≤ 1 / 2)
    (hA : 2 * c ≤ t + ε ^ 2 * O.a₁ F ε (t, flatChart o L x) - w *
      ((O.speed F ε (t, flatChart o L x))⁻¹ * (O.speed F ε (t, flatChart o L x) + w)⁻¹)) :
    (O.flatSystem F ε o L c).defect t u q none x =
      (t + ε ^ 2 * O.a₁ F ε (t, flatChart o L x) - w *
        ((O.speed F ε (t, flatChart o L x))⁻¹ * (O.speed F ε (t, flatChart o L x) + w)⁻¹)) *
          q none x +
      ∑ i, (outerCoeff F.D i / ε + O.T₁ F ε i (t, flatChart o L x)) *
        ((flatScale L i)⁻¹ * flatWord [i] (u none) x) +
      O.d ε (t, flatChart o L x) / (2 * ε) * ∑ i, ∑ v, outerCoeff (F.Y ε v) i *
        ((flatScale L i)⁻¹ * flatWord [i] (u (some v)) x) +
      (O.reaction F ε (t, flatChart o L x) + w * (outerChartTime (O.speed F ε) (t, flatChart o L x) *
        ((O.speed F ε (t, flatChart o L x))⁻¹ * (O.speed F ε (t, flatChart o L x))⁻¹ *
          (O.speed F ε (t, flatChart o L x) + w)⁻¹))) * w +
      ε ^ 2 * (O.d ε (t, flatChart o L x) * O.e (t, flatChart o L x)) := by
  set Z : OuterChartPoint := (t, flatChart o L x)
  set U := O.speed F ε Z
  have hq : flatQuotient (U⁻¹ * w) = w * (U + w)⁻¹ := by
    rw [flatQuotient_eq hsmall]
    have h₁ : 1 + U⁻¹ * w = U⁻¹ * (U + w) := by
      rw [mul_add, inv_mul_cancel₀ hU]
    rw [h₁, mul_inv, inv_inv]
    have h₂ : U⁻¹ * w * (U * (U + w)⁻¹) = (U⁻¹ * U) * (w * (U + w)⁻¹) := by ring
    rw [h₂, inv_mul_cancel₀ hU, one_mul]
  have hm : flatSubst ((O.flatSystem F ε o L c).mass none) t u x =
      t + ε ^ 2 * O.a₁ F ε Z - w * (U⁻¹ * (U + w)⁻¹) := by
    change flatFloor c (t + ε ^ 2 * O.a₁ F ε Z - U⁻¹ * flatQuotient (U⁻¹ * u none x)) = _
    rw [hw, hq]
    have e : t + ε ^ 2 * O.a₁ F ε Z - U⁻¹ * (w * (U + w)⁻¹) =
        t + ε ^ 2 * O.a₁ F ε Z - w * (U⁻¹ * (U + w)⁻¹) := by ring
    rw [e, flatFloor_eq hc hA]
  have hs : flatSubst ((O.flatSystem F ε o L c).source none) t u x = -ε ^ 2 * (O.d ε Z * O.e Z) -
      (O.reaction F ε Z + outerChartTime (O.speed F ε) Z * U⁻¹ * (U⁻¹ * (w * (U + w)⁻¹))) * w := by
    change -ε ^ 2 * (O.d ε Z * O.e Z) - (O.reaction F ε Z + outerChartTime (O.speed F ε) Z * U⁻¹ *
      (U⁻¹ * flatQuotient (U⁻¹ * u none x))) * u none x = _
    rw [hw, hq]
  have hf : ∑ i, ∑ b, flatSubst ((O.flatSystem F ε o L c).flux i none b) t u x *
      flatWord [i] (u b) x = ∑ i, (outerCoeff F.D i / ε + O.T₁ F ε i Z) *
        ((flatScale L i)⁻¹ * flatWord [i] (u none) x) + O.d ε Z / (2 * ε) *
          ∑ i, ∑ v, outerCoeff (F.Y ε v) i * ((flatScale L i)⁻¹ * flatWord [i] (u (some v)) x) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_option]
    congr 1
    · change (flatScale L i)⁻¹ * (outerCoeff F.D i / ε + O.T₁ F ε i Z) * _ = _
      ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      change (flatScale L i)⁻¹ * (outerCoeff (F.Y ε v) i / (2 * ε) * O.d ε Z) * _ = _
      ring
  unfold FlatSystem.defect FlatSystem.force
  rw [hm, hs, hf]
  ring

/-- The other equations of the extended system are the gradient equations of (4.19). -/
theorem flatSystem_defect_some {o : ℝ × ℝ} {L c : ℝ} {t : ℝ}
    {u q : Option (Fin 2) → FlatPoint → ℝ} {x : FlatPoint} (v : Fin 2) :
    (O.flatSystem F ε o L c).defect t u q (some v) x = q (some v) x +
      1 / (2 * ε) * ∑ i, outerCoeff (F.Y ε v) i * (O.d ε (t, flatChart o L x) *
        ((flatScale L i)⁻¹ * flatWord [i] (u none) x) +
          outerChartSpace i (O.d ε) (t, flatChart o L x) * u none x) := by
  set Z : OuterChartPoint := (t, flatChart o L x)
  have hm : flatSubst ((O.flatSystem F ε o L c).mass (some v)) t u x = 1 := rfl
  have hs : flatSubst ((O.flatSystem F ε o L c).source (some v)) t u x =
      ∑ i, (-(outerCoeff (F.Y ε v) i / (2 * ε)) * outerChartSpace i (O.d ε) Z) * u none x := rfl
  have hf : ∑ i, ∑ b, flatSubst ((O.flatSystem F ε o L c).flux i (some v) b) t u x *
      flatWord [i] (u b) x = ∑ i, (flatScale L i)⁻¹ * (outerCoeff (F.Y ε v) i / (2 * ε) * O.d ε Z) *
        flatWord [i] (u none) x := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_option]
    have h₀ : ∑ v', flatSubst ((O.flatSystem F ε o L c).flux i (some v) (some v')) t u x *
        flatWord [i] (u (some v')) x = 0 :=
      Finset.sum_eq_zero fun v' _ ↦ zero_mul _
    rw [h₀, add_zero]
    rfl
  unfold FlatSystem.defect FlatSystem.force
  rw [hm, hs, hf, one_mul, sub_eq_add_neg]
  congr 1
  rw [neg_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end OuterProfile

end NLW
