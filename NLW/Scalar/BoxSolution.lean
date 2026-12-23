module

public import NLW.Scalar.BoxSecondFamily
public import NLW.Scalar.BoxCommute

import NLW.Scalar.BoxProduct
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Classical solutions from weak spatial jets

The two undifferentiated weak time equations determine a smooth representative
of the first family. Its ordinary coordinate derivatives represent the given
jets and satisfy the semilinear equation pointwise on the open domain.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ContDiff Topology

local notation "Coordinates" => Fin 4 → ℝ
local notation "JetFamily" => List (Fin 3) → Coordinates → ℝ

variable {Ω : Set Coordinates} {U V : JetFamily}

/-- Ordinary coordinate differentiation preserves equality on an open set. -/
theorem boxPartial_eqOn {f g : Coordinates → ℝ} (hΩ : IsOpen Ω)
    (h : EqOn f g Ω) (i : Fin 4) : EqOn (boxPartial i f) (boxPartial i g) Ω := by
  intro x hx
  exact congrArg (fun d : Coordinates →L[ℝ] ℝ ↦ d (Pi.single i 1))
    ((h.eventuallyEq_of_mem (hΩ.mem_nhds hx)).fderiv_eq (𝕜 := ℝ))

/-- An ordinary derivative word depends only on the values on the open domain. -/
theorem boxPartialWord_eqOn {f g : Coordinates → ℝ} (hΩ : IsOpen Ω)
    (h : EqOn f g Ω) (s : List (Fin 4)) :
    EqOn (boxPartialWord s f) (boxPartialWord s g) Ω := by
  induction s with
  | nil => exact h
  | cons i s ih => exact boxPartial_eqOn hΩ ih i

/-- A smooth representative agrees pointwise with any supplied continuous root
of the same almost-everywhere class on the open domain. -/
theorem eqOn_continuous_root_of_ae_eq {f q : Coordinates → ℝ} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (hq : ContinuousOn q Ω)
    (he : f =ᵐ[volume.restrict Ω] q) : EqOn f q Ω :=
  Measure.eqOn_open_of_ae_eq he hΩ hf.continuousOn hq

private theorem spatial_word_eqOn (hΩ : IsOpen Ω) (g : JetFamily)
    (hg : ∀ i : Fin 3, ∀ s, EqOn (boxPartial i.succ (g s)) (g (i :: s)) Ω)
    (s : List (Fin 3)) :
    EqOn (boxPartialWord (s.map Fin.succ) (g [])) (g s) Ω := by
  induction s with
  | nil => exact fun _ _ ↦ rfl
  | cons i s ih => exact (boxPartial_eqOn hΩ ih i.succ).trans (hg i s)

private theorem eval_eqOn (p : BoxJetPolynomial Ω) {U' V' : JetFamily}
    (hU : ∀ s, EqOn (U s) (U' s) Ω) (hV : ∀ s, EqOn (V s) (V' s) Ω) :
    EqOn (p.eval U V) (p.eval U' V') Ω := by
  induction p with
  | coeff a ha => exact fun _ _ ↦ rfl
  | u s => exact hU s
  | v s => exact hV s
  | add p q hp hq => exact fun x hx ↦ congrArg₂ (· + ·) (hp hx) (hq hx)
  | mul p q hp hq => exact fun x hx ↦ congrArg₂ (· * ·) (hp hx) (hq hx)

private theorem ae_eq_of_eqOn_box {f g : Coordinates → ℝ} (hΩ : IsOpen Ω)
    (h : EqOn f g Ω) : f =ᵐ[volume.restrict Ω] g :=
  (ae_restrict_iff' hΩ.measurableSet).2 (Eventually.of_forall fun _ hx ↦ h hx)

namespace BoxSemilinearPolynomial

/-- Weak spatial jets and the two base time equations give a smooth solution on
the open domain. The two weak jet families are represented by the ordinary
spatial derivatives of the solution and its time derivative. For each spatial
word, the ordinary second time partial equals the differentiated source
evaluated on those classical jets. -/
theorem exists_classical_solution (p : BoxSemilinearPolynomial Ω) (hΩ : IsOpen Ω)
    (hUs : ∀ (i : Fin 3) s, HasWeakPartialOn Ω i.succ (U s) (U (i :: s)))
    (hVs : ∀ (i : Fin 3) s, HasWeakPartialOn Ω i.succ (V s) (V (i :: s)))
    (hTimeU : HasWeakPartialOn Ω 0 (U []) (V []))
    (hTimeV : HasWeakPartialOn Ω 0 (V []) (p.eval U V)) :
    ∃ q : Coordinates → ℝ, ContDiffOn ℝ ∞ q Ω ∧
      (∀ s : List (Fin 3), U s =ᵐ[volume.restrict Ω] boxPartialWord (s.map Fin.succ) q) ∧
      (∀ s : List (Fin 3), V s =ᵐ[volume.restrict Ω]
        boxPartialWord (s.map Fin.succ) (boxPartial 0 q)) ∧
      (∀ (s : List (Fin 3)) x, x ∈ Ω →
        fderiv ℝ (fun y ↦ fderiv ℝ (boxPartialWord (s.map Fin.succ) q) y (Pi.single 0 1))
            x (Pi.single 0 1) =
          (p.spatialWord s).eval
            (fun w ↦ boxPartialWord (w.map Fin.succ) q)
            (fun w ↦ boxPartialWord (w.map Fin.succ) (boxPartial 0 q)) x) := by
  obtain ⟨Uc, Vc, haeU, haeV, hsp, ht⟩ :=
    p.exists_smooth_representatives hΩ hUs hVs
      (fun _ {_ _ _ _} hf hg hdf hdg hp hq ↦ hp.mul_continuous hq hΩ hf hg hdf hdg)
      hTimeU hTimeV
  have hU (s : List (Fin 3)) :=
    spatial_word_eqOn hΩ Uc (fun i w ↦ (hsp i w).1) s
  have hV (s : List (Fin 3)) :
      EqOn (boxPartialWord (s.map Fin.succ) (boxPartial 0 (Uc []))) (Vc s) Ω :=
    (boxPartialWord_eqOn hΩ (ht []).2.2.1 (s.map Fin.succ)).trans
      (spatial_word_eqOn hΩ Vc (fun i w ↦ (hsp i w).2) s)
  refine ⟨Uc [], (ht []).1, fun s ↦ (haeU s).trans (ae_eq_of_eqOn_box hΩ (hU s).symm),
    fun s ↦ (haeV s).trans (ae_eq_of_eqOn_box hΩ (hV s).symm), ?_⟩
  intro s x hx
  have hleft := boxPartial_eqOn hΩ (boxPartial_eqOn hΩ (hU s) 0) 0
  exact (hleft hx).trans (((ht s).2.2.2 hx).trans
    (eval_eqOn (p.spatialWord s).toJetPolynomial (fun w ↦ (hU w).symm)
      (fun w ↦ (hV w).symm) hx))

/-- If the weak system already has a continuous root, that very function is
smooth on the domain and obeys the second time equation for every spatial word. -/
theorem classical_solution_of_continuous_root (p : BoxSemilinearPolynomial Ω)
    (hΩ : IsOpen Ω) (hUs : ∀ (i : Fin 3) s, HasWeakPartialOn Ω i.succ (U s) (U (i :: s)))
    (hVs : ∀ (i : Fin 3) s, HasWeakPartialOn Ω i.succ (V s) (V (i :: s)))
    (hTimeU : HasWeakPartialOn Ω 0 (U []) (V []))
    (hTimeV : HasWeakPartialOn Ω 0 (V []) (p.eval U V))
    {q : Coordinates → ℝ} (hq : ContinuousOn q Ω) (he : U [] =ᵐ[volume.restrict Ω] q) :
    ContDiffOn ℝ ∞ q Ω ∧
      ∀ (s : List (Fin 3)) x, x ∈ Ω →
        fderiv ℝ (fun y ↦ fderiv ℝ (boxPartialWord (s.map Fin.succ) q) y (Pi.single 0 1))
            x (Pi.single 0 1) =
          (p.spatialWord s).eval
            (fun w ↦ boxPartialWord (w.map Fin.succ) q)
            (fun w ↦ boxPartialWord (w.map Fin.succ) (boxPartial 0 q)) x := by
  obtain ⟨r, hr, haeU, _, hEq⟩ := p.exists_classical_solution hΩ hUs hVs hTimeU hTimeV
  have hqr := (eqOn_continuous_root_of_ae_eq hΩ hr hq ((haeU []).symm.trans he)).symm
  refine ⟨hr.congr hqr, ?_⟩
  intro s x hx
  have hleft := boxPartial_eqOn hΩ
    (boxPartial_eqOn hΩ (boxPartialWord_eqOn hΩ hqr (s.map Fin.succ)) 0) 0
  exact (hleft hx).trans ((hEq s x hx).trans
    (eval_eqOn (p.spatialWord s).toJetPolynomial
      (fun w ↦ boxPartialWord_eqOn hΩ hqr.symm (w.map Fin.succ))
      (fun w ↦ boxPartialWord_eqOn hΩ (boxPartial_eqOn hΩ hqr.symm 0) (w.map Fin.succ)) hx))

end BoxSemilinearPolynomial

private def semilinearFinSum {Ω : Set Coordinates} :
    (n : ℕ) → (Fin n → BoxSemilinearPolynomial Ω) → BoxSemilinearPolynomial Ω
  | 0, _ => .base (.coeff (fun _ ↦ 0) contDiff_const)
  | n + 1, p => .add (p 0) (semilinearFinSum n (fun i ↦ p i.succ))

private theorem eval_semilinearFinSum (n : ℕ) (p : Fin n → BoxSemilinearPolynomial Ω)
    (x : Coordinates) : (semilinearFinSum n p).eval U V x = ∑ i, (p i).eval U V x := by
  induction n with
  | zero =>
    change (0 : ℝ) = ∑ i, (p i).eval U V x
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    change (p 0).eval U V x + (semilinearFinSum n (fun i ↦ p i.succ)).eval U V x = _
    rw [ih]

private def boxRootPower {Ω : Set Coordinates} : ℕ → BoxSpatialPolynomial Ω
  | 0 => .coeff (fun _ ↦ 1) contDiff_const
  | n + 1 => .mul (boxRootPower n) (.u [])

private theorem eval_boxRootPower (n : ℕ) (x : Coordinates) :
    (boxRootPower (Ω := Ω) n).eval U x = U [] x ^ n := by
  induction n with
  | zero => exact (pow_zero _).symm
  | succ n ih =>
    change (boxRootPower (Ω := Ω) n).eval U x * U [] x = _
    rw [ih, pow_succ]

/-- Encode a variable-coefficient wave source, with a finite polynomial in the
undifferentiated root. The coefficient at degree zero is an inhomogeneous term. -/
def boxWavePolynomial {N : ℕ}
    (a : Fin 3 → Fin 3 → Coordinates → ℝ)
    (b c : Fin 3 → Coordinates → ℝ) (d : Coordinates → ℝ)
    (f : Fin N → Coordinates → ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hc : ∀ i, ContDiff ℝ ∞ (c i)) (hd : ContDiff ℝ ∞ d)
    (hf : ∀ l, ContDiff ℝ ∞ (f l)) : BoxSemilinearPolynomial Ω :=
  .add (semilinearFinSum 3 fun i ↦ semilinearFinSum 3 fun j ↦
      .scale (a i j) (ha i j) (.base (.u [i, j])))
    (.add (semilinearFinSum 3 fun i ↦ .scale (b i) (hb i) (.v [i]))
      (.add (semilinearFinSum 3 fun i ↦ .scale (c i) (hc i) (.base (.u [i])))
        (.add (.scale d hd (.v []))
          (semilinearFinSum N fun l ↦ .scale (f l) (hf l) (.base (boxRootPower l.val))))))

/-- Evaluate the encoded wave source directly as the specified sums of weak or
classical jets. -/
theorem eval_boxWavePolynomial {N : ℕ}
    (a : Fin 3 → Fin 3 → Coordinates → ℝ)
    (b c : Fin 3 → Coordinates → ℝ) (d : Coordinates → ℝ)
    (f : Fin N → Coordinates → ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hc : ∀ i, ContDiff ℝ ∞ (c i)) (hd : ContDiff ℝ ∞ d)
    (hf : ∀ l, ContDiff ℝ ∞ (f l)) (x : Coordinates) :
    (boxWavePolynomial (Ω := Ω) a b c d f ha hb hc hd hf).eval U V x =
      (∑ i, ∑ j, a i j x * U [i, j] x) +
        ((∑ i, b i x * V [i] x) +
          ((∑ i, c i x * U [i] x) + (d x * V [] x + ∑ l, f l x * U [] x ^ l.val))) := by
  have hadd (p q : BoxSemilinearPolynomial Ω) :
      (BoxSemilinearPolynomial.add p q).eval U V x = p.eval U V x + q.eval U V x := rfl
  have hscale (a : Coordinates → ℝ) (ha : ContDiff ℝ ∞ a) (p : BoxSemilinearPolynomial Ω) :
      (BoxSemilinearPolynomial.scale a ha p).eval U V x = a x * p.eval U V x := rfl
  have hu (w : List (Fin 3)) :
      (BoxSpatialPolynomial.u (Ω := Ω) w).eval U x = U w x := rfl
  have hv (w : List (Fin 3)) :
      (BoxSemilinearPolynomial.v (Ω := Ω) w).eval U V x = V w x := rfl
  simp only [boxWavePolynomial, hadd, eval_semilinearFinSum, hscale,
    BoxSemilinearPolynomial.eval_base, hu, hv, eval_boxRootPower]

/-- A continuous root of the weak variable-coefficient wave system is smooth
and satisfies the ordinary equation, with mixed partials taken by spatial
differentiation of the ordinary time partial. -/
theorem classical_wave_of_continuous_root {N : ℕ}
    (hΩ : IsOpen Ω)
    (a : Fin 3 → Fin 3 → Coordinates → ℝ)
    (b c : Fin 3 → Coordinates → ℝ) (d : Coordinates → ℝ)
    (f : Fin N → Coordinates → ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hc : ∀ i, ContDiff ℝ ∞ (c i)) (hd : ContDiff ℝ ∞ d)
    (hf : ∀ l, ContDiff ℝ ∞ (f l))
    (hUs : ∀ (i : Fin 3) s, HasWeakPartialOn Ω i.succ (U s) (U (i :: s)))
    (hVs : ∀ (i : Fin 3) s, HasWeakPartialOn Ω i.succ (V s) (V (i :: s)))
    (hTimeU : HasWeakPartialOn Ω 0 (U []) (V []))
    (hTimeV : HasWeakPartialOn Ω 0 (V []) (fun x ↦
      (∑ i, ∑ j, a i j x * U [i, j] x) +
        (∑ i, b i x * V [i] x) + (∑ i, c i x * U [i] x) +
          d x * V [] x + ∑ l, f l x * U [] x ^ l.val))
    {q : Coordinates → ℝ} (hq : ContinuousOn q Ω) (he : U [] =ᵐ[volume.restrict Ω] q) :
    ContDiffOn ℝ ∞ q Ω ∧
      ∀ x ∈ Ω, fderiv ℝ (fun y ↦ fderiv ℝ q y (Pi.single 0 1)) x (Pi.single 0 1) =
        (∑ i, ∑ j, a i j x * boxPartialWord [i.succ, j.succ] q x) +
          (∑ i, b i x * boxPartialWord [i.succ] (boxPartial 0 q) x) +
          (∑ i, c i x * boxPartialWord [i.succ] q x) +
          d x * boxPartial 0 q x + ∑ l, f l x * q x ^ l.val := by
  let p : BoxSemilinearPolynomial Ω := boxWavePolynomial a b c d f ha hb hc hd hf
  have ht : HasWeakPartialOn Ω 0 (V []) (p.eval U V) :=
    hTimeV.congr EventuallyEq.rfl (Eventually.of_forall fun x ↦ by
      rw [show p.eval U V x = _ from eval_boxWavePolynomial a b c d f ha hb hc hd hf x]
      simp only [add_assoc])
  obtain ⟨hs, hEq⟩ := p.classical_solution_of_continuous_root hΩ hUs hVs hTimeU ht hq he
  refine ⟨hs, fun x hx ↦ ?_⟩
  have hxEq := hEq [] x hx
  change fderiv ℝ (fun y ↦ fderiv ℝ q y (Pi.single 0 1)) x (Pi.single 0 1) =
    p.eval (fun s ↦ boxPartialWord (s.map Fin.succ) q)
      (fun s ↦ boxPartialWord (s.map Fin.succ) (boxPartial 0 q)) x at hxEq
  rw [hxEq, show p = boxWavePolynomial a b c d f ha hb hc hd hf from rfl,
    eval_boxWavePolynomial]
  simp only [List.map_cons, List.map_nil, boxPartialWord, add_assoc]

private theorem restrict_weakPartial {W : Set Coordinates} {i : Fin 4}
    {u v : Coordinates → ℝ} (h : HasWeakPartialOn Ω i u v) (hW : W ⊆ Ω) :
    HasWeakPartialOn W i u v :=
  ⟨h.locallyIntegrableOn.mono_set hW, h.locallyIntegrableOn_partial.mono_set hW,
    fun _ hφ hc hs ↦ h.test hφ hc (hs.trans hW)⟩

private theorem exists_box_coefficient_extension (hΩ : IsOpen Ω) {x : Coordinates}
    (hx : x ∈ Ω) :
    ∃ (W : Set Coordinates) (χ : Coordinates → ℝ),
      IsOpen W ∧ x ∈ W ∧ W ⊆ Ω ∧ EqOn χ (fun _ ↦ 1) W ∧
      ∀ {g : Coordinates → ℝ}, ContDiffOn ℝ ∞ g Ω → ContDiff ℝ ∞ (fun y ↦ χ y * g y) := by
  obtain ⟨W, hW, hxW, hWΩ, hWc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := x)) hΩ (singleton_subset_iff.mpr hx)
  obtain ⟨O, hO, hWO, hOΩ, _⟩ := exists_open_between_and_isCompact_closure hWc hΩ hWΩ
  obtain ⟨χ, hχ, _, hs, hOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ENat)) hO isClosed_closure hWO
  have hts : tsupport χ = closure O := congrArg closure hs
  have hsΩ : tsupport χ ⊆ Ω := by rw [hts]; exact hOΩ
  refine ⟨W, χ, hW, hxW (mem_singleton x), subset_closure.trans hWΩ,
    fun _ hy ↦ (hOne _).mp (subset_closure hy), ?_⟩
  intro g hg
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y ∈ Ω
  · exact hχ.contDiffAt.mul (hg.contDiffAt (hΩ.mem_nhds hy))
  · have he : (fun z ↦ χ z * g z) =ᶠ[𝓝 y] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [isClosed_tsupport χ |>.isOpen_compl.mem_nhds
        (fun hy' ↦ hy (hsΩ hy'))] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq he

/-- The variable-coefficient wave regularity and pointwise equation only require
the coefficients to be smooth on the given open domain. -/
theorem classical_wave_of_continuous_root_of_contDiffOn {N : ℕ}
    (hΩ : IsOpen Ω)
    (a : Fin 3 → Fin 3 → Coordinates → ℝ)
    (b c : Fin 3 → Coordinates → ℝ) (d : Coordinates → ℝ)
    (f : Fin N → Coordinates → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) Ω) (hb : ∀ i, ContDiffOn ℝ ∞ (b i) Ω)
    (hc : ∀ i, ContDiffOn ℝ ∞ (c i) Ω) (hd : ContDiffOn ℝ ∞ d Ω)
    (hf : ∀ l, ContDiffOn ℝ ∞ (f l) Ω)
    (hUs : ∀ (i : Fin 3) s, HasWeakPartialOn Ω i.succ (U s) (U (i :: s)))
    (hVs : ∀ (i : Fin 3) s, HasWeakPartialOn Ω i.succ (V s) (V (i :: s)))
    (hTimeU : HasWeakPartialOn Ω 0 (U []) (V []))
    (hTimeV : HasWeakPartialOn Ω 0 (V []) (fun x ↦
      (∑ i, ∑ j, a i j x * U [i, j] x) +
        (∑ i, b i x * V [i] x) + (∑ i, c i x * U [i] x) +
          d x * V [] x + ∑ l, f l x * U [] x ^ l.val))
    {q : Coordinates → ℝ} (hq : ContinuousOn q Ω) (he : U [] =ᵐ[volume.restrict Ω] q) :
    ContDiffOn ℝ ∞ q Ω ∧
      ∀ x ∈ Ω, fderiv ℝ (fun y ↦ fderiv ℝ q y (Pi.single 0 1)) x (Pi.single 0 1) =
        (∑ i, ∑ j, a i j x * boxPartialWord [i.succ, j.succ] q x) +
          (∑ i, b i x * boxPartialWord [i.succ] (boxPartial 0 q) x) +
          (∑ i, c i x * boxPartialWord [i.succ] q x) +
          d x * boxPartial 0 q x + ∑ l, f l x * q x ^ l.val := by
  suffices h : ∀ x ∈ Ω, ContDiffAt ℝ ∞ q x ∧
      fderiv ℝ (fun y ↦ fderiv ℝ q y (Pi.single 0 1)) x (Pi.single 0 1) =
        (∑ i, ∑ j, a i j x * boxPartialWord [i.succ, j.succ] q x) +
          (∑ i, b i x * boxPartialWord [i.succ] (boxPartial 0 q) x) +
          (∑ i, c i x * boxPartialWord [i.succ] q x) +
          d x * boxPartial 0 q x + ∑ l, f l x * q x ^ l.val by
    exact ⟨fun x hx ↦ (h x hx).1.contDiffWithinAt, fun x hx ↦ (h x hx).2⟩
  intro x hx
  obtain ⟨W, χ, hW, hxW, hWΩ, hOne, hExt⟩ := exists_box_coefficient_extension hΩ hx
  have hWeak (i : Fin 4) {u v : Coordinates → ℝ} (h : HasWeakPartialOn Ω i u v) :=
    restrict_weakPartial h hWΩ
  have hTimeV' : HasWeakPartialOn W 0 (V []) (fun y ↦
      (∑ i, ∑ j, (χ y * a i j y) * U [i, j] y) +
        (∑ i, (χ y * b i y) * V [i] y) + (∑ i, (χ y * c i y) * U [i] y) +
          (χ y * d y) * V [] y + ∑ l, (χ y * f l y) * U [] y ^ l.val) :=
    (hWeak 0 hTimeV).congr EventuallyEq.rfl (ae_eq_of_eqOn_box hW
      (fun y hy ↦ by simp only [hOne hy, one_mul]))
  obtain ⟨hs, hEq⟩ := classical_wave_of_continuous_root hW
    (fun i j y ↦ χ y * a i j y) (fun i y ↦ χ y * b i y) (fun i y ↦ χ y * c i y)
    (fun y ↦ χ y * d y) (fun l y ↦ χ y * f l y)
    (fun i j ↦ hExt (ha i j)) (fun i ↦ hExt (hb i)) (fun i ↦ hExt (hc i)) (hExt hd)
    (fun l ↦ hExt (hf l)) (fun i s ↦ hWeak i.succ (hUs i s))
    (fun i s ↦ hWeak i.succ (hVs i s)) (hWeak 0 hTimeU) hTimeV'
    (hq.mono hWΩ) (ae_restrict_of_ae_restrict_of_subset hWΩ he)
  exact ⟨hs.contDiffAt (hW.mem_nhds hxW), by
    simpa only [hOne hxW, one_mul] using hEq x hxW⟩

end NLW
