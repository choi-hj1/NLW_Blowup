module

public import NLW.Acoustic.VanishCloseLowCopyMass
public import NLW.Scalar.LowCurrent

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.TietzeExtension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The transport law of each low copy

(8.17) and step 3 of the proof of Lemma 8.11. In the frame of the Bloch columns the two low fields
solve a system whose lower matrix is the drift matrix `C'` of the inverse frame. The frame is
regular on a neighbourhood of `0 ≤ k ≤ k_-`, so `C'` is continuous there, also at `k = 0`.
Differentiation of the squares `|Y_±|²` gives a diagonal rate `2 Re C'_{ss}` and a cross pairing.
The current normalization of the frame gives `2 Re C'_{ss} = -e - 2c`, and the harmonics exclude the
cross pairing.

* `vanishCloseLowDrift`: the matrix `C'` with `r₁ = -e`.
* `exists_vanishCloseLowDrift_circle`: its entries are continuous on slow states times the circle.
* `exists_vanishCloseLowCopies_law`: the transport law of one copy, from the evolution of `|Y_s|²`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ContDiff Matrix Matrix.Norms.Operator Topology

namespace NLW

local notation "𝕋" => AddCircle (2 * Real.pi)
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ

/-- The lower matrix `C'` of the low system in the frame `R₀(θ, k)`, with drift rate `r₁ = -e`. -/
@[expose] def vanishCloseLowDrift (p : ℕ) {P g : ℝ → ℝ} (hP : Continuous P) (hg : Continuous g)
    (c δ e : ℝ) (x : ℝ × ℝ) : Mat₂ :=
  lowFrameDriftMatrix (-e) c δ x.2 (oscillatorRegularHillFrame p hP hg x)⁻¹
    (oscillatorRegularHillFrame p hP hg x)
    (Matrix.of fun i j ↦ deriv (fun k ↦ (oscillatorRegularHillFrame p hP hg (x.1, k))⁻¹ i j) x.2)

/-- The coefficient of `Y₊ conj Y₋` in the evolution of `|Y_s|²`. -/
@[expose] def vanishCloseLowCrossRate (C : Mat₂) (s : Bool) : ℂ :=
  if s then conj (C 0 1) else C 1 0

private theorem lowCopy_inv_apply (A : Mat₂) (i j : Fin 2) :
    A⁻¹ i j = (A 0 0 * A 1 1 - A 0 1 * A 1 0)⁻¹ *
      (!![A 1 1, -A 0 1; -A 1 0, A 0 0] : Mat₂) i j := by
  rw [Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two, Ring.inverse_eq_inv']
  rfl

private theorem continuousAt_lowCopy_deriv {G : ℝ × ℝ → ℂ} {x : ℝ × ℝ} (hG : ContDiffAt ℝ ∞ G x) :
    ContinuousAt (fun y : ℝ × ℝ ↦ deriv (fun k ↦ G (y.1, k)) y.2) x := by
  have h₂ : ContDiffAt ℝ 2 G x := hG.of_le (by simp)
  have hf : ContinuousAt (fun y ↦ fderiv ℝ G y (0, 1)) x :=
    (h₂.fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply continuousAt_const
  refine hf.congr ?_
  filter_upwards [h₂.eventually (by simp)] with y hy
  have hd : HasDerivAt (fun k : ℝ ↦ (y.1, k)) ((0 : ℝ), (1 : ℝ)) y.2 :=
    (hasDerivAt_const y.2 y.1).prodMk (hasDerivAt_id y.2)
  exact ((hy.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt y.2 hd).deriv.symm

private def lowCopyEntry (i j : Fin 2) : Mat₂ →L[ℝ] ℂ :=
  ({ toFun := fun m : Mat₂ ↦ m i j
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } : Mat₂ →ₗ[ℝ] ℂ).toContinuousLinearMap

private theorem contDiffAt_lowCopy_inv {R : ℝ × ℝ → Mat₂} {x : ℝ × ℝ}
    (hR : ∀ i j, ContDiffAt ℝ ∞ (fun x ↦ R x i j) x) (hdet : (R x).det ≠ 0) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun x ↦ (R x)⁻¹ i j) x := by
  simp only [lowCopy_inv_apply]
  have hd := ((hR 0 0).mul (hR 1 1)).sub ((hR 0 1).mul (hR 1 0))
  refine (hd.inv ?_).mul ?_
  · rwa [Matrix.det_fin_two] at hdet
  · fin_cases i <;> fin_cases j
    · exact hR 1 1
    · exact (hR 0 1).neg
    · exact (hR 1 0).neg
    · exact hR 0 0

private theorem lowCopy_drift_apply (r c δ q : ℝ) (T R D : Mat₂) (i j : Fin 2) :
    lowFrameDriftMatrix r c δ q T R D i j =
      T i 0 * ((r - c - δ / 2 : ℝ) : ℂ) * R 0 j + T i 1 * ((-c + δ / 2 : ℝ) : ℂ) * R 1 j +
        (((r - δ) * q : ℝ) : ℂ) * (D i 0 * R 0 j + D i 1 * R 1 j) := by
  rw [lowFrameDriftMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply,
    lowDriftMatrix, Fin.sum_univ_two, Fin.sum_univ_two, Matrix.mul_diagonal, Matrix.mul_diagonal]
  rfl

private theorem continuous_lowCopy_drift {X : Type*} [TopologicalSpace X] {r q : X → ℝ}
    {T R D : X → Mat₂} (c δ : ℝ) (hr : Continuous r) (hq : Continuous q)
    (hT : ∀ a b, Continuous fun y ↦ T y a b) (hR : ∀ a b, Continuous fun y ↦ R y a b)
    (hD : ∀ a b, Continuous fun y ↦ D y a b) (i j : Fin 2) :
    Continuous fun y ↦ lowFrameDriftMatrix (r y) c δ (q y) (T y) (R y) (D y) i j := by
  simp only [lowCopy_drift_apply]
  have h₁ : Continuous fun y ↦ ((r y - c - δ / 2 : ℝ) : ℂ) := by fun_prop
  have h₂ : Continuous fun y ↦ (((r y - δ) * q y : ℝ) : ℂ) := by fun_prop
  exact ((((hT i 0).mul h₁).mul (hR 0 j)).add (((hT i 1).mul continuous_const).mul (hR 1 j))).add
    (h₂.mul (((hD i 0).mul (hR 0 j)).add ((hD i 1).mul (hR 1 j))))

/-- Three periodic matrix functions, continuous on the closed low band, give a drift matrix with
continuous entries on slow states times the circle. -/
private theorem exists_lowCopy_circle_lift {T R D : ℝ × ℝ → Mat₂}
    (hT : ∀ (i j : Fin 2) (θ q : ℝ), q ∈ Icc (0 : ℝ) (1 / 8) →
      ContinuousAt (fun x ↦ T x i j) (θ, q))
    (hR : ∀ (i j : Fin 2) (θ q : ℝ), q ∈ Icc (0 : ℝ) (1 / 8) →
      ContinuousAt (fun x ↦ R x i j) (θ, q))
    (hD : ∀ (i j : Fin 2) (θ q : ℝ), q ∈ Icc (0 : ℝ) (1 / 8) →
      ContinuousAt (fun x ↦ D x i j) (θ, q))
    (hTp : ∀ {q : ℝ}, q ∈ Icc (0 : ℝ) (1 / 8) → ∀ θ, T (θ + 2 * Real.pi, q) = T (θ, q))
    (hRp : ∀ {q : ℝ}, q ∈ Icc (0 : ℝ) (1 / 8) → ∀ θ, R (θ + 2 * Real.pi, q) = R (θ, q))
    (hDp : ∀ {q : ℝ}, q ∈ Icc (0 : ℝ) (1 / 8) → ∀ θ, D (θ + 2 * Real.pi, q) = D (θ, q))
    (c δ : ℝ) {X : Type} [TopologicalSpace X] (k : C(X, Icc (0 : ℝ) (1 / 8))) (e : C(X, ℝ)) :
    ∃ G : Fin 2 → Fin 2 → C(X × 𝕋, ℂ), ∀ i j x (s : ℝ), G i j (x, (s : 𝕋)) =
      lowFrameDriftMatrix (-e x) c δ (k x) (T (s, k x)) (R (s, k x)) (D (s, k x)) i j := by
  let F (i j : Fin 2) (y : X × ℝ) : ℂ :=
    lowFrameDriftMatrix (-e y.1) c δ (k y.1) (T (y.2, k y.1)) (R (y.2, k y.1)) (D (y.2, k y.1)) i j
  have hpt : Continuous fun z : X × ℝ ↦ (z.2, (k z.1 : ℝ)) := by fun_prop
  have hc {M : ℝ × ℝ → Mat₂} (hM : ∀ (i j : Fin 2) (θ q : ℝ), q ∈ Icc (0 : ℝ) (1 / 8) →
      ContinuousAt (fun x ↦ M x i j) (θ, q)) (a b : Fin 2) :
      Continuous fun y : X × ℝ ↦ M (y.2, k y.1) a b :=
    continuous_iff_continuousAt.mpr fun y ↦
      ContinuousAt.comp (f := fun z : X × ℝ ↦ (z.2, (k z.1 : ℝ))) (g := fun x ↦ M x a b)
        (hM a b y.2 (k y.1) (k y.1).2) hpt.continuousAt
  have hr : Continuous fun y : X × ℝ ↦ -e y.1 := by fun_prop
  have hq : Continuous fun y : X × ℝ ↦ (k y.1 : ℝ) := by fun_prop
  have hFc (i j : Fin 2) : Continuous (F i j) :=
    continuous_lowCopy_drift c δ hr hq (hc hT) (hc hR) (hc hD) i j
  have hFp (i j : Fin 2) (x : X) : Function.Periodic (fun s ↦ F i j (x, s)) (2 * Real.pi) := by
    intro s
    simp only [F, hTp (k x).2 s, hRp (k x).2 s, hDp (k x).2 s]
  have hπ : IsOpenQuotientMap (Prod.map id ((↑) : ℝ → 𝕋) : X × ℝ → X × 𝕋) :=
    IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
  exact ⟨fun i j ↦ ⟨fun x ↦ (hFp i j x.1).lift x.2, hπ.continuous_comp_iff.mp (hFc i j)⟩,
    fun _ _ _ _ ↦ rfl⟩

/-- The drift matrix of a frame which is regular, invertible and periodic on the closed low band. -/
private theorem exists_lowCopy_drift_circle {R : ℝ × ℝ → Mat₂} {E₀ : ℝ}
    (hRs : ∀ (i j : Fin 2) {θ q : ℝ}, q ∈ Icc (0 : ℝ) (1 / 8) →
      ContDiffAt ℝ ∞ (fun x : ℝ × ℝ ↦ R x i j) (θ, q))
    (hdet : ∀ {θ q : ℝ}, q ∈ Icc (0 : ℝ) (1 / 8) → (R (θ, q)).det ≠ 0)
    (hper : ∀ {q : ℝ}, q ∈ Icc (0 : ℝ) (1 / 8) → ∀ θ, R (θ + 2 * Real.pi, q) = R (θ, q))
    (hcur : ∀ {θ q : ℝ}, q ∈ Icc (0 : ℝ) (1 / 8) →
      (R (θ, q))ᴴ * ((E₀ : ℂ) • hillCurrentMatrix) * R (θ, q) = lowSignedCurrent)
    (c δ : ℝ) {X : Type} [TopologicalSpace X] (k : C(X, Icc (0 : ℝ) (1 / 8))) (e : C(X, ℝ)) :
    let F (i j : Fin 2) (y : X × ℝ) : ℂ :=
      lowFrameDriftMatrix (-e y.1) c δ (k y.1) (R (y.2, k y.1))⁻¹ (R (y.2, k y.1))
        (Matrix.of fun i j ↦ deriv (fun k ↦ (R (y.2, k))⁻¹ i j) (k y.1)) i j
    ∃ G : Fin 2 → Fin 2 → C(X × 𝕋, ℂ),
      (∀ i j x (s : ℝ), G i j (x, (s : 𝕋)) = F i j (x, s)) ∧
      ∀ i x (s : ℝ), 2 * (F i i (x, s)).re = -e x - 2 * c := by
  intro F
  let D (x : ℝ × ℝ) (i j : Fin 2) : ℂ := deriv (fun k ↦ (R (x.1, k))⁻¹ i j) x.2
  let J := Icc (0 : ℝ) (1 / 8)
  have hTs (i j : Fin 2) {θ q : ℝ} (hq : q ∈ J) :
      ContDiffAt ℝ ∞ (fun x : ℝ × ℝ ↦ (R x)⁻¹ i j) (θ, q) :=
    contDiffAt_lowCopy_inv (fun a b ↦ hRs a b hq) (hdet hq) i j
  have hTd (i j : Fin 2) (θ : ℝ) {q : ℝ} (hq : q ∈ J) :
      HasDerivAt (fun k ↦ (R (θ, k))⁻¹ i j) (D (θ, q) i j) q :=
    (((hTs i j hq).comp q (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by simp)).hasDerivAt
  have hJu : UniqueDiffOn ℝ J := uniqueDiffOn_Icc (by norm_num)
  have hDper (i j : Fin 2) (θ : ℝ) {q : ℝ} (hq : q ∈ J) :
      D (θ + 2 * Real.pi, q) i j = D (θ, q) i j := by
    refine (hJu q hq).eq_deriv _ (hTd i j _ hq).hasDerivWithinAt ?_
    exact (hTd i j θ hq).hasDerivWithinAt.congr (fun r hr ↦ by rw [hper hr]) (by rw [hper hq])
  obtain ⟨G, hG⟩ := exists_lowCopy_circle_lift (T := fun x ↦ (R x)⁻¹) (R := R)
    (D := fun x ↦ Matrix.of (D x)) (fun i j _ _ hq ↦ (hTs i j hq).continuousAt)
    (fun i j _ _ hq ↦ (hRs i j hq).continuousAt)
    (fun i j _ _ hq ↦ continuousAt_lowCopy_deriv (hTs i j hq))
    (fun hq θ ↦ congrArg (·⁻¹) (hper hq θ)) (fun hq θ ↦ hper hq θ)
    (fun hq θ ↦ Matrix.ext fun i j ↦ hDper i j θ hq) c δ k e
  refine ⟨G, hG, fun i x s ↦ ?_⟩
  have hq := (k x).2
  have hinv {q : ℝ} (hq : q ∈ J) : R (s, q) * (R (s, q))⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet hq))
  exact two_mul_re_lowFrameDriftMatrix_diag (T := fun q ↦ (R (s, q))⁻¹) (R := fun q ↦ R (s, q))
    (E := E₀) (-e x) c δ hq (hJu _ hq)
    (hasDerivWithinAt_pi.mpr fun a ↦ hasDerivWithinAt_pi.mpr fun b ↦
      (hTd a b s hq).hasDerivWithinAt)
    (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdet hq)))
    (eventually_nhdsWithin_of_forall fun q hq ↦ hinv hq)
    (eventually_nhdsWithin_of_forall fun q hq ↦ hcur hq) i

/-- The entries of `C'` descend to continuous functions of the slow state and the fast circle. Twice
the real part of a diagonal entry is the rate `-e - 2c` of the current, also on the slice `k = 0`. -/
theorem exists_vanishCloseLowDrift_circle :
    ∃ p₀ : ℕ, ∀ {p : ℕ} {P g : ℝ → ℝ}, p₀ ≤ p → Odd p →
      (hP : ∀ θ, HasDerivAt P (g θ) θ) → (hg : ∀ θ, HasDerivAt g (-(P θ ^ p)) θ) →
      0 < P 0 → Function.Even P → Function.Antiperiodic P Real.pi →
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun θ ↦ (hP θ).continuousAt
      let hgc : Continuous g := continuous_iff_continuousAt.mpr fun θ ↦ (hg θ).continuousAt
      ∀ (c δ : ℝ) {X : Type} [TopologicalSpace X] (k : C(X, Icc (0 : ℝ) (1 / 8))) (e : C(X, ℝ)),
        ∃ G : Fin 2 → Fin 2 → C(X × 𝕋, ℂ),
          (∀ i j x (s : ℝ), G i j (x, (s : 𝕋)) =
            vanishCloseLowDrift p hPc hgc c δ (e x) (s, k x) i j) ∧
          ∀ i x (s : ℝ),
            2 * (vanishCloseLowDrift p hPc hgc c δ (e x) (s, k x) i i).re = -e x - 2 * c := by
  obtain ⟨n, _, _, hframe⟩ := exists_oscillator_regular_hill_frame_band
  refine ⟨n, ?_⟩
  intro p P g hp ho hP hg h₀ heven hanti hPc hgc c δ X _ k e
  obtain ⟨_, _, _, _, _, _, ⟨U, hU, hsub, _, _, hR, _⟩, hband⟩ := hframe hp ho hP hg h₀ heven hanti
  refine exists_lowCopy_drift_circle (R := oscillatorRegularHillFrame p hPc hgc)
    (E₀ := smallHillEnergy p P g) (fun i j {θ q} hq ↦ ?_)
    (fun {θ q} hq ↦ ((hband q hq).2.2.2 θ).2.2) (fun {q} hq θ ↦ ?_)
    (fun {θ q} hq ↦ ((hband q hq).2.2.2 θ).2.1) c δ k e
  · have h := hR.contDiffAt ((isOpen_univ.prod hU).mem_nhds
      (show (θ, q) ∈ (univ : Set ℝ) ×ˢ U from ⟨mem_univ θ, hsub hq⟩))
    exact (lowCopyEntry i j).contDiff.contDiffAt.comp (θ, q) h
  · have h := ((hband q hq).2.2.1.nsmul 2) θ
    simpa only [two_nsmul, two_mul] using h

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E]

/-- Step 3 of the proof of Lemma 8.11 for one copy: the evolution of `|Y_s|²` contains the slow
symbol `S`, the diagonal rate `2 Re C'_{ss}` and the cross pairing with `C'_{s,-s}`. In the limit
the squared measure of the copy satisfies the law with the symbol `S + (-e - 2c) f`. The rate `e` is
continuous on a closed set which carries the measures; no continuity outside this set is used. -/
theorem exists_vanishCloseLowCopies_law :
    ∃ p₀ : ℕ, ∀ {p : ℕ} {P g : ℝ → ℝ}, p₀ ≤ p → Odd p →
      (hP : ∀ θ, HasDerivAt P (g θ) θ) → (hg : ∀ θ, HasDerivAt g (-(P θ ^ p)) θ) →
      0 < P 0 → Function.Even P → Function.Antiperiodic P Real.pi →
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun θ ↦ (hP θ).continuousAt
      let hgc : Continuous g := continuous_iff_continuousAt.mpr fun θ ↦ (hg θ).continuousAt
      ∀ (c δ : ℝ) {κ e : E → ℝ} {K : Set E}, Continuous κ → IsClosed K → ContinuousOn e K →
        ∀ {η : Fin 4 → Measure (E × 𝕋)}, (∀ j, IsFiniteMeasure (η j)) →
        (∀ j, ∀ᵐ x ∂η j, x.1 ∈ K) → (∀ x ∈ K, 0 ≤ κ x) → VanishCloseLowOrthogonal κ η →
        ∀ (s : Bool) {f S : E → ℝ}, ContDiff ℝ ∞ f → HasCompactSupport f →
          tsupport f ⊆ {x | κ x < classTwoThreshold} → ContinuousOn S K →
          (∀ x ∉ tsupport f, S x = 0) →
          (∫ x, (S x.1 + f x.1 * (2 * (vanishCloseLowDrift p hPc hgc c δ (e x.1)
              (vanishCloseLowAngle x.2, κ x.1) (vanishCloseLowSlot s) (vanishCloseLowSlot s)).re))
                ∂vanishCloseLowSquare η s) +
            2 * (∑ j, vanishCloseLowCross j * ∫ x, (f x.1 : ℂ) *
              vanishCloseLowCrossRate (vanishCloseLowDrift p hPc hgc c δ (e x.1)
                (vanishCloseLowAngle x.2, κ x.1)) s ∂η j).re = 0 →
          ∫ x, (S x + (-e x - 2 * c) * f x)
            ∂lowSheetDiagonal κ (vanishCloseLowCopies η) s = 0 := by
  obtain ⟨n, hdrift⟩ := exists_vanishCloseLowDrift_circle
  refine ⟨n, ?_⟩
  intro p P g hp ho hP hg h₀ heven hanti hPc hgc c δ κ e K hκ hK he η hη hηK hκ₀ horth s f S
    hf hfc hfs hS hS₀ hraw
  have h8 : classTwoThreshold = 1 / 8 := rfl
  have h01 : (0 : ℝ) ≤ 1 / 8 := by norm_num
  let V : Set E := {x | κ x < classTwoThreshold}
  let k : C(E, Icc (0 : ℝ) (1 / 8)) :=
    ⟨fun x ↦ projIcc 0 (1 / 8) h01 (κ x), continuous_projIcc.comp hκ⟩
  have hk {x : E} (hx₀ : 0 ≤ κ x) (hx : κ x < classTwoThreshold) : ((k x : ℝ)) = κ x := by
    change ((projIcc 0 (1 / 8) h01 (κ x) : Icc (0 : ℝ) (1 / 8)) : ℝ) = κ x
    rw [projIcc_of_mem h01 ⟨hx₀, (h8 ▸ hx).le⟩]
  obtain ⟨e', he'⟩ := ContinuousMap.exists_restrict_eq hK
    (⟨K.domRestrict e, he.domRestrict⟩ : C(K, ℝ))
  have hee {x : E} (hx : x ∈ K) : e' x = e x := DFunLike.congr_fun he' ⟨x, hx⟩
  obtain ⟨G, hG, hdiag⟩ := hdrift hp ho hP hg h₀ heven hanti c δ k e'
  have hGe {x : E × 𝕋} (hxK : x.1 ∈ K) (hx : κ x.1 < classTwoThreshold) (i j : Fin 2) :
      G i j x = vanishCloseLowDrift p hPc hgc c δ (e x.1)
        (vanishCloseLowAngle x.2, κ x.1) i j := by
    have h := hG i j x.1 (vanishCloseLowAngle x.2)
    rw [coe_vanishCloseLowAngle, hk (hκ₀ _ hxK) hx, hee hxK] at h
    exact h
  have hoff {x : E} (hx : x ∉ V) : f x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hfs h)
  -- the cross pairing vanishes
  let H : C(E × 𝕋, ℂ) := if s then ⟨fun x ↦ conj (G 0 1 x), by fun_prop⟩ else G 1 0
  have hcross : ∑ j, vanishCloseLowCross j * ∫ x, (f x.1 : ℂ) *
      vanishCloseLowCrossRate (vanishCloseLowDrift p hPc hgc c δ (e x.1)
        (vanishCloseLowAngle x.2, κ x.1)) s ∂η j = 0 := by
    rw [← sum_integral_mul_eq_zero_of_modes vanishCloseLowCross η (U := V)
      (fun n f hf hfc hfU ↦ horth.cross n f hf hfc hfU) hf hfc hfs H]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (vanishCloseLowCross j * ·)
      (integral_congr_ae ((hηK j).mono fun x hxK ↦ ?_))
    by_cases hx : x.1 ∈ V
    · refine congrArg ((f x.1 : ℂ) * ·) ?_
      cases s
      · exact (hGe hxK hx 1 0).symm
      · exact congrArg conj (hGe hxK hx 0 1).symm
    · simp only [hoff hx, Complex.ofReal_zero, zero_mul]
  rw [hcross, Complex.zero_re, mul_zero, add_zero] at hraw
  -- the diagonal rate is the rate of the current
  have hsqK : ∀ᵐ x ∂vanishCloseLowSquare η s, x.1 ∈ K := by
    cases s
    · exact hηK 1
    · exact hηK 0
  have hcopK : ∀ᵐ x ∂vanishCloseLowCopies η s, x ∈ K :=
    (ae_map_iff measurable_fst.aemeasurable hK.measurableSet).mpr hsqK
  have hmeas : AEStronglyMeasurable (fun x ↦ S x + (-e x - 2 * c) * f x)
      (vanishCloseLowCopies η s) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hcopK]
    exact (hS.add ((he.neg.sub continuousOn_const).mul hf.continuous.continuousOn)).aestronglyMeasurable
      hK.measurableSet
  have hall : ∫ x, (S x + (-e x - 2 * c) * f x) ∂vanishCloseLowCopies η s = 0 := by
    rw [← hraw, vanishCloseLowCopies, integral_map measurable_fst.aemeasurable hmeas]
    refine integral_congr_ae (hsqK.mono fun x hxK ↦ ?_)
    by_cases hx : x.1 ∈ V
    · have h := hdiag (vanishCloseLowSlot s) x.1 (vanishCloseLowAngle x.2)
      rw [hk (hκ₀ _ hxK) hx, hee hxK] at h
      beta_reduce
      rw [h, mul_comm (f x.1)]
    · simp only [hoff hx, zero_mul, mul_zero]
  rw [← hall]
  change ∫ x in V, _ ∂vanishCloseLowCopies η s = _
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  rw [hoff hx, hS₀ x fun h ↦ hx (hfs h), mul_zero, add_zero]

end NLW
