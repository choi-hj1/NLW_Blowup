module

public import NLW.Radial.BallEllipticLevel
public import NLW.Radial.BallEllipticSupport
public import NLW.Radial.JoinedHighOrderActualFinal

import all NLW.Radial.BallEllipticWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The full norm in the ball in the commuted problem

Section 5.5, (5.44), the part in the ball. The norm of the derivatives `∇^i D^n Y^b f` of the ball
component with `i + n + |b| ≤ m + 1` and `|b| ≤ m` (so pure letter derivatives `Y^b` of order `m +
1` are not included) is bounded in terms of the energies `𝓑(F_{0,b})`, `|b| ≤ m`, the source
derivatives `∇^i Y^b h`, `i + |b| < m`, and a bound, assumed as an input, for the same derivatives
of the small perturbation. This is the bound used for the number `Nball` in the order estimate.
-/

public section

open Filter Finset MeasureTheory
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Smooth" => joinedSmoothAlgebra (ℝ × Cell)

variable {J : Type} [Fintype J]

/-- The norm of all derivatives `∇^i D^n Y^b f`, `i + n + |b| ≤ m + 1`, `|b| ≤ m`, on the
hyperbolic ball of radius `R`. -/
@[expose] noncomputable def ballFullNorm (σ : Measure (ℝ × ℝ)) (w : Space → ℝ) (R : ℝ)
    (D : Derivation ℝ Ball Ball) (Y : J → Derivation ℝ Ball Ball) (m : ℕ) (f : Ball) : ℝ :=
  Real.sqrt (ballFullIntegral σ w R D Y m f).toReal

section Bounds

variable {σ : Measure (ℝ × ℝ)} {w : Space → ℝ} {R : ℝ} {D : Derivation ℝ Ball Ball}
  {Y : J → Derivation ℝ Ball Ball}

theorem ballFullNorm_nonneg (m : ℕ) (f : Ball) : 0 ≤ ballFullNorm σ w R D Y m f := Real.sqrt_nonneg _

/-- The full integral dominates each single integral of the indexed family,
`|b| ≤ m`, `i + n + |b| ≤ m + 1`. -/
theorem ballJetIntegral_le_full {m i n : ℕ} {b : List J} (hb : b.length ≤ m)
    (h : i + n + b.length ≤ m + 1) (f : Ball) :
    ballJetIntegral σ w R i (D^[n] (ballFieldWord Y b f)) ≤ ballFullIntegral σ w R D Y m f := by
  have h₁ : ballJetIntegral σ w R i (D^[n] (ballFieldWord Y b f)) ≤
      ballFamilyIntegral σ w R D (m + 1 - b.length) (ballFieldWord Y b f) :=
    (ballJetIntegral_mono (show i ≤ m + 1 - b.length - n by omega) le_rfl _).trans
      (Finset.single_le_sum (f := fun n => ballJetIntegral σ w R (m + 1 - b.length - n)
        (D^[n] (ballFieldWord Y b f))) (fun _ _ => zero_le) (Finset.mem_range.mpr (by omega)))
  have h₂ := Finset.single_le_sum (f := fun c : Fin b.length → J =>
    ballFamilyIntegral σ w R D (m + 1 - b.length) (ballFieldWord Y (List.ofFn c) f))
      (fun _ _ => zero_le) (Finset.mem_univ b.get)
  rw [List.ofFn_get] at h₂
  exact (h₁.trans h₂).trans (Finset.single_le_sum
    (f := fun k => ballWordSum Y (ballFamilyIntegral σ w R D (m + 1 - k)) k f)
    (fun _ _ => zero_le) (Finset.mem_range.mpr (by omega)))

theorem ballSourceIntegral_sub_le (hw : Measurable w) (m : ℕ) (h g : Ball) :
    ballSourceIntegral σ w R Y m (h - g) ≤
      2 * (ballSourceIntegral σ w R Y m h + ballSourceIntegral σ w R Y m g) := by
  have h₁ (j : ℕ) (u u' : Ball) : ballJetIntegral σ w R j (u - u') ≤
      2 * (ballJetIntegral σ w R j u + ballJetIntegral σ w R j u') := by
    have h₂ := ballJetIntegral_sum_smul_le (σ := σ) (R := R) hw (univ : Finset (Fin 2))
      ![(1 : ℝ), -1] ![u, u'] j
    have h₃ : ENNReal.ofReal (∑ i, ![(1 : ℝ), -1] i ^ 2) = 2 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [h₃] at h₂
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul,
      neg_smul, ← sub_eq_add_neg] at h₂
    exact h₂
  unfold ballSourceIntegral ballWordSum
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [map_sub]
  exact h₁ _ _ _

private theorem sum_sq_le_sq_sum' {ι : Type*} (s : Finset ι) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∑ i ∈ s, x i ^ 2 ≤ (∑ i ∈ s, x i) ^ 2 := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hx j) hi) (hx i)

/-- If the first-order integral of each word `b` of length at most `m` is at most
`(A B_b)²`, with `A, B_b ≥ 0`, then their sum is at most `(A ∑ B_b)²`. -/
theorem ballTangentialIntegral_le {m : ℕ} {f : Ball} {A : ℝ} (hA : 0 ≤ A) {B : List J → ℝ}
    (hB : ∀ b, 0 ≤ B b) (h : ∀ b : List J, b.length ≤ m →
      ballEnergyIntegral σ w R D (ballFieldWord Y b f) ≤ ENNReal.ofReal ((A * B b) ^ 2)) :
    ballTangentialIntegral σ w R D Y m f ≤
      ENNReal.ofReal ((A * ∑ k ∈ range (m + 1), ∑ b : Fin k → J, B (List.ofFn b)) ^ 2) := by
  have hAB (b : List J) : 0 ≤ A * B b := mul_nonneg hA (hB b)
  have h₁ : ballTangentialIntegral σ w R D Y m f ≤
      ∑ k ∈ range (m + 1), ENNReal.ofReal ((∑ b : Fin k → J, A * B (List.ofFn b)) ^ 2) := by
    refine Finset.sum_le_sum fun k hk => ?_
    refine (Finset.sum_le_sum fun b _ => h (List.ofFn b) ?_).trans ?_
    · rw [List.length_ofFn]
      exact Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    · rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
      exact ENNReal.ofReal_le_ofReal (sum_sq_le_sq_sum' _ fun b => hAB _)
  refine h₁.trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  refine ENNReal.ofReal_le_ofReal ((sum_sq_le_sq_sum' _ fun k =>
    Finset.sum_nonneg fun b _ => hAB _).trans_eq ?_)
  simp only [Finset.mul_sum]

private theorem ballFullNorm_le {m : ℕ} {f : Ball} {X : ℝ} (hX : 0 ≤ X)
    (h : ballFullIntegral σ w R D Y m f ≤ ENNReal.ofReal (X ^ 2)) : ballFullNorm σ w R D Y m f ≤ X :=
  Real.sqrt_le_iff.mpr ⟨hX, ENNReal.toReal_le_of_le_ofReal (sq_nonneg X) h⟩

end Bounds

section Problem

variable {A : Type*} [CommRing A] [Algebra ℝ A] (p : JoinedCommutedProblem J A Ball)

theorem ballWord_eq_ballFieldWord {Y : J → Derivation ℝ Ball Ball}
    (hY : ∀ j, p.Yb j = (Y j).toLinearMap) (b : List J) (f : Ball) :
    p.ballWord b f = ballFieldWord Y b f := by
  induction b with
  | nil => rfl
  | cons j b ih =>
    change p.Yb j (p.ballWord b f) = Y j (ballFieldWord Y b f)
    rw [ih, hY]
    rfl

private theorem ball_energy_le_energySum {𝓑 : Ball × A → ℝ} (h𝓑 : ∀ z, 0 ≤ 𝓑 z) (m : ℕ) (z : Ball × A) :
    ∑ k ∈ range (m + 1), ∑ b : Fin k → J, 𝓑 (p.pair z 0 (List.ofFn b)) ≤ p.energySum 𝓑 m z := by
  refine Finset.sum_le_sum fun k _ => ?_
  exact Finset.single_le_sum (f := fun y : ℕ × ℕ => joinedWordSum (fun l b => 𝓑 (p.pair z l b)) y.1 y.2)
    (fun _ _ => joinedWordSum_nonneg (fun _ _ => h𝓑 _) _ _)
    (Finset.mem_antidiagonal.mpr (zero_add k) : ((0, k) : ℕ × ℕ) ∈ _)

private theorem combine_bounds {q a₁ : ℕ} {t X H G : ℝ} (ht : 2 ≤ t) (hX : 0 ≤ X) (hH : 0 ≤ H)
    (hG : 0 ≤ G) {F T S S₁ S₂ : ℝ≥0∞} (hF : F ≤ ENNReal.ofReal (t ^ q) * (T + S))
    (hT : T ≤ ENNReal.ofReal ((t ^ a₁ * X) ^ 2)) (hS : S ≤ 2 * (S₁ + S₂))
    (hS₁ : S₁ ≤ ENNReal.ofReal (H ^ 2)) (hS₂ : S₂ ≤ ENNReal.ofReal (G ^ 2)) :
    F ≤ ENNReal.ofReal ((t ^ (q + a₁ + 1) * (X + H + G)) ^ 2) := by
  have ht₁ : 1 ≤ t := one_le_two.trans ht
  have ht₀ : 0 ≤ t := zero_le_one.trans ht₁
  have h₁ : T + S ≤ ENNReal.ofReal ((t ^ a₁ * X) ^ 2 + 2 * (H ^ 2 + G ^ 2)) := by
    rw [ENNReal.ofReal_add (sq_nonneg _) (by positivity), ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ENNReal.ofReal_ofNat]
    exact add_le_add hT (hS.trans (mul_le_mul_right (add_le_add hS₁ hS₂) _))
  refine (hF.trans (mul_le_mul_right h₁ _)).trans ?_
  rw [← ENNReal.ofReal_mul (pow_nonneg ht₀ q)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₂ : (1 : ℝ) ≤ (t ^ a₁) ^ 2 := one_le_pow₀ (one_le_pow₀ ht₁)
  have h₃ : (t ^ a₁ * X) ^ 2 + 2 * (H ^ 2 + G ^ 2) ≤ (t ^ a₁) ^ 2 * (2 * (X + H + G) ^ 2) := by
    have h₄ : X ^ 2 + 2 * (H ^ 2 + G ^ 2) ≤ 2 * (X + H + G) ^ 2 := by
      linarith only [mul_nonneg hX hH, mul_nonneg hX hG, mul_nonneg hH hG, sq_nonneg X,
        show (X + H + G) ^ 2 = X ^ 2 + H ^ 2 + G ^ 2 + 2 * (X * H) + 2 * (X * G) + 2 * (H * G) by ring]
    have h₅ : 2 * (H ^ 2 + G ^ 2) ≤ (t ^ a₁) ^ 2 * (2 * (H ^ 2 + G ^ 2)) :=
      le_mul_of_one_le_left (by positivity) h₂
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₄ (sq_nonneg (t ^ a₁)))
    rw [mul_pow, mul_add ((t ^ a₁) ^ 2)]
    exact add_le_add le_rfl h₅
  calc
    _ ≤ t ^ q * ((t ^ a₁) ^ 2 * (2 * (X + H + G) ^ 2)) :=
      mul_le_mul_of_nonneg_left h₃ (pow_nonneg ht₀ q)
    _ ≤ (t ^ q) ^ 2 * ((t ^ a₁) ^ 2 * (t ^ 2 * (X + H + G) ^ 2)) := by
      refine mul_le_mul (le_self_pow₀ (one_le_pow₀ ht₁) two_ne_zero) ?_ (by positivity) (by positivity)
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (sq_nonneg _)
      exact ht.trans (le_self_pow₀ ht₁ two_ne_zero)
    _ = _ := by ring

end Problem

/-- Section 5.5, the elliptic part of (5.44), for the indexed family of derivatives. Let `α = 2 / (p
- 1)` with `p` odd within one of the exponent parameter, `v` the actual radial slope, `w` a local
weight with an angular cutoff `ψ ≤ 1`, and `Y` a letter system for `L_b` and `D` with constant `ε ^
(-3)`. Let `f, g, h` be smooth fields with `L_b f + g = h` on a ball cylinder of radius `R₁` larger
than the radius of `{κ ≥ b₀ K}`. Assume, in weighted `L²` on `{κ ≥ b₀ K}`, that `Y^b f, ∇ Y^b f, D
Y^b f`, `|b| ≤ m`, are at most `ε ^ (-a₁) B_b`, that the derivatives `∇^i Y^b h`, `i + |b| < m`, are
at most `H` and those of `g` at most `G`. Then the derivatives `∇^i D^n Y^b f`, `i + n + |b| ≤ m +
1`, `|b| ≤ m`, on `{κ ≥ a₀ K}`, `1 / 4 ≤ b₀ < a₀`, are at most `ε ^ (-a) (∑ B_b + H + G)`. The
exponent `a` depends only on `m` and `a₁`. -/
theorem eventually_ballFullNorm_local_le (m a₁ : ℕ) :
    ∃ a : ℕ, ∀ {ℓ : ℝ}, 0 < ℓ → ∀ {a₀ b₀ : ℝ}, 1 / 4 ≤ b₀ → b₀ < a₀ → ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ pexp : ℕ, Odd pexp → |(pexp : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      let α : ℝ := 2 / ((pexp : ℝ) - 1)
      ∀ v : ℝ → ℝ, IsActualRadialSlope α v → ∀ (hprof : IsBallProfile v)
        (σ : Measure (ℝ × ℝ)) (N₀ : ℕ) {ψ : ℝ → ℝ}, IsBallAngularCutoff ψ → (∀ s, ψ s ≤ 1) →
      ∀ (i : Option UnitSphere) {J : Type} [Fintype J] (Y : J → Derivation ℝ Ball Ball)
        (c : J → ℝ) (Ω : ℝ × ℝ),
      let P := ballActualOperator hprof α ε Ω
      let D := ballTimeField ε Ω
      let w := ballLocalWeight ε N₀ ψ i
      let R := radialXi α (ε ^ 2 * ℓ) (a₀ * radialCut ε)
      let R' := radialXi α (ε ^ 2 * ℓ) (b₀ * radialCut ε)
      IsBallLetterSystem P D Y c (ε⁻¹ ^ 3) →
      ∀ {f g h : Ball} {R₁ : ℝ}, R' < R₁ →
        (∀ z ∈ ballCylinder R₁, (P f : Cell → ℝ) z + (g : Cell → ℝ) z = (h : Cell → ℝ) z) →
      ∀ {B : List J → ℝ} {H G : ℝ}, (∀ b, 0 ≤ B b) → 0 ≤ H → 0 ≤ G →
        (∀ b : List J, b.length ≤ m → ballEnergyIntegral σ w R' D (ballFieldWord Y b f) ≤
          ENNReal.ofReal ((ε⁻¹ ^ a₁ * B b) ^ 2)) →
        ballSourceIntegral σ w R' Y m h ≤ ENNReal.ofReal (H ^ 2) →
        ballSourceIntegral σ w R' Y m g ≤ ENNReal.ofReal (G ^ 2) →
        ballFullNorm σ w R D Y m f ≤
          ε⁻¹ ^ a * (∑ k ∈ range (m + 1), ∑ b : Fin k → J, B (List.ofFn b) + H + G) := by
  obtain ⟨q, hq⟩ := eventually_ball_level_estimate m
  refine ⟨q + a₁ + 1, fun {ℓ} hℓ {a₀ b₀} hb₀ hab => ?_⟩
  filter_upwards [hq hℓ hb₀ hab, eventually_joinedActual_rounding hℓ,
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually_ge_atTop 2] with ε hε hround hε₂
  intro pexp hodd hp α v hv hprof σ N₀ ψ hψ hψ₁ i J _ Y c Ω P D w R R' hs f g h R₁ hR₁ heq B H G
    hB hH hG hbase hsource hsmall
  obtain ⟨hα, hα₁, h₁, h₂⟩ := hround pexp hodd hp
  have hmain := hε α hα hα₁ h₁ h₂ v hv hprof σ N₀ hψ hψ₁ i Y c Ω hs f
  have hS := ballSourceIntegral_sub_le (σ := σ) (R := R') (Y := Y)
    (measurable_ballLocalWeight ε N₀ hψ i) m h g
  rw [← ballSourceIntegral_congr hR₁ Y m (u := P f) (u' := h - g)
    fun z hz => eq_sub_of_add_eq (heq z hz)] at hS
  have hε₀ : 0 ≤ ε⁻¹ := zero_le_two.trans hε₂
  have hT := ballTangentialIntegral_le (σ := σ) (w := w) (R := R') (D := D) (Y := Y) (m := m)
    (f := f) (pow_nonneg hε₀ a₁) hB hbase
  have hX : 0 ≤ ∑ k ∈ range (m + 1), ∑ b : Fin k → J, B (List.ofFn b) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hB _
  exact ballFullNorm_le (mul_nonneg (pow_nonneg hε₀ _) (add_nonneg (add_nonneg hX hH) hG))
    (combine_bounds hε₂ hX hH hG hmain hT hS hsource hsmall)

/-- The preceding estimate for a commuted problem whose ball letters are the `Y_j`
(a letter system, assumed) and whose ball operator is `L_b`, applied to the equation
`L_b f + E_b z = h_b`. The bounds by the energies `𝓑` of the commuted fields, the bound `H`
of the source and the bound `G` of `E_b z` are inputs. The conclusion bounds the norm of the
indexed family `∇^i D^n Y^b f`, `i + n + |b| ≤ m + 1`, `|b| ≤ m`. -/
theorem eventually_ballFullNorm_le (m a₁ : ℕ) :
    ∃ a : ℕ, ∀ {ℓ : ℝ}, 0 < ℓ → ∀ {a₀ b₀ : ℝ}, 1 / 4 ≤ b₀ → b₀ < a₀ → ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ pexp : ℕ, Odd pexp → |(pexp : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      let α : ℝ := 2 / ((pexp : ℝ) - 1)
      ∀ v : ℝ → ℝ, IsActualRadialSlope α v → ∀ (hprof : IsBallProfile v)
        (σ : Measure (ℝ × ℝ)) (N₀ : ℕ) {ψ : ℝ → ℝ}, IsBallAngularCutoff ψ → (∀ s, ψ s ≤ 1) →
      ∀ (i : Option UnitSphere) {J : Type} [Fintype J] (Y : J → Derivation ℝ Ball Ball)
        (c : J → ℝ) (Ω : ℝ × ℝ),
      let P := ballActualOperator hprof α ε Ω
      let D := ballTimeField ε Ω
      let w := ballLocalWeight ε N₀ ψ i
      let R := radialXi α (ε ^ 2 * ℓ) (a₀ * radialCut ε)
      let R' := radialXi α (ε ^ 2 * ℓ) (b₀ * radialCut ε)
      IsBallLetterSystem P D Y c (ε⁻¹ ^ 3) →
      ∀ {A : Type*} [CommRing A] [Algebra ℝ A] (p : JoinedCommutedProblem J A Ball),
        (∀ j, p.Yb j = (Y j).toLinearMap) → p.Lb = P →
      ∀ 𝓑 : Ball × A → ℝ, (∀ z, 0 ≤ 𝓑 z) → ∀ {z h : Ball × A} {H G : ℝ}, 0 ≤ H → 0 ≤ G →
        p.Lb z.1 + p.Eb z = h.1 →
        (∀ b : List J, b.length ≤ m → ballEnergyIntegral σ w R' D (p.ballPart 0 b z.1) ≤
          ENNReal.ofReal ((ε⁻¹ ^ a₁ * 𝓑 (p.pair z 0 b)) ^ 2)) →
        ballSourceIntegral σ w R' Y m h.1 ≤ ENNReal.ofReal (H ^ 2) →
        ballSourceIntegral σ w R' Y m (p.Eb z) ≤ ENNReal.ofReal (G ^ 2) →
        ballFullNorm σ w R D Y m z.1 ≤ ε⁻¹ ^ a * (p.energySum 𝓑 m z + H + G) := by
  obtain ⟨a, ha⟩ := eventually_ballFullNorm_local_le m a₁
  refine ⟨a, fun {ℓ} hℓ {a₀ b₀} hb₀ hab => ?_⟩
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  filter_upwards [ha hℓ hb₀ hab, hpos] with ε hε hε₀
  intro pexp hodd hp α v hv hprof σ N₀ ψ hψ hψ₁ i J _ Y c Ω P D w R R' hs A _ _ p hY hLb 𝓑 h𝓑
    z h H G hH hG heq hbase hsource hsmall
  rw [hLb] at heq
  have h₁ := hε pexp hodd hp v hv hprof σ N₀ hψ hψ₁ i Y c Ω hs (f := z.1) (g := p.Eb z) (h := h.1)
    (lt_add_one R') (fun y _ => congrFun (congrArg (Subtype.val : Ball → Cell → ℝ) heq) y)
    (B := fun b => 𝓑 (p.pair z 0 b)) (fun _ => h𝓑 _) hH hG (fun b hb => by
      have h₃ := hbase b hb
      rwa [show p.ballPart 0 b z.1 = ballFieldWord Y b z.1 from ballWord_eq_ballFieldWord p hY b z.1]
        at h₃) hsource hsmall
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_pos.mpr hε₀).le a))
  linarith only [ball_energy_le_energySum p h𝓑 m z]

/-- The bound for the ball part required in the order estimate of the joined problem
with the letters `∂_Θ` and the scaled rotations and the actual operator `L_b`, for
`|Ω₁| + |Ω₂| ≤ Ω₀`. The number `Nball` is the norm on `{κ ≥ a₀ K}` of the derivatives
`∇^i D^n Y^b` of the ball component with `i + n + |b| ≤ m + 1`, `|b| ≤ m`. The equation, the
energy bounds, the source bound `H` and the bound of the derivatives `∇^i Y^b (E_b z)`,
`i + |b| < m`, by `e` times the sum of the order norm and `Nball` are inputs; the last is the
control of the small perturbation and is not proved here. The term with `e` on the right is
not absorbed. -/
theorem eventually_joinedActual_ball_bound (m a₁ : ℕ) :
    ∃ a : ℕ, ∀ {ℓ : ℝ}, 0 < ℓ → ∀ Ω₀ : ℝ, ∀ {a₀ b₀ : ℝ}, 1 / 4 ≤ b₀ → b₀ < a₀ →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ pexp : ℕ, Odd pexp → |(pexp : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      let α : ℝ := 2 / ((pexp : ℝ) - 1)
      ∀ v : ℝ → ℝ, IsActualRadialSlope α v → ∀ (hprof : IsBallProfile v)
        (hP : ContDiff ℝ ∞ (joinedOuterP ε ℓ α v)) (hb : ContDiff ℝ ∞ (joinedOuterB ε ℓ α))
        (hq : ContDiff ℝ ∞ (joinedOuterQ ε ℓ α v)) (S : ℝ) (Ω : ℝ × ℝ), |Ω.1| + |Ω.2| ≤ Ω₀ →
      ∀ (σ : Measure (ℝ × ℝ)) (N₀ : ℕ) {ψ : ℝ → ℝ}, IsBallAngularCutoff ψ → (∀ s, ψ s ≤ 1) →
      ∀ (i : Option UnitSphere) (P₁ : Smooth) (τ : ℝ) (Ex : Ball × Smooth →ₗ[ℝ] Smooth)
        (Eb : Ball × Smooth →ₗ[ℝ] Ball) (N : Seminorm ℝ Smooth),
      let p := joinedActualProblem ε ℓ α v hP hb hq S Ω P₁ τ (ballActualOperator hprof α ε Ω)
        (joinedBallLetter_actualOperator hprof α ε Ω S) Ex Eb
      let w := ballLocalWeight ε N₀ ψ i
      let R := radialXi α (ε ^ 2 * ℓ) (a₀ * radialCut ε)
      let R' := radialXi α (ε ^ 2 * ℓ) (b₀ * radialCut ε)
      ∀ 𝓑 : Ball × Smooth → ℝ, (∀ z, 0 ≤ 𝓑 z) → ∀ {z h : Ball × Smooth} {H e : ℝ}, 0 ≤ H → 0 ≤ e →
      let Nball := ballFullNorm σ w R (ballTimeField ε Ω) (joinedBallLetter S) m z.1;
        p.Lb z.1 + p.Eb z = h.1 →
        (∀ b : List (Fin 2 ⊕ Fin 3), b.length ≤ m →
          ballEnergyIntegral σ w R' (ballTimeField ε Ω) (p.ballPart 0 b z.1) ≤
            ENNReal.ofReal ((ε⁻¹ ^ a₁ * 𝓑 (p.pair z 0 b)) ^ 2)) →
        ballSourceIntegral σ w R' (joinedBallLetter S) m h.1 ≤ ENNReal.ofReal (H ^ 2) →
        ballSourceIntegral σ w R' (joinedBallLetter S) m (p.Eb z) ≤
          ENNReal.ofReal ((e * (p.orderNorm N m z.2 + Nball)) ^ 2) →
        Nball ≤ ε⁻¹ ^ a * (p.energySum 𝓑 m z + p.orderNorm N m z.2 + H) +
          ε⁻¹ ^ a * e * (p.orderNorm N m z.2 + Nball) := by
  obtain ⟨a, ha⟩ := eventually_ballFullNorm_le m a₁
  refine ⟨a, fun {ℓ} hℓ Ω₀ {a₀ b₀} hb₀ hab => ?_⟩
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  filter_upwards [ha hℓ hb₀ hab, hpos,
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually_ge_atTop (Ω₀ ^ 2)] with ε hε hε₀ hεΩ
  intro pexp hodd hp α v hv hprof hP hb hq S Ω hΩ σ N₀ ψ hψ hψ₁ i P₁ τ Ex Eb N p w R R' 𝓑 h𝓑
    z h H e hH he Nball heq hbase hsource hsmall
  have hi : 0 < ε⁻¹ := inv_pos.mpr hε₀
  have hs₀ := isBallLetterSystem_torus hprof α ε S hΩ
  have hs : IsBallLetterSystem (ballActualOperator hprof α ε Ω) (ballTimeField ε Ω)
      (joinedBallLetter S) (ballTorusCoefficient ε Ω) (ε⁻¹ ^ 3) :=
    ⟨hs₀.comm, hs₀.time, hs₀.coeff.trans ((mul_le_mul_of_nonneg_left hεΩ (sq_nonneg _)).trans_eq
      (pow_succ _ _).symm)⟩
  have hN : 0 ≤ p.orderNorm N m z.2 := JoinedOuterCalculus.orderNorm_nonneg _ _ _ _
  have hNb : 0 ≤ Nball := ballFullNorm_nonneg _ _
  have h₁ := hε pexp hodd hp v hv hprof σ N₀ hψ hψ₁ i (joinedBallLetter S)
    (ballTorusCoefficient ε Ω) Ω hs p (fun _ => rfl) rfl 𝓑 h𝓑 hH
    (mul_nonneg he (add_nonneg hN hNb)) heq hbase hsource hsmall
  refine h₁.trans ?_
  rw [mul_add _ (p.energySum 𝓑 m z + H), mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hi.le a)) le_rfl
  linarith only [hN]

end NLW
