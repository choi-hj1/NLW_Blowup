module

public import NLW.Radial.SmallProductBilinear
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Second-order operators with coefficients of finite differentiability

Proposition 5.8, (5.43). The estimates of `NLW.Radial.JoinedHighOrderActualSmall` for the
derivatives of the small perturbation and for its commutators with `θ^l ∂_x^l Y^b` are proved again
when the coefficients satisfy only the product estimate, which is assumed (`ProductCoefficient`):
multiplication by the coefficient is bounded, and a product of a differentiated coefficient and a
differentiated field is bounded for at most `m` derivatives in total and at most `m - 1` on the
field. The seminorm of the field may be larger than the seminorm of the product, as for a unit
enlargement of the domain.
-/

public section

open Finset

namespace NLW

namespace JoinedOuterCalculus

/-- A coefficient of size `η` for which the product estimate of order `m`
holds, with the seminorm `N₂` of the field and the seminorm `N₁` of the product. -/
structure ProductCoefficient {J A : Type*} [Fintype J] [CommRing A] [Algebra ℝ A]
    (d : JoinedOuterCalculus J A) (N₁ N₂ : Seminorm ℝ A) (m : ℕ) (η : ℝ) (e : A) : Prop where
  mul_le : ∀ u, N₁ (e * u) ≤ η * N₂ u
  product : ∀ v V, (∀ k b, k + b.length < m → N₂ (d.D k (d.W b v)) ≤ V) →
    d.ProductBound N₁ m (m - 1) (η * V) e v

variable {A : Type*} [CommRing A] [Algebra ℝ A] {d : JoinedOuterCalculus (Fin 2 ⊕ Fin 3) A}
  {N₁ N₂ : Seminorm ℝ A} {F : A} {m : ℕ}

/-- A finite sum of the size of the small operator. -/
theorem smallSum_le (N : Seminorm ℝ A)
    {f₂ : Option (Option (Fin 3)) → Option (Option (Fin 3)) → A}
    {f₁ : Option (Option (Fin 3)) → A} {f₀ : A} {G : ℝ} (h₂ : ∀ k n, N (f₂ k n) ≤ G)
    (h₁ : ∀ k, N (f₁ k) ≤ G) (h₀ : N f₀ ≤ G) :
    N (∑ k, ∑ n, f₂ k n + ∑ k, f₁ k + f₀) ≤ 31 * G := by
  have hs {ι : Type} (s : Finset ι) (f : ι → A) : N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) :=
    le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) s f
  calc
    _ ≤ (∑ k, ∑ n, N (f₂ k n) + ∑ k, N (f₁ k)) + N f₀ :=
      (map_add_le_add N _ _).trans (add_le_add_left ((map_add_le_add N _ _).trans (add_le_add
        ((hs _ _).trans (sum_le_sum fun k _ => hs _ _)) (hs _ _))) _)
    _ ≤ (∑ _k : Option (Option (Fin 3)), ∑ _n : Option (Option (Fin 3)), G +
        ∑ _k : Option (Option (Fin 3)), G) + G :=
      add_le_add (add_le_add (sum_le_sum fun k _ => sum_le_sum fun n _ => h₂ k n)
        (sum_le_sum fun k _ => h₁ k)) h₀
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

variable {η : ℝ} {e₂ : Option (Option (Fin 3)) → Option (Option (Fin 3)) → A}
  {e₁ : Option (Option (Fin 3)) → A} {e₀ : A}

/-- The small operator on one field, from the bounds of its second derivatives. -/
theorem smallOperator_le_of_frames (h₂ : ∀ k n, d.ProductCoefficient N₁ N₂ m η (e₂ k n))
    (h₁ : ∀ k, d.ProductCoefficient N₁ N₂ m η (e₁ k)) (h₀ : d.ProductCoefficient N₁ N₂ m η e₀)
    (hη : 0 ≤ η) {u : A} {X : ℝ} (hu₂ : ∀ k n, N₂ (d.frame k (d.frame n u)) ≤ X)
    (hu₁ : ∀ k, N₂ (d.frame k u) ≤ X) (hu₀ : N₂ u ≤ X) :
    N₁ (d.smallOperator e₂ e₁ e₀ u) ≤ 31 * (η * X) := by
  rw [smallOperator_apply]
  exact smallSum_le N₁
    (fun k n => ((h₂ k n).mul_le _).trans (mul_le_mul_of_nonneg_left (hu₂ k n) hη))
    (fun k => ((h₁ k).mul_le _).trans (mul_le_mul_of_nonneg_left (hu₁ k) hη))
    ((h₀.mul_le _).trans (mul_le_mul_of_nonneg_left hu₀ hη))

/-- Proposition 5.8, (5.43) and (5.44): the derivatives through order `m - 1` of the small
perturbation. -/
theorem LetterRelations.smallOperator_product_le (h : d.LetterRelations) (hη : 0 ≤ η)
    (h₂ : ∀ k n, d.ProductCoefficient N₁ N₂ m η (e₂ k n))
    (h₁ : ∀ k, d.ProductCoefficient N₁ N₂ m η (e₁ k)) (h₀ : d.ProductCoefficient N₁ N₂ m η e₀)
    {i : ℕ} {b : List (Fin 2 ⊕ Fin 3)} (hi : i + b.length < m) :
    N₁ (d.D i (d.W b (d.smallOperator e₂ e₁ e₀ F))) ≤
      31 * (2 ^ m * (η * ((1 + ∑ j, |d.time j|) * d.orderNorm N₂ m F))) := by
  have hX := orderNorm_nonneg d N₂ m F
  have hT : 0 ≤ ∑ j, |d.time j| := sum_nonneg fun _ _ => abs_nonneg _
  set V := (1 + ∑ j, |d.time j|) * d.orderNorm N₂ m F with hVdef
  have hV : 0 ≤ V := by positivity
  have hXV : d.orderNorm N₂ m F ≤ V := le_mul_of_one_le_left hX (by linarith)
  have hterm {e v : A} (he : d.ProductCoefficient N₁ N₂ m η e)
      (hv : ∀ i b, i + b.length < m → N₂ (d.D i (d.W b v)) ≤ V) :
      N₁ (d.D i (d.W b (e * v))) ≤ 2 ^ m * (η * V) :=
    (((he.product v V hv).mono hi.le (by omega)).mul_le _ i b rfl).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hi.le) (by positivity))
  rw [smallOperator_apply]
  simp only [map_add, map_sum]
  exact smallSum_le N₁
    (fun k n => hterm (h₂ k n) fun i b hib => h.word_frame_frame_le (N := N₂) (F := F) k n hib)
    (fun k => hterm (h₁ k) fun i b hib =>
      (h.word_frame_le (N := N₂) (F := F) k hib.le).trans hXV)
    (hterm h₀ fun i b hib => (orderNorm_bounds (N := N₂) (F := F) hib.le).1.trans hXV)

/-- Proposition 5.8, step 3 of the proof: the commutator of the small perturbation with the
operation `θ^l ∂_x^l Y^b` before the averages. At most `m + 1` derivatives of the field occur. -/
theorem LetterRelations.smallOperator_product_comm_le (h : d.LetterRelations) {c : ℝ}
    (hη : 0 ≤ η) (hc : 0 ≤ c) (h₂ : ∀ k n, d.ProductCoefficient N₁ N₂ m η (e₂ k n))
    (h₁ : ∀ k, d.ProductCoefficient N₁ N₂ m η (e₁ k)) (h₀ : d.ProductCoefficient N₁ N₂ m η e₀)
    {l : ℕ} {b : List (Fin 2 ⊕ Fin 3)} (hl : l + b.length ≤ m)
    (hθ₁ : ∀ u, N₁ (d.θ ^ l * u) ≤ N₁ u) (hθ : d.RadialMultiplier N₂ c (d.θ ^ l)) :
    N₁ (d.θ ^ l * d.D l (d.W b (d.smallOperator e₂ e₁ e₀ F)) -
      d.smallOperator e₂ e₁ e₀ (d.θ ^ l * d.D l (d.W b F))) ≤
      smallConstant m (∑ j, |d.time j|) c * (η * d.orderNorm N₂ m F) := by
  have hX := orderNorm_nonneg d N₂ m F
  have hT : 0 ≤ ∑ j, |d.time j| := sum_nonneg fun _ _ => abs_nonneg _
  set X := d.orderNorm N₂ m F with hXdef
  set T := ∑ j, |d.time j| with hTdef
  set V := (1 + T) * X with hVdef
  have hV : 0 ≤ V := by positivity
  have hXV : X ≤ V := le_mul_of_one_le_left hX (by linarith)
  set G := η * ((2 ^ m * (1 + T) + 2 * m + 3 * c) * X) with hG
  set t := d.θ ^ l
  set u := d.D l (d.W b F)
  -- one term `e Z F` with a field `Z` of order at most two
  have hterm {e : A} (Z : A →ₗ[ℝ] A) (he : d.ProductCoefficient N₁ N₂ m η e)
      (hv : ∀ i b, i + b.length < m → N₂ (d.D i (d.W b (Z F))) ≤ V)
      (hcomm : N₂ (d.D l (d.W b (Z F)) - Z u) ≤ 2 * m * X)
      (hcut : N₂ (t * Z u - Z (t * u)) ≤ 3 * c * X) :
      N₁ (t * d.D l (d.W b (e * Z F)) - e * Z (t * u)) ≤ G := by
    have e₁ : t * d.D l (d.W b (e * Z F)) - e * Z (t * u) =
        t * (d.D l (d.W b (e * Z F)) - e * d.D l (d.W b (Z F))) +
          (e * (t * (d.D l (d.W b (Z F)) - Z u)) + e * (t * Z u - Z (t * u))) := by ring
    have b₁ : N₁ (t * (d.D l (d.W b (e * Z F)) - e * d.D l (d.W b (Z F)))) ≤ 2 ^ m * (η * V) :=
      ((hθ₁ _).trans (((he.product _ V hv).mono hl (Nat.sub_le_sub_right hl 1)).comm_le
        (by positivity) _ l b rfl)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hl) (by positivity))
    have b₂ := (he.mul_le (t * (d.D l (d.W b (Z F)) - Z u))).trans
      (mul_le_mul_of_nonneg_left ((hθ.le_one _).trans hcomm) hη)
    have b₃ := (he.mul_le (t * Z u - Z (t * u))).trans (mul_le_mul_of_nonneg_left hcut hη)
    rw [e₁]
    refine (map_add_le_add N₁ _ _).trans ((add_le_add b₁ ((map_add_le_add N₁ _ _).trans
      (add_le_add b₂ b₃))).trans (le_of_eq ?_))
    rw [hG, hVdef]
    ring
  have hu : N₂ u ≤ X := (orderNorm_bounds hl).1
  have hZu (k) : N₂ (d.frame k u) ≤ X := by
    rw [← D_frame]
    exact h.frame_word_le k hl
  have hmX : (0 : ℝ) ≤ m * X := by positivity
  have hcX : 0 ≤ c * X := by positivity
  have t₂ (k n) := hterm (d.frame k ∘ₗ d.frame n) (h₂ k n)
    (fun i b hib => h.word_frame_frame_le k n hib) (h.comm_frame_frame_le k n hl)
    (hθ.comm_le hc hu hZu k n)
  have t₁ (k) := hterm (d.frame k) (h₁ k) (fun i b hib => (h.word_frame_le k hib.le).trans hXV)
    ((h.comm_frame_le k hl).trans (by linarith)) ((hθ.comm_first_le hc hu k).trans (by linarith))
  have t₀ := hterm LinearMap.id h₀ (fun i b hib => (orderNorm_bounds hib.le).1.trans hXV)
    (by
      change N₂ (u - u) ≤ _
      rw [sub_self, map_zero]
      linarith)
    (by
      change N₂ (t * u - t * u) ≤ _
      rw [sub_self, map_zero]
      linarith)
  have hsplit : t * d.D l (d.W b (d.smallOperator e₂ e₁ e₀ F)) -
      d.smallOperator e₂ e₁ e₀ (t * u) =
      ∑ k, ∑ n, (t * d.D l (d.W b (e₂ k n * d.frame k (d.frame n F))) -
        e₂ k n * d.frame k (d.frame n (t * u))) +
      ∑ k, (t * d.D l (d.W b (e₁ k * d.frame k F)) - e₁ k * d.frame k (t * u)) +
      (t * d.D l (d.W b (e₀ * F)) - e₀ * (t * u)) := by
    rw [smallOperator_apply, smallOperator_apply]
    simp only [map_add, map_sum, mul_add, mul_sum, sum_sub_distrib]
    abel
  rw [hsplit]
  refine (smallSum_le N₁ t₂ t₁ t₀).trans (le_of_eq ?_)
  rw [hG, smallConstant]
  ring

end JoinedOuterCalculus

end NLW
