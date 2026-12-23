module

public import NLW.Radial.JoinedHighOrderCloseRadial

/-! # The calculus of the commuted equations on a stable subalgebra

Section 5.5 and the averages in Section 5.4. The bounds of the averages in the torus and on the
sphere in the weighted norms are proved for functions of period one in both torus variables. The
estimate of order `m` quantifies over a whole algebra, so it is applied to the algebra of periodic
functions. This module restricts a calculus to a subalgebra which contains the coefficients and is
preserved by the derivations and the average. All operators and the norm of order `m` are those of
the given calculus.
-/

public section

open Finset

namespace NLW

variable {J A : Type*} [Fintype J] [CommRing A] [Algebra ℝ A]

/-- A linear map which preserves a subalgebra, on the subalgebra. -/
@[expose] def subalgebraRestrict {B : Subalgebra ℝ A} (T : A →ₗ[ℝ] A) (h : ∀ a ∈ B, T a ∈ B) :
    B →ₗ[ℝ] B where
  toFun a := ⟨T a, h a a.2⟩
  map_add' a b := Subtype.ext (map_add T (a : A) b)
  map_smul' c a := Subtype.ext (map_smul T c (a : A))

/-- A derivation which preserves a subalgebra, on the subalgebra. -/
@[expose] def subalgebraDerivation {B : Subalgebra ℝ A} (D : Derivation ℝ A A) (h : ∀ a ∈ B, D a ∈ B) :
    Derivation ℝ B B :=
  Derivation.mk' (subalgebraRestrict D.toLinearMap h) fun a b =>
    Subtype.ext (D.leibniz (a : A) b)

/-- The restriction of a seminorm to a subalgebra. -/
@[expose] def subalgebraSeminorm (N : Seminorm ℝ A) (B : Subalgebra ℝ A) : Seminorm ℝ B :=
  N.comp B.val.toLinearMap

namespace JoinedOuterCalculus

variable (d : JoinedOuterCalculus J A) (B : Subalgebra ℝ A)

/-- The subalgebra `B` contains the coefficients of the calculus and is preserved by its
derivations and its average. -/
structure Stable : Prop where
  dx : ∀ a ∈ B, d.dx a ∈ B
  Y : ∀ j, ∀ a ∈ B, d.Y j a ∈ B
  av : ∀ a ∈ B, d.av a ∈ B
  P : d.P ∈ B
  b : d.b ∈ B
  q : d.q ∈ B
  P₁ : d.P₁ ∈ B
  θ : d.θ ∈ B

variable {B} (h : d.Stable B)

private theorem coe_sum (c : J → ℝ) (a : J → B) : ((∑ i, c i • a i : B) : A) = ∑ i, c i • (a i : A) := by
  rw [AddSubmonoidClass.coe_finsetSum]
  rfl

/-- The calculus on the subalgebra. -/
@[expose] noncomputable def restrict : JoinedOuterCalculus J B where
  dx := subalgebraDerivation d.dx h.dx
  Y j := subalgebraDerivation (d.Y j) (h.Y j)
  time := d.time
  rot := d.rot
  av := subalgebraRestrict d.av h.av
  k := d.k
  e := d.e
  P := ⟨d.P, h.P⟩
  b := ⟨d.b, h.b⟩
  q := ⟨d.q, h.q⟩
  P₁ := ⟨d.P₁, h.P₁⟩
  θ := ⟨d.θ, h.θ⟩
  dx_Y j a := Subtype.ext (d.dx_Y j a)
  Y_time j a := Subtype.ext <| by
    change d.Y j ((∑ i, d.time i • subalgebraDerivation (d.Y i) (h.Y i) a : B) : A) = _
    rw [coe_sum, coe_sum]
    exact d.Y_time j a
  Y_lap j a := Subtype.ext <| by
    change d.Y j ((∑ i, d.rot i • subalgebraDerivation (d.Y i) (h.Y i)
      (subalgebraDerivation (d.Y i) (h.Y i) a) : B) : A) = _
    rw [coe_sum, coe_sum]
    exact d.Y_lap j a
  dx_av a := Subtype.ext (d.dx_av a)
  Y_av j a := Subtype.ext (d.Y_av j a)
  Y_P j := Subtype.ext (d.Y_P j)
  Y_b j := Subtype.ext (d.Y_b j)
  Y_q j := Subtype.ext (d.Y_q j)
  Y_θ j := Subtype.ext (d.Y_θ j)

theorem coe_restrict_dx (a : B) : (((d.restrict h).dx a : B) : A) = d.dx a := rfl

theorem coe_restrict_av (a : B) : (((d.restrict h).av a : B) : A) = d.av a := rfl

theorem coe_restrict_D (l : ℕ) (a : B) : (((d.restrict h).D l a : B) : A) = d.D l a := by
  induction l generalizing a with
  | zero => rfl
  | succ l ih =>
    rw [D, D, derivationPower_succ', derivationPower_succ']
    exact ih _

theorem coe_restrict_W (b : List J) (a : B) : (((d.restrict h).W b a : B) : A) = d.W b a := by
  induction b with
  | nil => rfl
  | cons j b ih => exact congrArg (d.Y j) ih

theorem coe_restrict_D₀ (a : B) : (((d.restrict h).D₀ a : B) : A) = d.D₀ a := by
  rw [D₀_apply, D₀_apply, coe_sum]
  rfl

theorem coe_restrict_lap (a : B) : (((d.restrict h).lap a : B) : A) = d.lap a := by
  rw [lap_apply, lap_apply, coe_sum]
  rfl

theorem coe_restrict_L (a : B) : (((d.restrict h).L a : B) : A) = d.L a := by
  have h₁ := d.coe_restrict_D₀ h ((d.restrict h).dx a)
  have h₂ := d.coe_restrict_lap h a
  change d.dx (d.P * d.dx a) + d.k • (((d.restrict h).D₀ ((d.restrict h).dx a) : B) : A) -
    d.e • d.dx a + (1 / 4 : ℝ) • (d.b * (((d.restrict h).lap a : B) : A)) - d.q * a = _
  rw [h₁, h₂]
  rfl

theorem coe_restrict_T (j : ℕ) (a : B) : (((d.restrict h).T j a : B) : A) = d.T j a := by
  change d.dx (d.av (d.P₁ * d.av (d.dx a))) +
    ((j • (d.restrict h).av ((d.restrict h).dx (d.restrict h).P₁ *
      (d.restrict h).av ((d.restrict h).dx a)) : B) : A) = _
  rw [AddSubmonoidClass.coe_nsmul]
  rfl

theorem coe_restrict_field (F : B) (l : ℕ) (b : List J) :
    (((d.restrict h).field F l b : B) : A) = d.field F l b := by
  have h₁ := d.coe_restrict_D h l ((d.restrict h).W b F)
  rw [d.coe_restrict_W h] at h₁
  change (((d.restrict h).θ ^ l : B) : A) * (((d.restrict h).D l ((d.restrict h).W b F) : B) : A) = _
  rw [h₁, SubmonoidClass.coe_pow]
  rfl

theorem subalgebraSeminorm_apply (N : Seminorm ℝ A) (a : B) : subalgebraSeminorm N B a = N a := rfl

/-- The norm of order `m` is the one of the given calculus. -/
theorem restrict_orderNorm (N : Seminorm ℝ A) (m : ℕ) (F : B) :
    (d.restrict h).orderNorm (subalgebraSeminorm N B) m F = d.orderNorm N m F := by
  unfold orderNorm joinedLowSum joinedOrderSum joinedWordSum
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun b _ => ?_
  simp only [orderTerm, subalgebraSeminorm_apply, coe_restrict_D, coe_restrict_W, coe_restrict_D₀]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  change |d.rot j| * N (d.D y.1 (d.Y j (((d.restrict h).W (List.ofFn b) F : B) : A))) = _
  rw [coe_restrict_W]

end JoinedOuterCalculus

end NLW
