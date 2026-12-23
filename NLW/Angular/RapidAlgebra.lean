module

public import NLW.Angular.ConvolutionRing
public import NLW.Angular.LatticeOperators
public import Mathlib.Algebra.Algebra.Rat

/-! # The convolution algebra of rapidly decreasing wave lattice coefficients

Addition, subtraction, negation, and rational scalar multiplication act coefficientwise.
Multiplication of two series is convolution, with the delta family at zero as its unit.
-/

public section

namespace NLW

/-- A complex coefficient family on the wave lattice with summable norm at every
polynomial weight. -/
structure RapidSeries where
  /-- The coefficient at each mode. -/
  coeff : WaveLattice → ℂ
  /-- The coefficient family decays rapidly. -/
  rapid : RapidLattice coeff

namespace RapidSeries

instance : CoeFun RapidSeries (fun _ ↦ WaveLattice → ℂ) :=
  ⟨RapidSeries.coeff⟩

/-- Bundling a coefficient family preserves each of its coefficients. -/
@[simp] theorem mk_apply (f : WaveLattice → ℂ) (hf : RapidLattice f) (n : WaveLattice) :
    (RapidSeries.mk f hf) n = f n := rfl

/-- A bundled series has rapid decay when viewed as a function of the mode. -/
theorem rapid_coe (f : RapidSeries) : RapidLattice (f : WaveLattice → ℂ) :=
  f.rapid

/-- Two series are equal when all of their coefficients agree. -/
@[ext] theorem ext {f g : RapidSeries} (h : ∀ n, f n = g n) : f = g := by
  cases f
  cases g
  congr
  exact funext h

instance : Zero RapidSeries where
  zero := ⟨0, fun j ↦ by simp only [Pi.zero_apply, norm_zero, mul_zero, summable_zero]⟩

instance : Add RapidSeries where
  add f g := ⟨f.coeff + g.coeff, f.rapid.add g.rapid⟩

instance : Neg RapidSeries where
  neg f := ⟨-f.coeff, fun j ↦ by simpa only [Pi.neg_apply, norm_neg] using f.rapid j⟩

/-- Rapid series form a commutative ring with convolution as multiplication. -/
noncomputable instance : CommRing RapidSeries where
  zero := 0
  one := ⟨latticeDelta, rapid_lattice_delta⟩
  add := (· + ·)
  sub f g := ⟨f.coeff - g.coeff, f.rapid.sub g.rapid⟩
  neg := Neg.neg
  mul f g := ⟨latticeConv f.coeff g.coeff, f.rapid.conv g.rapid⟩
  add_assoc f g h := ext fun n ↦ add_assoc (f n) (g n) (h n)
  add_comm f g := ext fun n ↦ add_comm (f n) (g n)
  zero_add f := ext fun n ↦ zero_add (f n)
  add_zero f := ext fun n ↦ add_zero (f n)
  neg_add_cancel f := ext fun n ↦ neg_add_cancel (f n)
  sub_eq_add_neg f g := ext fun n ↦ sub_eq_add_neg (f n) (g n)
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc f g h := ext fun n ↦ lattice_conv_assoc f.rapid g.rapid h.rapid n
  mul_comm f g := ext fun n ↦ lattice_conv_comm_apply f g n
  one_mul f := ext fun n ↦ lattice_conv_delta_left f n
  mul_one f := ext fun n ↦ lattice_conv_delta_right f n
  zero_mul f := ext fun n ↦ lattice_conv_zero_left f n
  mul_zero f := ext fun n ↦ lattice_conv_zero_right f n
  left_distrib f g h := ext fun n ↦ lattice_conv_add_right f.rapid g.rapid h.rapid n
  right_distrib f g h := ext fun n ↦ lattice_conv_add_left f.rapid g.rapid h.rapid n

/-- The zero series has zero coefficients. -/
@[simp] theorem zero_apply (n : WaveLattice) : (0 : RapidSeries) n = 0 := rfl

/-- The unit series is the delta family at the zero mode. -/
@[simp] theorem one_apply (n : WaveLattice) : (1 : RapidSeries) n = latticeDelta n := rfl

/-- Addition acts coefficientwise. -/
@[simp] theorem add_apply (f g : RapidSeries) (n : WaveLattice) :
    (f + g) n = f n + g n := rfl

/-- Subtraction acts coefficientwise. -/
@[simp] theorem sub_apply (f g : RapidSeries) (n : WaveLattice) :
    (f - g) n = f n - g n := rfl

/-- Negation acts coefficientwise. -/
@[simp] theorem neg_apply (f : RapidSeries) (n : WaveLattice) : (-f) n = -f n := rfl

/-- The coefficient of a product is given by lattice convolution. -/
@[simp] theorem mul_apply (f g : RapidSeries) (n : WaveLattice) :
    (f * g) n = latticeConv f g n := rfl

/-- The rational algebra acts coefficientwise, embedding scalars as multiples of the delta. -/
noncomputable instance : Algebra ℚ RapidSeries where
  smul q f := ⟨(q : ℂ) • f.coeff, f.rapid.smul (q : ℂ)⟩
  algebraMap :=
    { toFun := fun q ↦ ⟨(q : ℂ) • latticeDelta, rapid_lattice_delta.smul (q : ℂ)⟩
      map_zero' := ext fun n ↦ by
        change ((0 : ℚ) : ℂ) • latticeDelta n = 0
        rw [Rat.cast_zero, zero_smul]
      map_one' := ext fun n ↦ by
        change ((1 : ℚ) : ℂ) • latticeDelta n = latticeDelta n
        rw [Rat.cast_one, one_smul]
      map_add' := fun q r ↦ ext fun n ↦ by
        change ((q + r : ℚ) : ℂ) • latticeDelta n =
          (q : ℂ) • latticeDelta n + (r : ℂ) • latticeDelta n
        rw [Rat.cast_add, add_smul]
      map_mul' := fun q r ↦ ext fun n ↦ by
        change ((q * r : ℚ) : ℂ) • latticeDelta n =
          latticeConv ((q : ℂ) • latticeDelta) ((r : ℂ) • latticeDelta) n
        rw [lattice_conv_smul_left, lattice_conv_smul_right, lattice_conv_delta_left,
          Rat.cast_mul, smul_smul] }
  commutes' _ _ := mul_comm _ _
  smul_def' q f := ext fun n ↦ by
    change (q : ℂ) • f n = latticeConv ((q : ℂ) • latticeDelta) f n
    rw [lattice_conv_smul_left, lattice_conv_delta_left]

/-- Multiplication by a rational scalar multiplies each complex coefficient by its cast. -/
@[simp] theorem rat_smul_apply (q : ℚ) (f : RapidSeries) (n : WaveLattice) :
    (q • f) n = (q : ℂ) * f n := by rfl

/-- The image of a rational scalar is supported at the zero mode. -/
@[simp] theorem algebraMap_apply (q : ℚ) (n : WaveLattice) :
    (algebraMap ℚ RapidSeries q) n = (q : ℂ) * latticeDelta n := by rfl

end RapidSeries

end NLW
