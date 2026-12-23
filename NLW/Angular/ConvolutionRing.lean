module

public import NLW.Angular.LatticeDecay
public import NLW.Angular.WeightedConvolution

import NLW.Angular.ResonantLine
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Pointwise convolution laws for wave lattice coefficients -/

public section

namespace NLW

variable {f g h : WaveLattice → ℂ}

/-- The delta family at the zero mode. -/
@[expose] def latticeDelta (n : WaveLattice) : ℂ :=
  if n = 0 then 1 else 0

/-- The delta family at zero has rapid decay. -/
theorem rapid_lattice_delta : RapidLattice latticeDelta := by
  intro j
  have hs := hasSum_ite_eq (0 : WaveLattice) (latticeWeight 0 ^ j * ‖(1 : ℂ)‖)
  refine hs.summable.congr ?_
  intro n
  by_cases hn : n = 0
  · subst n
    simp only [latticeDelta, ite_true]
  · simp only [latticeDelta, ite_eq_right hn, norm_zero, mul_zero]

private theorem summable_norm_of_rapid_lattice (hf : RapidLattice f) :
    Summable (fun m ↦ ‖f m‖) := by
  simpa only [pow_zero, one_mul] using hf 0

private theorem summable_lattice_conv_term (hf : RapidLattice f) (hg : RapidLattice g)
    (n : WaveLattice) : Summable (fun m ↦ f m * g (n - m)) :=
  (summable_norm_lattice_conv_term (hf 0) (hg 0) n).of_norm

/-- Convolution is commutative at each output mode. -/
theorem lattice_conv_comm_apply (f g : WaveLattice → ℂ) (n : WaveLattice) :
    latticeConv f g n = latticeConv g f n :=
  lattice_conv_comm f g n

/-- Convolution of three rapidly decreasing families is associative at each output mode. -/
theorem lattice_conv_assoc (hf : RapidLattice f) (hg : RapidLattice g)
    (hh : RapidLattice h) (n : WaveLattice) :
    latticeConv (latticeConv f g) h n = latticeConv f (latticeConv g h) n := by
  -- Restrict the absolutely summable product to triples with sum `n`.
  have hprod : Summable (fun p : (WaveLattice × WaveLattice) × WaveLattice ↦
      ‖(f p.1.1 * g p.1.2) * h p.2‖) :=
    ((summable_norm_of_rapid_lattice hf).mul_norm
      (summable_norm_of_rapid_lattice hg)).mul_norm (summable_norm_of_rapid_lattice hh)
  let term (p : WaveLattice × WaveLattice) : ℂ :=
    (f p.1 * g p.2) * h (n - p.1 - p.2)
  have hterm : Summable term := by
    apply Summable.of_norm
    exact hprod.comp_injective
      (i := fun p : WaveLattice × WaveLattice ↦ (p, n - p.1 - p.2))
      (fun _ _ hp ↦ congrArg Prod.fst hp)
  -- The first coordinate on the left is the intermediate output mode.
  let e : WaveLattice × WaveLattice ≃ WaveLattice × WaveLattice :=
    { toFun := fun (u, a) ↦ (a, u - a)
      invFun := fun (a, b) ↦ (b + a, a)
      left_inv := fun (u, a) ↦ Prod.ext (sub_add_cancel u a) rfl
      right_inv := fun (a, b) ↦ Prod.ext rfl (add_sub_cancel_right b a) }
  calc
    latticeConv (latticeConv f g) h n =
        ∑' u, ∑' a, (f a * g (u - a)) * h (n - u) := by
      simp only [latticeConv, tsum_mul_right]
    _ = ∑' u, ∑' a, term (e (u, a)) := by
      refine tsum_congr fun u ↦ tsum_congr fun a ↦ ?_
      change (f a * g (u - a)) * h (n - u) =
        (f a * g (u - a)) * h (n - a - (u - a))
      rw [sub_sub, add_comm a (u - a), sub_add_cancel]
    _ = ∑' p : WaveLattice × WaveLattice, term (e p) :=
      (e.summable_iff.mpr hterm).tsum_prod.symm
    _ = ∑' p : WaveLattice × WaveLattice, term p := e.tsum_eq term
    _ = ∑' a, ∑' b, term (a, b) := hterm.tsum_prod
    _ = latticeConv f (latticeConv g h) n := by
      simp only [latticeConv, ← tsum_mul_left, term, mul_assoc]

/-- Convolution distributes over addition in its first input. -/
theorem lattice_conv_add_left (hf : RapidLattice f) (hg : RapidLattice g)
    (hh : RapidLattice h) (n : WaveLattice) :
    latticeConv (f + g) h n = latticeConv f h n + latticeConv g h n := by
  simp only [latticeConv, Pi.add_apply, add_mul]
  exact (summable_lattice_conv_term hf hh n).tsum_add (summable_lattice_conv_term hg hh n)

/-- Convolution distributes over addition in its second input. -/
theorem lattice_conv_add_right (hf : RapidLattice f) (hg : RapidLattice g)
    (hh : RapidLattice h) (n : WaveLattice) :
    latticeConv f (g + h) n = latticeConv f g n + latticeConv f h n := by
  simp only [latticeConv, Pi.add_apply, mul_add]
  exact (summable_lattice_conv_term hf hg n).tsum_add (summable_lattice_conv_term hf hh n)

/-- A complex scalar in the first input factors out of convolution. -/
theorem lattice_conv_smul_left (c : ℂ) (f g : WaveLattice → ℂ) (n : WaveLattice) :
    latticeConv (c • f) g n = c • latticeConv f g n := by
  simp only [latticeConv, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

/-- A complex scalar in the second input factors out of convolution. -/
theorem lattice_conv_smul_right (c : ℂ) (f g : WaveLattice → ℂ) (n : WaveLattice) :
    latticeConv f (c • g) n = c • latticeConv f g n := by
  rw [lattice_conv_comm_apply f, lattice_conv_smul_left, lattice_conv_comm_apply g]

/-- Convolution with the zero family on the left gives zero. -/
@[simp] theorem lattice_conv_zero_left (f : WaveLattice → ℂ) (n : WaveLattice) :
    latticeConv 0 f n = 0 := by
  simp only [latticeConv, Pi.zero_apply, zero_mul, tsum_zero]

/-- Convolution with the zero family on the right gives zero. -/
@[simp] theorem lattice_conv_zero_right (f : WaveLattice → ℂ) (n : WaveLattice) :
    latticeConv f 0 n = 0 := by
  simp only [latticeConv, Pi.zero_apply, mul_zero, tsum_zero]

/-- The delta family at zero is a left identity for convolution. -/
@[simp] theorem lattice_conv_delta_left (f : WaveLattice → ℂ) (n : WaveLattice) :
    latticeConv latticeDelta f n = f n := by
  rw [latticeConv, tsum_eq_single (0 : WaveLattice)]
  · simp only [latticeDelta, ite_true, one_mul, sub_zero]
  · intro m hm
    simp only [latticeDelta, ite_eq_right hm, zero_mul]

/-- The delta family at zero is a right identity for convolution. -/
@[simp] theorem lattice_conv_delta_right (f : WaveLattice → ℂ) (n : WaveLattice) :
    latticeConv f latticeDelta n = f n := by
  rw [lattice_conv_comm_apply f, lattice_conv_delta_left]

end NLW
