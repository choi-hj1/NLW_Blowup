module

public import NLW.Angular.Mean

/-! # Angular means of finite weighted sums -/

public section

open scoped BigOperators

namespace NLW

/-- A finite weighted double sum of continuous angular functions is continuous. -/
theorem continuous_weighted_double_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → κ → ℝ) {f : ι → κ → ℝ × ℝ → ℝ}
    (hf : ∀ i j, Continuous (f i j)) :
    Continuous (fun θ => ∑ i, ∑ j, w i j * f i j θ) :=
  continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => continuous_const.mul (hf i j)

/-- A finite weighted triple sum of continuous angular functions is continuous. -/
theorem continuous_weighted_triple_sum {ι κ ν : Type*}
    [Fintype ι] [Fintype κ] [Fintype ν]
    (w : ι → κ → ν → ℝ) {f : ι → κ → ν → ℝ × ℝ → ℝ}
    (hf : ∀ i j k, Continuous (f i j k)) :
    Continuous (fun θ => ∑ i, ∑ j, ∑ k, w i j k * f i j k θ) :=
  continuous_finsetSum _ fun i _ => continuous_weighted_double_sum (w i) (hf i)

/-- The angular mean distributes over a finite weighted double sum. -/
theorem angularMean_weighted_double_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → κ → ℝ) {f : ι → κ → ℝ × ℝ → ℝ}
    (hf : ∀ i j, Continuous (f i j)) :
    angularMean (fun θ => ∑ i, ∑ j, w i j * f i j θ) =
      ∑ i, ∑ j, w i j * angularMean (f i j) := by
  have hc (i : ι) (j : κ) : Continuous (fun θ => w i j * f i j θ) :=
    continuous_const.mul (hf i j)
  calc
    _ = ∑ i, angularMean (fun θ => ∑ j, w i j * f i j θ) :=
      angularMean_sum Finset.univ (fun i _ => continuous_finsetSum _ fun j _ => hc i j)
    _ = _ := Finset.sum_congr rfl fun i _ => by
      rw [angularMean_sum Finset.univ (fun j _ => hc i j)]
      simp only [angularMean_const_mul]

/-- The angular mean distributes over a finite weighted triple sum. -/
theorem angularMean_weighted_triple_sum {ι κ ν : Type*}
    [Fintype ι] [Fintype κ] [Fintype ν]
    (w : ι → κ → ν → ℝ) {f : ι → κ → ν → ℝ × ℝ → ℝ}
    (hf : ∀ i j k, Continuous (f i j k)) :
    angularMean (fun θ => ∑ i, ∑ j, ∑ k, w i j k * f i j k θ) =
      ∑ i, ∑ j, ∑ k, w i j k * angularMean (f i j k) := by
  calc
    _ = ∑ i, angularMean (fun θ => ∑ j, ∑ k, w i j k * f i j k θ) :=
      angularMean_sum Finset.univ (fun i _ => continuous_weighted_double_sum (w i) (hf i))
    _ = _ := Finset.sum_congr rfl fun i _ => angularMean_weighted_double_sum (w i) (hf i)

end NLW
