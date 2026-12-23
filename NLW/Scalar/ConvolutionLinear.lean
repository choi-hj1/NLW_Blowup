module

public import NLW.Scalar.SliceMeasurable
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Linearity of the Fourier convolution in each field

The coefficient-initialized fold in Section 9.4 is additive and real homogeneous in each field as an
identity almost everywhere in frequency. Joint measurability lifts the slice identities to the
product of time measure and spatial volume.
-/

public section

namespace NLW

open MeasureTheory

/-- The coefficient-initialized spatial convolution of the fields in index order. -/
@[expose] noncomputable def fieldConvolution {l : ℕ} (c : Space → ℂ)
    (q : Fin l → Space → ℂ) : Space → ℂ :=
  (List.ofFn q).foldl complexConvolution c

private theorem fieldConvolution_succ {l : ℕ} (c : Space → ℂ)
    (q : Fin (l + 1) → Space → ℂ) :
    fieldConvolution c q = fieldConvolution (complexConvolution c (q 0)) (Fin.tail q) := by
  simp only [fieldConvolution, List.ofFn_succ, List.foldl_cons, Fin.tail_def]

private theorem complexConvolution_congr {f f' g g' : Space → ℂ}
    (hf : f =ᵐ[volume] f') (hg : g =ᵐ[volume] g') :
    complexConvolution f g =ᵐ[volume] complexConvolution f' g' := by
  filter_upwards [] with x
  have hg' := (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hg
  apply integral_congr_ae
  filter_upwards [hf, hg'] with y hy hz
  rw [hy, hz]

private theorem complexConvolution_add_left {f f' g : Space → ℂ}
    (hf : Integrable f) (hf' : Integrable f') (hg : Integrable g) :
    complexConvolution (f + f') g =ᵐ[volume] complexConvolution f g + complexConvolution f' g := by
  filter_upwards [ae_integrable_complexConvolution_integrand hf hg,
    ae_integrable_complexConvolution_integrand hf' hg] with x h h'
  simp only [complexConvolution, Pi.add_apply, add_mul, integral_add h h']

private theorem complexConvolution_add_right {f g g' : Space → ℂ}
    (hf : Integrable f) (hg : Integrable g) (hg' : Integrable g') :
    complexConvolution f (g + g') =ᵐ[volume] complexConvolution f g + complexConvolution f g' := by
  filter_upwards [ae_integrable_complexConvolution_integrand hf hg,
    ae_integrable_complexConvolution_integrand hf hg'] with x h h'
  simp only [complexConvolution, Pi.add_apply, mul_add, integral_add h h']

private theorem complexConvolution_smul_left (r : ℝ) (f g : Space → ℂ) :
    complexConvolution (r • f) g = r • complexConvolution f g := by
  funext x
  simp only [complexConvolution, Pi.smul_apply, smul_mul_assoc, integral_smul]

private theorem complexConvolution_smul_right (r : ℝ) (f g : Space → ℂ) :
    complexConvolution f (r • g) = r • complexConvolution f g := by
  funext x
  simp only [complexConvolution, Pi.smul_apply, mul_smul_comm, integral_smul]

/-- The convolution depends only on the almost-everywhere classes of the coefficient
and the fields. -/
theorem fieldConvolution_congr_ae {l : ℕ} {c c' : Space → ℂ}
    {q q' : Fin l → Space → ℂ} (hc : c =ᵐ[volume] c')
    (hq : ∀ i, q i =ᵐ[volume] q' i) :
    fieldConvolution c q =ᵐ[volume] fieldConvolution c' q' := by
  induction l generalizing c c' with
  | zero => simpa only [fieldConvolution, List.ofFn_zero, List.foldl_nil] using hc
  | succ l ih =>
    rw [fieldConvolution_succ, fieldConvolution_succ]
    exact ih (complexConvolution_congr hc (hq 0)) (fun i => hq i.succ)

private theorem fieldConvolution_add_coeff_ae {l : ℕ} {c d : Space → ℂ}
    {q : Fin l → Space → ℂ} (hc : Integrable c) (hd : Integrable d)
    (hq : ∀ i, Integrable (q i)) :
    fieldConvolution (c + d) q =ᵐ[volume] fieldConvolution c q + fieldConvolution d q := by
  induction l generalizing c d with
  | zero => simp only [fieldConvolution, List.ofFn_zero, List.foldl_nil]; rfl
  | succ l ih =>
    simp only [fieldConvolution_succ]
    exact (fieldConvolution_congr_ae (complexConvolution_add_left hc hd (hq 0))
      (fun _ => Filter.EventuallyEq.rfl)).trans
      (ih (integrable_complexConvolution hc (hq 0)) (integrable_complexConvolution hd (hq 0))
        (fun i => hq i.succ))

private theorem fieldConvolution_smul_coeff (r : ℝ) {l : ℕ} (c : Space → ℂ)
    (q : Fin l → Space → ℂ) : fieldConvolution (r • c) q = r • fieldConvolution c q := by
  induction l generalizing c with
  | zero => simp only [fieldConvolution, List.ofFn_zero, List.foldl_nil]
  | succ l ih =>
    simp only [fieldConvolution_succ, complexConvolution_smul_left, ih]

/-- Replacing one field by a sum distributes the convolution almost everywhere. -/
theorem fieldConvolution_update_add_ae {l : ℕ} {c u v : Space → ℂ}
    {q : Fin l → Space → ℂ} (i : Fin l) (hc : Integrable c) (hq : ∀ j, Integrable (q j))
    (hu : Integrable u) (hv : Integrable v) :
    fieldConvolution c (Function.update q i (u + v)) =ᵐ[volume]
      fieldConvolution c (Function.update q i u) + fieldConvolution c (Function.update q i v) := by
  induction l generalizing c with
  | zero => exact Fin.elim0 i
  | succ l ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [fieldConvolution_succ, Function.update_self, Fin.tail_update_zero]
      exact (fieldConvolution_congr_ae (complexConvolution_add_right hc hu hv)
        (fun _ => Filter.EventuallyEq.rfl)).trans
        (fieldConvolution_add_coeff_ae (integrable_complexConvolution hc hu)
          (integrable_complexConvolution hc hv) (fun j => hq j.succ))
    · simp only [fieldConvolution_succ, Function.update_of_ne ((Fin.succ_ne_zero j).symm),
        Fin.tail_update_succ]
      exact ih j (integrable_complexConvolution hc (hq 0)) (fun k => hq k.succ)

/-- A real scalar in any field factors out of the convolution almost everywhere. -/
theorem fieldConvolution_update_smul_ae {l : ℕ} (c u : Space → ℂ)
    (q : Fin l → Space → ℂ) (i : Fin l) (r : ℝ) :
    fieldConvolution c (Function.update q i (r • u)) =ᵐ[volume]
      r • fieldConvolution c (Function.update q i u) := by
  induction l generalizing c with
  | zero => exact Fin.elim0 i
  | succ l ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [fieldConvolution_succ, Function.update_self, Fin.tail_update_zero,
        complexConvolution_smul_right, fieldConvolution_smul_coeff]; rfl
    · simp only [fieldConvolution_succ, Function.update_of_ne ((Fin.succ_ne_zero j).symm),
        Fin.tail_update_succ]
      exact ih (complexConvolution c (q 0)) (Fin.tail q) j

section Product

variable {T : Type*} [MeasurableSpace T] {μ : Measure T} {l : ℕ}
variable {c d u v : T → Space → ℂ} {q p : Fin l → T → Space → ℂ}

/-- The field convolution of jointly measurable profiles is jointly measurable. -/
theorem measurable_fieldConvolution (hc : Measurable (Function.uncurry c))
    (hq : ∀ j, Measurable (Function.uncurry (q j))) :
    Measurable (fun z : T × Space => fieldConvolution (c z.1) (fun j => q j z.1) z.2) := by
  simpa only [fieldConvolution, List.ofFn_eq_map] using
    (measurable_foldl_complexConvolution (List.finRange l) hc (fun j _ => hq j))

private theorem measurable_fieldConvolution_update (hc : Measurable (Function.uncurry c))
    (hq : ∀ j, Measurable (Function.uncurry (q j)))
    (hu : Measurable (Function.uncurry u)) (i : Fin l) :
    Measurable (fun z : T × Space =>
      fieldConvolution (c z.1) (Function.update (fun j => q j z.1) i (u z.1)) z.2) := by
  have hupdate (a : T) :
      (fun j => Function.update q i u j a) = Function.update (fun j => q j a) i (u a) := by
    funext j
    simp only [Function.update_apply]
    split <;> rfl
  simp_rw [← hupdate]
  apply measurable_fieldConvolution hc
  intro j
  by_cases h : j = i
  · subst j
    simpa only [Function.update_self] using hu
  · simpa only [Function.update_of_ne h] using hq j

/-- Additivity in one field holds for the product measure under joint measurability
and almost-everywhere time-slice integrability. -/
theorem fieldConvolution_update_add_ae_prod (i : Fin l)
    (hc : Measurable (Function.uncurry c)) (hq : ∀ j, Measurable (Function.uncurry (q j)))
    (hu : Measurable (Function.uncurry u)) (hv : Measurable (Function.uncurry v))
    (hci : ∀ᵐ a ∂μ, Integrable (c a)) (hqi : ∀ j, ∀ᵐ a ∂μ, Integrable (q j a))
    (hui : ∀ᵐ a ∂μ, Integrable (u a)) (hvi : ∀ᵐ a ∂μ, Integrable (v a)) :
    (fun z : T × Space =>
      fieldConvolution (c z.1) (Function.update (fun j => q j z.1) i (u z.1 + v z.1)) z.2)
    =ᵐ[μ.prod volume] (fun z =>
      fieldConvolution (c z.1) (Function.update (fun j => q j z.1) i (u z.1)) z.2 +
      fieldConvolution (c z.1) (Function.update (fun j => q j z.1) i (v z.1)) z.2) := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (measurable_fieldConvolution_update hc hq (u := fun a => u a + v a) (hu.add hv) i)
    ((measurable_fieldConvolution_update hc hq hu i).add
      (measurable_fieldConvolution_update hc hq hv i)))).2
  filter_upwards [hci, ae_all_iff.mpr hqi, hui, hvi] with a hca hqa hua hva
  exact fieldConvolution_update_add_ae i hca hqa hua hva

/-- Real homogeneity in a field holds for jointly measurable profiles in the
product measure, also for a jointly measurable time-dependent real scalar. -/
theorem fieldConvolution_update_smul_ae_prod (i : Fin l) {r : T → ℝ} (hr : Measurable r)
    (hc : Measurable (Function.uncurry c)) (hq : ∀ j, Measurable (Function.uncurry (q j)))
    (hu : Measurable (Function.uncurry u)) :
    (fun z : T × Space =>
      fieldConvolution (c z.1) (Function.update (fun j => q j z.1) i (r z.1 • u z.1)) z.2)
    =ᵐ[μ.prod volume] (fun z => r z.1 •
      fieldConvolution (c z.1) (Function.update (fun j => q j z.1) i (u z.1)) z.2) := by
  have hr' := hr.comp (measurable_fst : Measurable (Prod.fst : T × Space → T))
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (measurable_fieldConvolution_update hc hq (u := fun a => r a • u a) (hr'.smul hu) i)
    (hr'.smul (measurable_fieldConvolution_update hc hq hu i)))).2
  exact Filter.Eventually.of_forall fun a => fieldConvolution_update_smul_ae (c a) (u a)
    (fun j => q j a) i (r a)

/-- Product-measure almost-everywhere agreement of the jointly measurable coefficient
and fields implies product-measure almost-everywhere agreement of the convolutions. -/
theorem fieldConvolution_congr_ae_prod
    (hc : Measurable (Function.uncurry c)) (hd : Measurable (Function.uncurry d))
    (hq : ∀ j, Measurable (Function.uncurry (q j)))
    (hp : ∀ j, Measurable (Function.uncurry (p j)))
    (hcd : Function.uncurry c =ᵐ[μ.prod volume] Function.uncurry d)
    (hqp : ∀ j, Function.uncurry (q j) =ᵐ[μ.prod volume] Function.uncurry (p j)) :
    (fun z : T × Space => fieldConvolution (c z.1) (fun j => q j z.1) z.2) =ᵐ[μ.prod volume]
      (fun z => fieldConvolution (d z.1) (fun j => p j z.1) z.2) := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (measurable_fieldConvolution hc hq) (measurable_fieldConvolution hd hp))).2
  filter_upwards [Measure.ae_ae_eq_of_ae_eq_uncurry hcd,
    ae_all_iff.mpr (fun j => Measure.ae_ae_eq_of_ae_eq_uncurry (hqp j))] with a hca hqa
  exact fieldConvolution_congr_ae hca hqa

end Product

end NLW
