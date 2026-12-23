module

public import NLW.Scalar.AbsoluteConvolution
public import NLW.Scalar.ShiftWeight
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

import NLW.Scalar.IteratedYoung
import NLW.Scalar.MeanTail
import Mathlib.Data.List.InsertIdx

/-! # High-frequency spatial product estimate

At fixed time, the output bracket cutoff is `H⁻⁴` and the input cutoff is
`H⁻²`. The mean-frequency weight and iterated Young inequality transfer the
derivative cost to one input per summand.
-/

public section

namespace NLW

open MeasureTheory FourierTransform
open scoped BigOperators

/-- The bracket power restricted to frequencies whose bracket is at least the cutoff. -/
@[expose] noncomputable def bracketTailWeight (cutoff : ℝ) (k : ℕ) (x : Space) : ℝ :=
  if cutoff ≤ japaneseBracket x then japaneseBracket x ^ k else 0

/-- A bracket tail weight is nonnegative, including at order zero. -/
theorem bracketTailWeight_nonneg (cutoff : ℝ) (k : ℕ) (x : Space) :
    0 ≤ bracketTailWeight cutoff k x := by
  unfold bracketTailWeight
  split
  · exact pow_nonneg (japaneseBracket_pos x).le _
  · exact le_rfl

/-- The cutoff bracket power is measurable in the frequency. -/
theorem measurable_bracketTailWeight (cutoff : ℝ) (k : ℕ) :
    Measurable (bracketTailWeight cutoff k) := by
  have hb := (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  exact (hb.pow_const k).ite (measurableSet_le measurable_const hb) measurable_const

private theorem meanTailWeight_eq_bracketTailWeight (H : ℝ) (k j : ℕ) (x : Space) :
    meanTailWeight H k j x =
      bracketTailWeight (H ^ (-2 : ℝ)) k ((j : ℝ)⁻¹ • x) := rfl

/-- For a nonempty list of integrable complex Fourier profiles, with `n` inputs
and `n * H² ≤ 1`, the spatial product is the inverse transform of their
iterated convolution. At derivative order `k`, the `H⁻⁴` output tail is bounded
in `L²` by `n ^ k` times the sum over all input positions. Each summand uses the
`H⁻²`-restricted weighted `L²` norm of that input and the full Fourier `L¹`
norms of all other inputs. -/
theorem tail_weighted_spatial_product {H : ℝ} (hH : 0 < H) (k : ℕ)
    {f : Space → ℂ} {fs : List (Space → ℂ)}
    (hscale : ((fs.length + 1 : ℕ) : ℝ) * H ^ 2 ≤ 1)
    (hinput : ∀ g ∈ f :: fs, Integrable g ∧
      MemLp (fun x => bracketTailWeight (H ^ (-2 : ℝ)) k x • g x) 2 volume) :
    let F := fs.foldl complexConvolution f
    let U := bracketTailWeight (H ^ (-4 : ℝ)) k
    Integrable F ∧
      (∀ x, 𝓕⁻ F x = 𝓕⁻ f x * (fs.map (fun g : Space → ℂ => 𝓕⁻ g x)).prod) ∧
      MemLp (fun x => U x • F x) 2 volume ∧
      lpNorm (fun x => U x • F x) 2 volume ≤ ((fs.length + 1 : ℕ) : ℝ) ^ k *
        ∑ i : Fin (f :: fs).length,
          lpNorm (fun x => bracketTailWeight (H ^ (-2 : ℝ)) k x • (f :: fs)[i] x) 2 volume *
            (((f :: fs).eraseIdx i).map (fun g => lpNorm g 1 volume)).prod := by
  intro F U
  let V := meanTailWeight H k (E := Space)
  let A := ((fs.length + 1 : ℕ) : ℝ) ^ k
  have hA : 0 ≤ A := pow_nonneg (Nat.cast_nonneg _) _
  have hVm (j : ℕ) : Measurable (V j) := by
    change Measurable (meanTailWeight H k j : Space → ℝ)
    rw [show (meanTailWeight H k j : Space → ℝ) =
      fun x => bracketTailWeight (H ^ (-2 : ℝ)) k ((j : ℝ)⁻¹ • x) from
        funext (meanTailWeight_eq_bracketTailWeight H k j)]
    exact (measurable_bracketTailWeight (H ^ (-2 : ℝ)) k).comp
      (continuous_id.const_smul (j : ℝ)⁻¹).measurable
  have hV (j : ℕ) (x : Space) : 0 ≤ V j x := by
    change 0 ≤ meanTailWeight H k j x
    rw [meanTailWeight_eq_bracketTailWeight]
    exact bracketTailWeight_nonneg _ _ _
  have hVone (x : Space) : V 1 x = bracketTailWeight (H ^ (-2 : ℝ)) k x := by
    simp only [V, meanTailWeight_eq_bracketTailWeight, Nat.cast_one, inv_one, one_smul]
  have hf := (hinput f (List.mem_cons_self ..)).1
  have hfs (g : Space → ℂ) (hg : g ∈ fs) : Integrable g :=
    (hinput g (List.mem_cons_of_mem _ hg)).1
  have hF := integrable_foldl_complexConvolution hf hfs
  let absProfile := fun (g : Space → ℂ) (x : Space) => ‖g x‖
  let G := (fs.map absProfile).foldl realConvolution (absProfile f)
  have hnorm (g : Space → ℂ) (x : Space) :
      ‖bracketTailWeight (H ^ (-2 : ℝ)) k x • g x‖ = V 1 x * absProfile g x := by
    rw [norm_smul, Real.norm_of_nonneg (bracketTailWeight_nonneg _ _ _), hVone]
  have habs (g : Space → ℂ) (hg : g ∈ f :: fs) :
      Integrable (absProfile g) ∧ (∀ᵐ x : Space, 0 ≤ absProfile g x) ∧
        MemLp (fun x => V 1 x * absProfile g x) 2 volume := by
    obtain ⟨hg₁, hg₂⟩ := hinput g hg
    exact ⟨hg₁.norm, .of_forall (fun x => norm_nonneg (g x)),
      hg₂.norm.ae_eq (.of_forall (hnorm g))⟩
  obtain ⟨hf₁, hf₀, hf₂⟩ := habs f (List.mem_cons_self ..)
  have htail (g : Space → ℝ) (hg : g ∈ fs.map absProfile) :
      Integrable g ∧ (∀ᵐ x : Space, 0 ≤ g x) ∧ MemLp (fun x => V 1 x * g x) 2 volume := by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
    exact habs a (List.mem_cons_of_mem _ ha)
  obtain ⟨_, _, _, hG₂, hGnorm⟩ := weighted_young_foldl_realConvolution
    (fun j _ => hVm j) (fun j _ => hV j)
    (fun _ hj x y => meanTailWeight_succ_le_max hH k hj x y) hf₁ hf₀ hf₂ htail
  have hmajor : ∀ᵐ x : Space, ‖F x‖ ≤ G x := by
    have hpairs (q : (Space → ℂ) × (Space → ℝ))
        (hq : q ∈ fs.map (fun g => (g, absProfile g))) :
        Integrable q.1 ∧ Integrable q.2 ∧ ∀ᵐ x : Space, ‖q.1 x‖ ≤ q.2 x := by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hq
      exact ⟨hfs g hg, (hfs g hg).norm, .of_forall (fun _ => le_rfl)⟩
    simpa only [List.map_map, Function.comp_def, List.map_id'] using
      norm_foldl_complexConvolution_le_foldl_realConvolution hf hf₁
        (.of_forall fun _ => le_rfl) hpairs
  have hcompare (x : Space) : U x ≤ A * V (fs.length + 1) x := by
    unfold U bracketTailWeight
    split
    · rename_i hx
      exact japaneseBracket_pow_le_mul_meanTailWeight hH k (Nat.succ_pos _) hscale x hx
    · exact mul_nonneg hA (hV _ x)
  let B := fun x => V (fs.length + 1) x * G x
  have hB : MemLp B 2 volume := by
    simpa only [List.length_map, B, G] using hG₂
  have hdom : ∀ᵐ x : Space, ‖U x • F x‖ ≤ A * B x := by
    filter_upwards [hmajor] with x hx
    rw [norm_smul, Real.norm_of_nonneg (bracketTailWeight_nonneg _ _ _)]
    calc
      U x * ‖F x‖ ≤ U x * G x := mul_le_mul_of_nonneg_left hx (bracketTailWeight_nonneg _ _ _)
      _ ≤ (A * V (fs.length + 1) x) * G x :=
        mul_le_mul_of_nonneg_right (hcompare x) ((norm_nonneg _).trans hx)
      _ = A * B x := mul_assoc _ _ _
  have hUm : Measurable U := measurable_bracketTailWeight _ _
  have hm : AEStronglyMeasurable (fun x => U x • F x) volume :=
    hUm.aestronglyMeasurable.smul hF.aestronglyMeasurable
  refine ⟨hF, fourierInv_foldl_complexConvolution hf hfs, (hB.const_mul A).mono' hm hdom, ?_⟩
  calc
    _ ≤ lpNorm (fun x => A * B x) 2 volume := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono (hB.const_mul A).eLpNorm_ne_top (eLpNorm_mono_ae_real hm hdom)
    _ = A * lpNorm B 2 volume := by
      change lpNorm (A • B) 2 volume = _
      simpa only [coe_nnNorm, Real.norm_of_nonneg hA] using
        lpNorm_const_smul A B volume (p := 2)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hA
      have hmass (g : Space → ℂ) (hg : g ∈ f :: fs) :
          lpNorm (absProfile g) 1 volume = lpNorm g 1 volume :=
        lpNorm_norm (hinput g hg).1.aestronglyMeasurable 1
      have hweighted (g : Space → ℂ) (hg : g ∈ f :: fs) :
          lpNorm (fun x => V 1 x * absProfile g x) 2 volume =
            lpNorm (fun x => bracketTailWeight (H ^ (-2 : ℝ)) k x • g x) 2 volume := by
        simpa only [hnorm] using lpNorm_norm (hinput g hg).2.aestronglyMeasurable 2
      simp only [List.length_map] at hGnorm
      change lpNorm B 2 volume ≤ ∑ i : Fin ((f :: fs).map absProfile).length,
        lpNorm (fun x => V 1 x * ((f :: fs).map absProfile)[i] x) 2 volume *
          ((((f :: fs).map absProfile).eraseIdx i).map (fun g => lpNorm g 1 volume)).prod
        at hGnorm
      refine (show lpNorm B 2 volume ≤ _ from hGnorm).trans_eq ?_
      refine Fintype.sum_equiv (finCongr (List.length_map ..)) _ _ ?_
      intro i
      have hi : i.val < (f :: fs).length := by simpa only [List.length_map] using i.isLt
      change lpNorm (fun x => V 1 x * ((f :: fs).map absProfile)[i.val] x) 2 volume *
          ((((f :: fs).map absProfile).eraseIdx i.val).map (fun g => lpNorm g 1 volume)).prod =
        lpNorm (fun x => bracketTailWeight (H ^ (-2 : ℝ)) k x • (f :: fs)[i.val] x) 2 volume *
          (((f :: fs).eraseIdx i.val).map (fun g => lpNorm g 1 volume)).prod
      simp only [List.getElem_map, List.eraseIdx_map, List.map_map, Function.comp_def]
      rw [hweighted ((f :: fs)[i.val]) (List.getElem_mem hi)]
      congr 2
      exact List.map_congr_left fun g hg => hmass g (List.mem_of_mem_eraseIdx hg)

end NLW
