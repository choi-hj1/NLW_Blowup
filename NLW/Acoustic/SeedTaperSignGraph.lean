module

public import NLW.Acoustic.SeedTaperGraphMean
public import NLW.Acoustic.SeedTaperMoveGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The leading terms of the mean residual

Section 3.4, proof of Lemma 3.10. In the angular mean of the model residual on the moving graphs,
the coefficients are replaced by their traces at `κ = 1`, with an error of `ε³` times a function of
the class. The hypotheses are the regularity of the trace of the potential on the graphs and that
the outgoing primitive has angular mean zero at `κ = 1`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

namespace SeedTaperAtlas

namespace EqMod

variable {ι K : Type*} {A : SeedTaperAtlas ι K} {m : ℕ} {F G F' G' : K → Lift → ℝ}

theorem of_good_mul {E : K → Lift → ℝ} (hE : A.Good E)
    (h : ∀ k, ∀ q ∈ A.dom k, F k q = G k q + A.eps (A.base k) * E k q) : A.EqMod 1 F G :=
  ⟨E, hE, fun k q hq ↦ by rw [pow_one]; exact h k q hq⟩

theorem mul (h : A.EqMod m F G) (h' : A.EqMod m F' G') (hF' : A.Good F') (hG : A.Good G) :
    A.EqMod m (fun k q ↦ F k q * F' k q) (fun k q ↦ G k q * G' k q) := by
  obtain ⟨E, hE, he⟩ := h
  obtain ⟨E', hE', he'⟩ := h'
  refine ⟨_, (hE.mul hF').add (hG.mul hE'), fun k q hq ↦ ?_⟩
  have h1 := he k q hq
  have h2 := he' k q hq
  beta_reduce
  rw [h1]
  linear_combination G k q * h2

theorem sum {B : Type*} (s : Finset B) {F G : B → K → Lift → ℝ}
    (h : ∀ b ∈ s, A.EqMod m (F b) (G b)) :
    A.EqMod m (fun k q ↦ ∑ b ∈ s, F b k q) (fun k q ↦ ∑ b ∈ s, G b k q) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact of_eq fun _ _ _ ↦ rfl
  | insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (h b (Finset.mem_insert_self b s)).add
      (ih fun c hc ↦ h c (Finset.mem_insert_of_mem hc))

/-- The angular mean preserves congruences. -/
theorem mean (h : A.EqMod m F G) (hG : SeedTaperReg A.toSeedTaperWindow G) :
    A.EqMod m (seedTaperMean F) (seedTaperMean G) := by
  obtain ⟨E, hE, he⟩ := h
  refine ⟨_, hE.mean, fun k q hq ↦ ?_⟩
  have hc : SeedTaperReg A.toSeedTaperWindow fun (k : K) (_ : Lift) ↦ A.eps (A.base k) ^ m :=
    ⟨fun _ ↦ contDiffOn_const, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩
  rw [seedTaperMean_congr he hq, seedTaperMean_add hG (hc.mul hE.reg) hq,
    seedTaperMean_const_mul (fun k ↦ A.eps (A.base k) ^ m) E]

/-- The slow rotations preserve congruences between functions without angular
dependence. -/
theorem slowRot (h : A.EqMod m F G) (hF : SeedTaperSlow A.toSeedTaperWindow F)
    (hG : SeedTaperSlow A.toSeedTaperWindow G) (hGr : SeedTaperReg A.toSeedTaperWindow G)
    (a : Plane) : A.EqMod m (A.slowRot a F) (A.slowRot a G) := by
  obtain ⟨E, hE, he⟩ := h
  have hs : SeedTaperSlow A.toSeedTaperWindow E := fun k z hz α β ↦ by
    have h1 := he k (z, α) ⟨hz, mem_univ _⟩
    have h2 := he k (z, β) ⟨hz, mem_univ _⟩
    rw [hF k z hz α β, hG k z hz α β] at h1
    exact mul_left_cancel₀ (pow_pos (A.eps_pos (A.base k)) m).ne'
      (by linarith only [h1, h2])
  have hc : SeedTaperReg A.toSeedTaperWindow fun (k : K) (_ : Lift) ↦ A.eps (A.base k) ^ m :=
    ⟨fun _ ↦ contDiffOn_const, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩
  refine ⟨_, hE.slowRot hs a, fun k q hq ↦ ?_⟩
  rw [slowRot_congr he a hq, slowRot_eq, seedTaperDir_add hGr (hc.mul hE.reg) _ hq,
    seedTaperDir_const_mul hE.reg (fun k ↦ A.eps (A.base k) ^ m) _ hq, ← slowRot_eq, ← slowRot_eq]

end EqMod

end SeedTaperAtlas

namespace SeedTaperTraces

variable {ι K : Type*} {S : SeedTaperAtlas ι K} {T : SeedTaperTraces S} {M hi ε₀ : ℝ} {hM : 0 < M}
  {hhi : 0 < hi} {hε₀ : ε₀ < 1}

local notation "𝔸" => SeedTaperAtlas.layer S M hi ε₀ hM hhi hε₀
local notation "𝕂" => {k // S.eps (S.base k) ≤ ε₀}

private theorem trace_good (T : SeedTaperTraces S) {F : K → Lift → ℝ} (hF : S.Good F) :
    (𝔸).Good (S.traceAt ε₀ F) := hF.traceAt T.lo_eq

/-- The cubic density of the leading traces. -/
@[expose] def cubic (T : SeedTaperTraces S) (ε₀ : ℝ) (k : {k // S.eps (S.base k) ≤ ε₀})
    (q : Lift) : ℝ :=
  (S.traceAt ε₀ T.outgoing k q +
      1 / 4 * (1 / 2 * ∑ a, S.traceAt ε₀ (S.rot a T.outgoing) k q ^ 2) -
        S.traceAt ε₀ (seedTaperDir (seedTaperTimeDir S.time) T.outgoing) k q ^ 2) *
    S.traceAt ε₀ T.charge k q

variable (h : T.Small M hi ε₀ hM hhi hε₀)
include h

/-- The graph up to `ε`. -/
private theorem rise_mod : (𝔸).EqMod 1 (T.rise ε₀) fun k q ↦
    -q.1.1 + S.traceAt ε₀ T.outgoing k q + T.shift := by
  refine SeedTaperAtlas.EqMod.of_good_mul (E := fun k q ↦ -q.1.1 * S.evalAt (seedTaperAvg 0
    (seedTaperDir ((1, 0), 0) T.outgoing)) (outArg S) k q + S.traceAt ε₀ T.correction k q)
      (((𝔸).good_radius.neg.mul (h.out_good (T.outgoing_good.dirR.avg 0))).add
        (trace_good T T.correction_good)) fun k q hq ↦ ?_
  rw [rise, SeedTaperAtlas.evalAt_eq_add T.outgoing_good h.outArg_mem hq, outArg]
  change _ = _ + S.eps (S.base k.1) * _
  ring

private theorem transport_mod (a : Plane) : (𝔸).EqMod 1 (h.coeff.transport a)
    (S.traceAt ε₀ (S.rot a T.outgoing)) := by
  refine SeedTaperAtlas.EqMod.of_good_mul (h.rotRest_good a) fun k q hq ↦ ?_
  change (𝔸).rot a (T.rise ε₀) k q = _
  rw [h.rot_rise a hq, SeedTaperAtlas.evalAt_eq_add (T.outgoing_good.rot a) h.outArg_mem hq]
  simp only [rotRest, outArg]
  change _ = _ + S.eps (S.base k.1) * _
  ring

private theorem motion_mod : (𝔸).EqMod 1 h.graph.motion
    (S.traceAt ε₀ (seedTaperDir (seedTaperTimeDir S.time) T.outgoing)) := by
  refine SeedTaperAtlas.EqMod.of_good_mul (E := fun k q ↦ -q.1.1 * S.evalAt (seedTaperAvg 0
    (seedTaperDir ((1, 0), 0) (seedTaperDir (seedTaperTimeDir S.time) T.outgoing))) (outArg S) k q +
      S.traceAt ε₀ (seedTaperDir (seedTaperTimeDir S.time) T.correction) k q)
      (((𝔸).good_radius.neg.mul (h.out_good (T.outgoing_good.dirT.dirR.avg 0))).add
        (trace_good T T.correction_good.dirT)) fun k q hq ↦ ?_
  change seedTaperDir (seedTaperTimeDir S.time) (T.rise ε₀) k q = _
  have h1 : seedTaperDir (seedTaperTimeDir S.time) (outArg S) k q = 0 :=
    SeedTaperSlow.dir_fast (W := (𝔸).toSeedTaperWindow) (fun k z _ α β ↦ rfl) outArg_good.reg _ hq
  rw [h.dir_rise hq, SeedTaperAtlas.dir_traceAt T.lo_eq T.correction_good hq,
    SeedTaperAtlas.dir_evalAt_of_eq_zero T.outgoing_good outArg_good h.outArg_mem hq _ h1]
  have h2 := SeedTaperAtlas.evalAt_eq_add T.outgoing_good.dirT h.outArg_mem hq
  change -(0 : ℝ) + S.evalAt (seedTaperDir (seedTaperTimeDir S.time) T.outgoing) (outArg S) k q +
    S.eps (S.base k.1) * S.traceAt ε₀ (seedTaperDir (seedTaperTimeDir S.time) T.correction) k q =
      _ + S.eps (S.base k.1) * _
  rw [h2, outArg]
  ring

private theorem fullCharge_mod : (𝔸).EqMod 1 h.coeff.fullCharge (S.traceAt ε₀ T.charge) :=
  SeedTaperAtlas.EqMod.of_good_mul h.coeff.curvature_good fun _ _ _ ↦ rfl

/-- The mean of the residual on the moving graphs in terms of the traces at
`κ = 1`. The hypotheses are the regularity of the trace of the potential on the
graphs and that the outgoing primitive has angular mean zero at `κ = 1`. -/
theorem Small.exists_mean_model (ht : SeedTaperReg (𝔸).toSeedTaperWindow h.graph.inwardTrace)
    (hmean : ∀ k, ∀ q ∈ S.dom k, seedTaperMean (seedTaperZero T.outgoing) k q = 0) :
    ∃ E, SeedTaperClass (𝔸).toSeedTaperWindow E ∧ ∀ (L : {i // S.eps i ≤ ε₀} → ℝ) k,
      ∀ q ∈ (𝔸).dom k,
      seedTaperMean (fun k q ↦ (𝔸).model L h.graph.inward k (h.graph.map k q)) k q =
        1 / 2 * (1 / 2 * ∑ a, (𝔸).slowRot a ((𝔸).slowRot a
          (seedTaperMean h.graph.inwardTrace)) k q) + 2 * L ((𝔸).base k) +
        S.eps (S.base k.1) ^ 2 * (S.traceAt ε₀ T.gap k q -
          1 / 4 * (1 / 2 * ∑ a, (𝔸).slowRot a (seedTaperMean fun k q ↦
            S.traceAt ε₀ (seedTaperDir (seedTaperTimeDir S.time) T.outgoing) k q *
              S.traceAt ε₀ (S.rot a T.outgoing) k q) k q) +
          seedTaperMean (T.cubic ε₀) k q) + S.eps (S.base k.1) ^ 3 * E k q := by
  have hV : ∀ k, ∀ q ∈ (𝔸).dom k, 1 / 2 ≤ 1 + (𝔸).eps ((𝔸).base k) * h.coeff.velocity k q :=
    h.velocity_le
  obtain ⟨E₀, hE₀, hmain⟩ := h.graph.exists_mean_model ht hV
  have hc := SeedTaperAtlas.Good.const (𝔸)
  have hQ : (𝔸).Good (S.traceAt ε₀ T.outgoing) := trace_good T T.outgoing_good
  have hD : (𝔸).Good (S.traceAt ε₀ (seedTaperDir (seedTaperTimeDir S.time) T.outgoing)) :=
    trace_good T T.outgoing_good.dirT
  have hR (a : Plane) : (𝔸).Good (S.traceAt ε₀ (S.rot a T.outgoing)) :=
    trace_good T (T.outgoing_good.rot a)
  have hZ : (𝔸).Good (S.traceAt ε₀ T.charge) := trace_good T T.charge_good
  have hsq {F : 𝕂 → Lift → ℝ} (hF : (𝔸).Good F) : (𝔸).Good fun k q ↦ F k q ^ 2 :=
    (hF.mul hF).congr fun _ _ _ ↦ sq _
  have hsqm {F G : 𝕂 → Lift → ℝ} (hF : (𝔸).Good F) (hG : (𝔸).Good G) (hm : (𝔸).EqMod 1 F G) :
      (𝔸).EqMod 1 (fun k q ↦ F k q ^ 2) (fun k q ↦ G k q ^ 2) :=
    (hm.mul hm hF hG).congr (fun _ _ _ ↦ sq _) fun _ _ _ ↦ sq _
  have hslow {F : 𝕂 → Lift → ℝ} : SeedTaperSlow (𝔸).toSeedTaperWindow (seedTaperMean F) :=
    seedTaperMean_slow F
  -- The flux.
  have e₁ : (𝔸).EqMod 1 (fun k q ↦ 1 / 2 * ∑ a, (𝔸).slowRot a (seedTaperMean (h.graph.flux a)) k q)
      fun k q ↦ 1 / 2 * ∑ a, (𝔸).slowRot a (seedTaperMean fun k q ↦
        S.traceAt ε₀ (seedTaperDir (seedTaperTimeDir S.time) T.outgoing) k q *
          S.traceAt ε₀ (S.rot a T.outgoing) k q) k q := by
    refine (SeedTaperAtlas.EqMod.sum Finset.univ fun a _ ↦ ?_).mul_left (hc (1 / 2))
    have h1 : (𝔸).EqMod 1 (h.graph.flux a) fun k q ↦
        S.traceAt ε₀ (seedTaperDir (seedTaperTimeDir S.time) T.outgoing) k q *
          S.traceAt ε₀ (S.rot a T.outgoing) k q :=
      (motion_mod h).mul (transport_mod h a) (h.coeff.transport_good a) hD
    exact (h1.mean (hD.mul (hR a)).reg).slowRot hslow hslow (hD.mul (hR a)).mean.reg a
  -- The mean of the graph.
  have e₂ : (𝔸).EqMod 1 (fun k q ↦ 1 / 2 * ∑ a, (𝔸).slowRot a ((𝔸).slowRot a
      (seedTaperMean (T.rise ε₀))) k q) fun _ _ ↦ 0 := by
    have h1 : (𝔸).EqMod 1 (seedTaperMean (T.rise ε₀)) fun _ q ↦ -q.1.1 + T.shift := by
      have hr : (𝔸).Good fun k q ↦ -q.1.1 + S.traceAt ε₀ T.outgoing k q + T.shift :=
        ((𝔸).good_radius.neg.add hQ).add (hc T.shift)
      refine ((rise_mod h).mean hr.reg).congr (fun _ _ _ ↦ rfl) fun k q hq ↦ ?_
      have h2 := seedTaperMean_add (W := (𝔸).toSeedTaperWindow)
        ((𝔸).good_radius.neg.add hQ).reg (hc T.shift).reg hq
      have h3 := seedTaperMean_add (W := (𝔸).toSeedTaperWindow) (𝔸).good_radius.neg.reg hQ.reg hq
      have h4 : seedTaperMean (S.traceAt ε₀ T.outgoing) k q = 0 :=
        hmean k.1 ((0, q.1.2), q.2) (trace_mem_dom T hq)
      have h5 : seedTaperMean (fun (_ : 𝕂) (_ : Lift) ↦ T.shift) k q = T.shift :=
        angularMean_const _
      have h6 : seedTaperMean (fun (_ : 𝕂) (q : Lift) ↦ -q.1.1) k q = -q.1.1 :=
        angularMean_const (-q.1.1)
      rw [h2, h3, h4, h5, h6, add_zero]
    have hs₀ : SeedTaperSlow (𝔸).toSeedTaperWindow fun (_ : 𝕂) (q : Lift) ↦ -q.1.1 + T.shift :=
      fun _ _ _ _ _ ↦ rfl
    have hr₀ : (𝔸).Good fun (_ : 𝕂) (q : Lift) ↦ -q.1.1 + T.shift :=
      (𝔸).good_radius.neg.add (hc T.shift)
    have h7 (a : Plane) : (𝔸).EqMod 1 ((𝔸).slowRot a (seedTaperMean (T.rise ε₀))) fun _ _ ↦ 0 := by
      refine (h1.slowRot hslow hs₀ hr₀.reg a).congr (fun _ _ _ ↦ rfl) fun k q hq ↦ ?_
      rw [SeedTaperAtlas.slowRot_eq]
      let ℓ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))
      have h8 := DFunLike.congr_fun (((ℓ.hasFDerivAt (x := q)).neg).add_const T.shift).fderiv
        ((0, (𝔸).frame a k q), 0)
      exact (h8.trans neg_zero).symm
    have hsr (a : Plane) : SeedTaperSlow (𝔸).toSeedTaperWindow
        ((𝔸).slowRot a (seedTaperMean (T.rise ε₀))) := by
      intro k z hz α β
      have key : (𝔸).slowRot a (seedTaperMean (T.rise ε₀)) k (z, α) =
          (𝔸).slowRot a (seedTaperMean (T.rise ε₀)) k (z, β) := by
        have h9 := seedTaperMean_mean (T.rise ε₀)
        have h10 := SeedTaperAtlas.mean_slowRot (A := (𝔸)) h.rise_good.mean.reg a
          (q := (z, α)) ⟨hz, mem_univ _⟩
        have h11 := SeedTaperAtlas.mean_slowRot (A := (𝔸)) h.rise_good.mean.reg a
          (q := (z, β)) ⟨hz, mem_univ _⟩
        have h12 : seedTaperMean (seedTaperMean (T.rise ε₀)) = seedTaperMean (T.rise ε₀) :=
          funext fun k ↦ funext fun q ↦ h9 k q
        rw [h12] at h10 h11
        exact h10.symm.trans h11
      exact key
    have h13 := (SeedTaperAtlas.EqMod.sum Finset.univ fun a _ ↦ (h7 a).slowRot (hsr a)
      (fun _ _ _ _ _ ↦ rfl) (hc 0).reg a).mul_left (hc (1 / 2))
    refine h13.congr (fun _ _ _ ↦ rfl) fun k q hq ↦ ?_
    have h14 (a : Plane) : (𝔸).slowRot a (fun (_ : 𝕂) (_ : Lift) ↦ (0 : ℝ)) k q = 0 := by
      rw [SeedTaperAtlas.slowRot_eq]
      exact seedTaperDir_const (fun _ ↦ 0) _ k q
    simp only [h14, Finset.sum_const_zero, mul_zero]
  -- The cubic mean.
  have e₃ : (𝔸).EqMod 1 (seedTaperMean fun k q ↦ h.graph.lag k q * h.coeff.fullCharge k q)
      (seedTaperMean (T.cubic ε₀)) := by
    let B : 𝕂 → Lift → ℝ := fun k q ↦ S.traceAt ε₀ T.outgoing k q +
      1 / 4 * (1 / 2 * ∑ a, S.traceAt ε₀ (S.rot a T.outgoing) k q ^ 2) -
        S.traceAt ε₀ (seedTaperDir (seedTaperTimeDir S.time) T.outgoing) k q ^ 2
    let c : 𝕂 → Lift → ℝ := fun k q ↦ -q.1.1 + T.shift + S.traceAt ε₀ T.gap k q
    have hN : (𝔸).Good fun k q ↦ 1 / 4 * (1 / 2 * ∑ a, S.traceAt ε₀ (S.rot a T.outgoing) k q ^ 2) :=
      (hc (1 / 4)).mul ((hc (1 / 2)).mul (SeedTaperAtlas.Good.sum _ fun a _ ↦ hsq (hR a)))
    have hB : (𝔸).Good B := (hQ.add hN).sub (hsq hD)
    have hgap : (𝔸).Good (S.traceAt ε₀ T.gap) := trace_good T ⟨T.gap_prop.cls, T.gap_global⟩
    have hcg : (𝔸).Good c := ((𝔸).good_radius.neg.add (hc T.shift)).add hgap
    have hvm : (𝔸).EqMod 1 h.coeff.velocity
        (S.traceAt ε₀ (seedTaperDir (seedTaperTimeDir S.time) T.outgoing)) :=
      (SeedTaperAtlas.EqMod.of_good_mul (SeedTaperGraph.lag_good (g := h.graph) hV).neg
        fun k q hq ↦ by
          rw [SeedTaperGraph.velocity_eq_motion (g := h.graph) hV hq]
          ring).trans (motion_mod h)
    have hinv : (𝔸).EqMod 1 (fun k q ↦ (1 + (𝔸).eps ((𝔸).base k) * h.coeff.velocity k q)⁻¹)
        fun _ _ ↦ 1 := by
      have hi := ((hc 1).add ((SeedTaperAtlas.Good.eps (𝔸)).mul h.coeff.velocity_good)).inv
        (by norm_num : (0 : ℝ) < 1 / 2) hV
      refine SeedTaperAtlas.EqMod.of_good_mul (h.coeff.velocity_good.mul hi).neg fun k q hq ↦ ?_
      have h1 : 1 + (𝔸).eps ((𝔸).base k) * h.coeff.velocity k q ≠ 0 :=
        ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hV k q hq)).ne'
      have h2 := mul_inv_cancel₀ h1
      linear_combination h2
    have hig : (𝔸).Good fun k q ↦ (1 + (𝔸).eps ((𝔸).base k) * h.coeff.velocity k q)⁻¹ :=
      ((hc 1).add ((SeedTaperAtlas.Good.eps (𝔸)).mul h.coeff.velocity_good)).inv
        (by norm_num : (0 : ℝ) < 1 / 2) hV
    have hlag : (𝔸).EqMod 1 h.graph.lag fun k q ↦ B k q + c k q := by
      have h1 := (SeedTaperAtlas.EqMod.sum Finset.univ fun a _ ↦ hsqm (h.coeff.transport_good a)
        (hR a) (transport_mod h a)).mul_left (hc (1 / 2))
      have h2 := (hsqm h.coeff.velocity_good hD hvm).mul hinv hig (hsq hD)
      have h3 : (𝔸).EqMod 1 (fun k q ↦ h.coeff.gap k q +
          (𝔸).eps ((𝔸).base k) * h.coeff.tilt k q) (S.traceAt ε₀ T.gap) :=
        SeedTaperAtlas.EqMod.of_good_mul h.coeff.tilt_good fun _ _ _ ↦ rfl
      have h4 := (((rise_mod h).add (h1.mul_left (hc (1 / 4)))).add
        (h2.mul_left (hc (-1)))).add h3
      refine h4.congr (fun k q _ ↦ ?_) fun k q _ ↦ ?_
      · change h.graph.rise k q + _ - _ + _ = h.graph.rise k q + _ + _ + _
        ring
      · simp only [B, c]
        ring
    have h5 := (hlag.mul (fullCharge_mod h) SeedTaperGraph.fullCharge_good (hB.add hcg)).mean
      ((hB.add hcg).mul hZ).reg
    refine h5.congr (fun _ _ _ ↦ rfl) fun k q hq ↦ ?_
    have hcs : SeedTaperSlow (𝔸).toSeedTaperWindow c := by
      intro k z hz α β
      have h6 := (SeedTaperAtlas.traceAt_gap (M := M) (hi := hi) (hM := hM) (hhi := hhi)
        (hε₀ := hε₀) T.lo_eq T.gap_prop T.gap_global).indep k (z, α) ⟨hz, mem_univ _⟩ (z, β)
          ⟨hz, mem_univ _⟩ rfl
      simp only [c, h6]
    have h7 : seedTaperMean (fun k q ↦ (B k q + c k q) * S.traceAt ε₀ T.charge k q) k q =
        seedTaperMean (fun k q ↦ B k q * S.traceAt ε₀ T.charge k q +
          c k q * S.traceAt ε₀ T.charge k q) k q :=
      seedTaperMean_congr (W := (𝔸).toSeedTaperWindow) (fun k q _ ↦ add_mul _ _ _) hq
    have h8 : seedTaperMean (S.traceAt ε₀ T.charge) k q = 0 := h.coeff.charge_mean k q hq
    rw [h7, seedTaperMean_add (hB.mul hZ).reg (hcg.mul hZ).reg hq,
      seedTaperMean_slow_mul hcs _ hq, h8, mul_zero, add_zero]
    rfl
  obtain ⟨E₁, hE₁, h₁⟩ := e₁
  obtain ⟨E₂, hE₂, h₂⟩ := e₂
  obtain ⟨E₃, hE₃, h₃⟩ := e₃
  refine ⟨_, (((hc (-(1 / 4))).mul hE₁).1.add ((hE₃.1.add ((hc (-(1 / 4))).mul hE₂).1))).add hE₀,
    fun L k q hq ↦ ?_⟩
  have h4 := hmain L k q hq
  have h5 := h₁ k q hq
  have h6 := h₂ k q hq
  have h7 := h₃ k q hq
  beta_reduce at h5 h6
  change _ = _ + _ + S.eps (S.base k.1) ^ 2 * (S.traceAt ε₀ T.gap k q -
    1 / 4 * (1 / 2 * ∑ a, (𝔸).slowRot a (seedTaperMean (h.graph.flux a)) k q) +
      seedTaperMean (fun k q ↦ h.graph.lag k q * h.coeff.fullCharge k q) k q -
        1 / 4 * (1 / 2 * ∑ a, (𝔸).slowRot a ((𝔸).slowRot a
          (seedTaperMean (T.rise ε₀))) k q)) + S.eps (S.base k.1) ^ 3 * E₀ k q at h4
  rw [h4, h5, h6, h7]
  change _ + S.eps (S.base k.1) ^ 2 * (_ - 1 / 4 * (_ + S.eps (S.base k.1) ^ 1 * _) +
    (_ + S.eps (S.base k.1) ^ 1 * _) - 1 / 4 * (0 + S.eps (S.base k.1) ^ 1 * _)) + _ = _
  ring

end SeedTaperTraces

end NLW
