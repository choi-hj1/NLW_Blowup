module

public import NLW.Acoustic.OuterOverlapLayerFlat
public import NLW.Acoustic.SeedTaperMoveGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coefficients of the layer equation where the traces are flat

Section 4.1, (4.9) and Proposition 4.3. On smaller chart disks where the scaled inward velocity, the
outgoing primitive, the charge and the correction of the graphs are flat of every order, the
coefficients of the layer equation on the moving graphs are flat of every order.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

open SeedTaperAtlas

section Slices

variable {ι K K' : Type*} {A : SeedTaperAtlas ι K} {W : SeedTaperWindow K'} {j : K' → K} {F G : K → Lift → ℝ} {a : ℕ}

namespace OuterOverlapSub

theorem radius (h : OuterOverlapSub A W j) : OuterOverlapSubFlat A W j a fun _ q ↦ q.1.1 :=
  h.slow A.good_radius.1 fun _ _ _ _ _ ↦ rfl

/-- The trace at zero of the first variable preserves flat restrictions. -/
theorem zero_slice (h : OuterOverlapSub A W j) (hF : OuterOverlapSubFlat A W j a F) :
    OuterOverlapSubFlat A W j a (seedTaperZero F) :=
  OuterOverlapFlat.congr (hF.sub (h.radius.mul ((hF.dir ((1, 0), 0)).avg 0))) fun k q hq ↦ by
      have h1 := hF.cls.reg.eq_zero_add hq
      change F (j k) ((0, q.1.2), q.2) = _
      change F (j k) q = F (j k) ((0, q.1.2), q.2) + _ at h1
      beta_reduce
      rw [h1]
      exact (add_sub_cancel_right _ _).symm

/-- A family whose product with `ε` is flat of order `a + 1` is flat of order `a`. -/
theorem of_eps_mul (h : OuterOverlapSub A W j) (hF : SeedTaperClass A.toSeedTaperWindow F)
    (hE : OuterOverlapSubFlat A W j (a + 1) fun k q ↦ A.eps (A.base k) * F k q) : OuterOverlapSubFlat A W j a F := by
  refine ⟨h.cls hF, hE.time.congr fun k q hq ↦ ?_⟩
  have h₁ := (A.eps_pos (A.base (j k))).ne'
  have h₂ := seedTaperDir_const_mul (h.cls hF).reg (fun k ↦ A.eps (A.base (j k))) (seedTaperTimeDir A.time) hq
  beta_reduce
  rw [h₂, pow_succ, mul_inv, mul_assoc, inv_mul_cancel_left₀ h₁]

end OuterOverlapSub

end Slices

variable {ι K K₂ : Type*} {S : SeedTaperAtlas ι K} {T : SeedTaperTraces S} {W : SeedTaperWindow K₂} {j : K₂ → K}

/-- On the smaller disks the outgoing primitive, the charge, the scaled inward velocity and the
correction of the graphs near `κ = 1` are flat of every order. -/
structure OuterOverlapTraceFlat (T : SeedTaperTraces S) (W : SeedTaperWindow K₂) (j : K₂ → K) : Prop where
  sub : OuterOverlapSub S W j
  outgoing : ∀ a, OuterOverlapSubFlat S W j a T.outgoing
  charge : ∀ a, OuterOverlapSubFlat S W j a T.charge
  wave : ∀ a, OuterOverlapSubFlat S W j a T.wave
  correction : ∀ a, OuterOverlapSubFlat S W j a T.correction

namespace OuterOverlapTraceFlat

variable (h : OuterOverlapTraceFlat T W j)
include h

theorem gap (a : ℕ) : OuterOverlapSubFlat S W j a T.gap := h.sub.slow T.gap_prop.cls T.gap_prop.slow

omit h in
private theorem mean_slow : SeedTaperSlow S.toSeedTaperWindow T.mean := fun k z hz α β ↦ by
  have h₁ := T.mean_eq k (z, α) ⟨hz, mem_univ _⟩
  have h₂ := T.mean_eq k (z, β) ⟨hz, mem_univ _⟩
  have h₃ : T.gap k (z, α) = T.gap k (z, β) := T.gap_prop.slow k z hz α β
  have h₄ := h₁.symm.trans h₂
  rw [h₃] at h₄
  exact mul_left_cancel₀ (S.eps_pos _).ne' (add_left_cancel h₄)

theorem mean (a : ℕ) : OuterOverlapSubFlat S W j a T.mean := h.sub.slow T.mean_good.1 mean_slow

theorem slope (a : ℕ) : OuterOverlapSubFlat S W j a T.slope := by
  refine h.sub.of_eps_mul T.slope_good.1 (OuterOverlapFlat.congr
    (((h.sub.zero_slice ((h.wave (a + 1)).dir ((1, 0), 0))).add (OuterOverlapSub.const 1)).sub (h.charge (a + 1)))
      fun k q hq ↦ ?_)
  have h₁ := T.slope_eq (j k) q (h.sub.dom hq)
  change _ = seedTaperZero (seedTaperDir ((1, 0), 0) T.wave) (j k) q + 1 - T.charge (j k) q
  rw [h₁]
  ring

theorem outgoingSlope (a : ℕ) : OuterOverlapSubFlat S W j a T.outgoingSlope := by
  refine h.sub.of_eps_mul T.outgoingSlope_good.1 (OuterOverlapFlat.congr
    ((h.sub.zero_slice (((h.outgoing (a + 1)).dir (seedTaperTimeDir S.time)).dir ((1, 0), 0))).sub (h.charge (a + 1)))
      fun k q hq ↦ ?_)
  have h₁ := T.outgoingSlope_eq (j k) q (h.sub.dom hq)
  change _ = seedTaperZero (seedTaperDir ((1, 0), 0) (seedTaperDir (seedTaperTimeDir S.time) T.outgoing)) (j k) q -
    T.charge (j k) q
  rw [h₁]
  ring

theorem curvature (a : ℕ) : OuterOverlapSubFlat S W j a T.curvature := by
  refine h.sub.of_eps_mul T.curvature_good.1 (OuterOverlapFlat.congr
    (((OuterOverlapSub.const (-(1 / 4))).mul ((OuterOverlapSub.const (1 / 2)).mul (OuterOverlapSubFlat.sum
      Finset.univ fun p _ ↦ h.sub.zero_slice (h.sub.rot (h.sub.rot (h.outgoing (a + 1)) p) p)))).sub
        (h.charge (a + 1))) fun k q hq ↦ ?_)
  have h₁ := T.curvature_eq (j k) q (h.sub.dom hq)
  change _ = -(1 / 4) * (1 / 2 * ∑ p, seedTaperZero (S.rot p (S.rot p T.outgoing)) (j k) q) - T.charge (j k) q
  rw [h₁]
  ring

end OuterOverlapTraceFlat

section Layer

variable {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}

local notation "𝔸" => S.layer M hi ε₀ hM hhi hε₀
local notation "𝕂₂" => {k : K₂ // S.eps (S.base (j k)) ≤ ε₀}

/-- The chart of the layer atlas for a disk of the window `W`. -/
@[expose] def outerOverlapLayerChart (S : SeedTaperAtlas ι K) (j : K₂ → K) (ε₀ : ℝ)
    (k : {k : K₂ // S.eps (S.base (j k)) ≤ ε₀}) : {k : K // S.eps (S.base k) ≤ ε₀} := ⟨j k.1, k.2⟩

/-- The disks of the window `W` with the radial intervals of the layer atlas. -/
@[expose] def outerOverlapLayerWindow (S : SeedTaperAtlas ι K) (W : SeedTaperWindow K₂) (j : K₂ → K) (M hi ε₀ : ℝ)
    (hM : 0 < M) (hhi : 0 < hi) (hε₀ : ε₀ < 1) : SeedTaperWindow {k : K₂ // S.eps (S.base (j k)) ≤ ε₀} where
  lo k := (S.layer M hi ε₀ hM hhi hε₀).lo (outerOverlapLayerChart S j ε₀ k)
  hi := hi
  disk k := W.disk k.1
  lo_lt _ := (S.layer M hi ε₀ hM hhi hε₀).lo_lt _
  hi_pos := hhi
  disk_open k := W.disk_open k.1
  disk_convex k := W.disk_convex k.1

local notation "𝕎" => outerOverlapLayerWindow S W j M hi ε₀ hM hhi hε₀
local notation "𝕛" => outerOverlapLayerChart S j ε₀

theorem OuterOverlapSub.layer (h : OuterOverlapSub S W j) : OuterOverlapSub (𝔸) (𝕎) (𝕛) :=
  ⟨fun _ ↦ rfl, rfl, fun k ↦ h.disk k.1⟩

variable (h : OuterOverlapTraceFlat T W j) (hs : T.Small M hi ε₀ hM hhi hε₀) {a : ℕ}
include h

/-- The evaluation of a flat family of the traces on a flat graph in the radial variable. -/
theorem OuterOverlapTraceFlat.evalAt {F : K → Lift → ℝ} (hF : OuterOverlapSubFlat S W j a F)
    {ξ : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ} (hξ : OuterOverlapSubFlat (𝔸) (𝕎) (𝕛) a ξ)
    (hm : ∀ k, ∀ q ∈ (𝔸).dom k, ξ k q ∈ Ioo (S.lo k.1) S.hi) :
    OuterOverlapSubFlat (𝔸) (𝕎) (𝕛) a (S.evalAt F ξ) :=
  OuterOverlapFlat.comp (i := Subtype.val) (c := -2) (e₂ := fun k ↦ S.eps (S.base (j k)))
    (fun _ ↦ by rw [h.sub.lo, T.lo_eq]) hF hξ fun k q hq ↦ by
      have h₁ := hm (outerOverlapLayerChart S j ε₀ k) q (h.sub.layer.dom hq)
      refine ⟨⟨?_, hq.1.2⟩, mem_univ _⟩
      rw [h.sub.lo, h.sub.hi]
      exact h₁

theorem OuterOverlapTraceFlat.traceAt {F : K → Lift → ℝ} (hF : OuterOverlapSubFlat S W j a F) :
    OuterOverlapSubFlat (𝔸) (𝕎) (𝕛) a (S.traceAt ε₀ F) :=
  h.evalAt hF (OuterOverlapSub.const 0) fun k _ _ ↦ by
    rw [T.lo_eq]
    exact ⟨by norm_num, S.hi_pos⟩

include hs

theorem OuterOverlapTraceFlat.outAt {F : K → Lift → ℝ} (hF : OuterOverlapSubFlat S W j a F) :
    OuterOverlapSubFlat (𝔸) (𝕎) (𝕛) a (S.evalAt F (SeedTaperTraces.outArg S)) :=
  h.evalAt hF (OuterOverlapSubFlat.neg (OuterOverlapSub.eps_same h.sub.layer.radius)) hs.outArg_mem

theorem OuterOverlapTraceFlat.rise : OuterOverlapSubFlat (𝔸) (𝕎) (𝕛) a (T.rise ε₀) :=
  ((h.sub.layer.radius.neg.add (h.outAt hs (h.outgoing a))).add (OuterOverlapSub.const T.shift)).add
    (OuterOverlapSub.eps_same (h.traceAt (h.correction a)))

theorem OuterOverlapTraceFlat.inAt {F : K → Lift → ℝ} (hF : OuterOverlapSubFlat S W j a F) :
    OuterOverlapSubFlat (𝔸) (𝕎) (𝕛) a (S.evalAt F (T.inArg ε₀)) :=
  h.evalAt hF (OuterOverlapSub.eps_same (h.rise hs)) hs.inArg_mem

private theorem OuterOverlapTraceFlat.rotRest (p : Plane) :
    OuterOverlapSubFlat (𝔸) (𝕎) (𝕛) a (SeedTaperTraces.rotRest T ε₀ p) :=
  (h.sub.layer.radius.neg.mul (h.outAt hs (((h.sub.rot (h.outgoing a) p).dir ((1, 0), 0)).avg 0))).add
    (h.traceAt (h.sub.rot (h.correction a) p))

private theorem OuterOverlapTraceFlat.rotRotRest (p : Plane) :
    OuterOverlapSubFlat (𝔸) (𝕎) (𝕛) a (SeedTaperTraces.rotRotRest T ε₀ p) :=
  (h.sub.layer.radius.neg.mul (h.outAt hs (((h.sub.rot (h.sub.rot (h.outgoing a) p) p).dir ((1, 0), 0)).avg 0))).add
    (h.traceAt (h.sub.rot (h.sub.rot (h.correction a) p) p))

private theorem OuterOverlapTraceFlat.velocity_inv : OuterOverlapSubFlat (𝔸) (𝕎) (𝕛) a fun k q ↦
    (1 + S.eps (S.base k.1) * SeedTaperTraces.moveVelocity T ε₀ k q)⁻¹ := by
  have h₁ : OuterOverlapSubFlat (𝔸) (𝕎) (𝕛) a fun k q ↦
      1 + S.eps (S.base k.1) * SeedTaperTraces.moveVelocity T ε₀ k q :=
    (OuterOverlapSub.const 1).add (OuterOverlapSub.eps_same (h.inAt hs (h.wave a)))
  have h₂ (k : {k : K₂ // S.eps (S.base (j k)) ≤ ε₀}) (q : Lift) (hq : q ∈ (𝕎).dom k) :=
    hs.velocity_le (outerOverlapLayerChart S j ε₀ k) q (h.sub.layer.dom hq)
  exact OuterOverlapFlat.inv h₁ (h₁.cls.inv one_half_pos h₂) fun k q hq ↦ (one_half_pos.trans_le (h₂ k q hq)).ne'

private theorem OuterOverlapTraceFlat.tilt : OuterOverlapSubFlat (𝔸) (𝕎) (𝕛) a (SeedTaperTraces.moveTilt T ε₀) := by
  have hr : OuterOverlapSubFlat (𝔸) (𝕎) (𝕛) a fun _ q ↦ q.1.1 := h.sub.layer.radius
  have hR := h.rise hs (a := a)
  have hQ := h.inAt hs (((h.wave a).dir ((1, 0), 0)).avg 0)
  have hv := h.inAt hs (h.wave a)
  have h₁ := (hr.mul (h.traceAt (h.outgoingSlope a))).sub ((hr.pow 2).mul (h.outAt hs
    (((((h.outgoing a).dir (seedTaperTimeDir S.time)).dir ((1, 0), 0)).avg 0).dir ((1, 0), 0) |>.avg 0)))
  have h₂ := hR.mul (h.traceAt (h.slope a))
  have h₃ := (hR.pow 2).mul (h.inAt hs (((((h.wave a).dir ((1, 0), 0)).avg 0).dir ((1, 0), 0)).avg 0))
  have h₄ := (h.traceAt (h.charge a)).mul ((h.traceAt (h.correction a)).sub
    (hr.mul (h.outAt hs (((h.outgoing a).dir ((1, 0), 0)).avg 0))))
  have h₅ := (((OuterOverlapSub.const 2).mul (h.traceAt (h.wave a))).mul (hR.mul hQ)).add
    (OuterOverlapSub.eps_same ((hR.mul hQ).pow 2))
  have h₆ := (hv.pow 3).mul (h.velocity_inv hs (a := a))
  have h₇ : OuterOverlapSubFlat (𝔸) (𝕎) (𝕛) a fun k q ↦ 1 / 4 * (1 / 2 * ∑ p,
      (2 * S.traceAt ε₀ (S.rot p T.outgoing) k q * SeedTaperTraces.rotRest T ε₀ p k q +
        S.eps (S.base k.1) * SeedTaperTraces.rotRest T ε₀ p k q ^ 2)) :=
    (OuterOverlapSub.const (1 / 4)).mul ((OuterOverlapSub.const (1 / 2)).mul (OuterOverlapSubFlat.sum _ fun p _ ↦
      (((OuterOverlapSub.const 2).mul (h.traceAt (h.sub.rot (h.outgoing a) p))).mul (h.rotRest hs p)).add
        (OuterOverlapSub.eps_same ((h.rotRest hs p).pow 2))))
  exact (h.traceAt (h.mean a)).sub (((((h₁.add h₂).add h₃).add h₄).sub h₅).add h₆ |>.add h₇)

/-- Section 4.1, (4.9): the coefficients of the layer equation on the moving graphs are flat of
every order over the smaller disks where the traces are flat of every order. -/
theorem OuterOverlapTraceFlat.coeff : OuterOverlapCoeffFlat hs.coeff (𝕎) (𝕛) where
  charge a := h.traceAt (h.charge a)
  speed a := h.outAt hs ((h.outgoing a).dir ((1, 0), 0))
  velocity a := h.inAt hs (h.wave a)
  slope a := (h.traceAt (h.slope a)).add ((h.rise hs).mul
    (h.inAt hs ((((h.wave a).dir ((1, 0), 0)).dir ((1, 0), 0)).avg 0)))
  tilt _ := h.tilt hs
  curvature a := (h.traceAt (h.curvature a)).sub ((OuterOverlapSub.const (1 / 4)).mul
    ((OuterOverlapSub.const (1 / 2)).mul (OuterOverlapSubFlat.sum _ fun p _ ↦ h.rotRotRest hs p)))
  transport p _ := h.sub.layer.rot (h.rise hs) p

end Layer

end NLW
