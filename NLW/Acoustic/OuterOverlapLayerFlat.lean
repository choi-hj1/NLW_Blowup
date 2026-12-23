module

public import NLW.Acoustic.OuterOverlapSub
public import NLW.Acoustic.SeedTaperLayer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The layer depends on the angles only at high order where its coefficients do

Proposition 4.3(iv). In the layer equation for `u = R̂₀ (1 + ε w)` the unknown `w` occurs, apart
from its time derivative, with the factor `ε`. So on smaller chart disks where the coefficients of
the equation are flat of every order, the time derivative of `w` gains one power of `ε` over `w`.
Since the time derivative is injective on functions of mean zero, `w` is flat of the order of the
residual.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

variable {ι K K' : Type*} {A : SeedTaperAtlas ι K} {W : SeedTaperWindow K'} {j : K' → K}

/-- The coefficients of the layer equation which may depend on the angles have restrictions to the
smaller disks which are flat of every order. The coefficients `gap`, `root`, `rate` and `drift` do not
depend on the angles. -/
structure OuterOverlapCoeffFlat (C : SeedTaperCoeff A) (W : SeedTaperWindow K') (j : K' → K) : Prop where
  charge : ∀ a, OuterOverlapSubFlat A W j a C.charge
  speed : ∀ a, OuterOverlapSubFlat A W j a C.speed
  velocity : ∀ a, OuterOverlapSubFlat A W j a C.velocity
  slope : ∀ a, OuterOverlapSubFlat A W j a C.slope
  tilt : ∀ a, OuterOverlapSubFlat A W j a C.tilt
  curvature : ∀ a, OuterOverlapSubFlat A W j a C.curvature
  transport : ∀ p a, OuterOverlapSubFlat A W j a (C.transport p)

namespace OuterOverlapSub

theorem eps_mem (A : SeedTaperAtlas ι K) (j : K' → K) (k : K') : A.eps (A.base (j k)) ∈ Ioc (0 : ℝ) 1 :=
  ⟨A.eps_pos _, A.eps_le_one _⟩

variable {C : SeedTaperCoeff A} {F w : K → Lift → ℝ} {a : ℕ}

/-- Multiplication by `ε` raises the order by one. -/
theorem eps (hF : OuterOverlapSubFlat A W j a F) :
    OuterOverlapSubFlat A W j (a + 1) fun k q ↦ A.eps (A.base k) * F k q :=
  OuterOverlapFlat.eps_mul (eps_mem A j) hF

theorem eps_same (hF : OuterOverlapSubFlat A W j a F) :
    OuterOverlapSubFlat A W j a fun k q ↦ A.eps (A.base k) * F k q :=
  OuterOverlapFlat.mono (eps_mem A j) (eps hF) (Nat.le_succ a)

theorem const (c : ℝ) : OuterOverlapSubFlat A W j a fun _ _ ↦ c :=
  OuterOverlapFlat.const (c := fun _ ↦ c) (C := |c|) fun _ ↦ le_rfl

theorem one (hF : OuterOverlapSubFlat A W j a F) : OuterOverlapSubFlat A W j (a + 1) (A.one F) :=
  (OuterOverlapFlat.add (const 1) (eps hF)).congr fun _ _ _ ↦ rfl

variable (h : OuterOverlapSub A W j)
include h

theorem root : OuterOverlapSubFlat A W j a C.root := h.slow C.gap_prop.root_class C.gap_prop.slow_root

theorem rate : OuterOverlapSubFlat A W j a C.rate := h.slow C.gap_prop.rate_class C.gap_prop.slow_rate

theorem twist (hF : OuterOverlapSubFlat A W j a F) (p : Plane) : OuterOverlapSubFlat A W j a (C.twist p F) :=
  OuterOverlapFlat.add (h.rot hF p) (eps_same (F := fun k q ↦ C.drift p k q * F k q) (OuterOverlapFlat.mul
    (h.slow (F := C.drift p) (C.drift_good p).1 (C.drift_slow p)) hF))

theorem lap (hF : OuterOverlapSubFlat A W j a F) : OuterOverlapSubFlat A W j a (C.lap F) :=
  OuterOverlapFlat.mul (const (1 / 2)) (OuterOverlapFlat.sum _ fun p _ ↦ h.twist (h.twist hF p) p)

theorem pair (hC : OuterOverlapCoeffFlat C W j) (hF : OuterOverlapSubFlat A W j a F) :
    OuterOverlapSubFlat A W j a (C.pair F) :=
  OuterOverlapFlat.mul (const (1 / 2)) (OuterOverlapFlat.sum _ fun p _ ↦
    OuterOverlapFlat.mul (hC.transport p a) (h.twist hF p))

/-- The potential of the layer gains one order over the relative velocity. -/
theorem pot (hC : OuterOverlapCoeffFlat C W j) (hw : OuterOverlapSubFlat A W j a w) :
    OuterOverlapSubFlat A W j (a + 1) (C.pot w) :=
  h.tail C.gap_prop (OuterOverlapFlat.mul (OuterOverlapFlat.mul (const (1 / 2))
    (OuterOverlapFlat.add (const 1) (eps_same (hC.speed (a + 1))))) (one hw))

/-- Proposition 4.3: if the residual of the layer equation is `ε ^ J` times a family of the algebra,
the relative velocity of the layer is flat of the order `J` on the smaller disks, under the
hypothesis that the coefficients of the equation are flat there of every order. -/
theorem layer_flat (hC : OuterOverlapCoeffFlat C W j) (hw : A.Good w) {J : ℕ} {G : K → Lift → ℝ} (hG : A.Good G)
    (hres : ∀ k, ∀ q ∈ A.dom k, C.res w k q = A.eps (A.base k) ^ J * G k q) :
    ∀ a ≤ J, OuterOverlapSubFlat A W j a w := by
  intro a
  induction a with
  | zero => exact fun _ ↦ OuterOverlapFlat.of_class (h.cls hw.1)
  | succ a ih =>
    intro ha
    have hwa := ih (by omega)
    -- The blocks of the equation, all of order `a + 1`.
    have hone := one hwa
    have hε {F : K → Lift → ℝ} (hF : OuterOverlapSubFlat A W j (a + 1) F) := eps_same hF
    have hroot : OuterOverlapSubFlat A W j (a + 1) C.root := h.root
    have hrate : OuterOverlapSubFlat A W j (a + 1) C.rate := h.rate
    have hgap : OuterOverlapSubFlat A W j (a + 1) C.gap := h.slow C.gap_prop.cls C.gap_prop.slow
    have hv := hC.velocity (a + 1)
    have hs := hC.speed (a + 1)
    have hV : OuterOverlapSubFlat A W j (a + 1) fun k q ↦ 1 + A.eps (A.base k) * C.velocity k q :=
      OuterOverlapFlat.add (const 1) (hε hv)
    have hS : OuterOverlapSubFlat A W j (a + 1) fun k q ↦ 1 + A.eps (A.base k) * C.speed k q :=
      OuterOverlapFlat.add (const 1) (hε hs)
    have hr1 : OuterOverlapSubFlat A W j (a + 1) fun k q ↦ C.root k q * A.one w k q := OuterOverlapFlat.mul hroot hone
    have hU : OuterOverlapSubFlat A W j (a + 1) fun k q ↦ (1 + A.eps (A.base k) * C.velocity k q) -
        A.eps (A.base k) * (A.eps (A.base k) * (C.root k q * A.one w k q)) := OuterOverlapFlat.sub hV (hε (hε hr1))
    have hden : OuterOverlapSubFlat A W j (a + 1) (C.den w) := (OuterOverlapFlat.mul hV hU).congr fun k q _ ↦ by
      unfold SeedTaperCoeff.den
      ring
    -- The coefficient of the time derivative minus one, divided by `ε`.
    have hX : OuterOverlapSubFlat A W j (a + 1) fun k q ↦ C.speed k q * C.den w k q +
        (C.velocity k q * ((1 + A.eps (A.base k) * C.velocity k q) -
          A.eps (A.base k) * (A.eps (A.base k) * (C.root k q * A.one w k q))) +
            (C.velocity k q - A.eps (A.base k) * (C.root k q * A.one w k q))) :=
      OuterOverlapFlat.add (OuterOverlapFlat.mul hs hden) (OuterOverlapFlat.add (OuterOverlapFlat.mul hv hU)
        (OuterOverlapFlat.sub hv (hε hr1)))
    have hDw : OuterOverlapSubFlat A W j (a + 1) fun k q ↦
        A.eps (A.base k) * seedTaperDir (seedTaperTimeDir A.time) w k q := eps (OuterOverlapFlat.time_dir hwa)
    have hRw : OuterOverlapSubFlat A W j (a + 1) fun k q ↦ A.eps (A.base k) * seedTaperDir ((1, 0), 0) w k q :=
      eps (OuterOverlapFlat.dir hwa ((1, 0), 0))
    have hlap : OuterOverlapSubFlat A W j (a + 1) (C.lap (C.pot w)) := h.lap (h.pot hC hwa)
    have hpair : OuterOverlapSubFlat A W j (a + 1) (C.pair (A.one w)) := h.pair hC hone
    have hG' : OuterOverlapSubFlat A W j (a + 1) fun k q ↦ A.eps (A.base k) ^ J * G k q := by
      have h₁ := OuterOverlapFlat.pow_mul (eps_mem A j)
        (OuterOverlapFlat.of_class (e := fun k ↦ A.eps (A.base (j k))) (P := A.time) (h.cls hG.1)) J
      exact OuterOverlapFlat.mono (eps_mem A j) h₁ (by omega)
    have h₁ : OuterOverlapSubFlat A W j (a + 1) fun k q ↦
        (C.den w k q * (C.gap k q + A.eps (A.base k) * C.tilt k q) + C.root k q * A.one w k q) *
          (C.rate k q * A.one w k q + A.eps (A.base k) * seedTaperDir ((1, 0), 0) w k q) :=
      OuterOverlapFlat.mul (OuterOverlapFlat.add (OuterOverlapFlat.mul hden (OuterOverlapFlat.add hgap
        (hε (hC.tilt (a + 1))))) hr1) (OuterOverlapFlat.add (OuterOverlapFlat.mul hrate hone) hRw)
    have h₂ : OuterOverlapSubFlat A W j (a + 1) fun k q ↦
        (1 + A.eps (A.base k) * C.speed k q) * C.den w k q * (1 / 2 * (C.pair (A.one w) k q + C.lap (C.pot w) k q)) :=
      OuterOverlapFlat.mul (OuterOverlapFlat.mul hS hden) (OuterOverlapFlat.mul (const (1 / 2))
        (OuterOverlapFlat.add hpair hlap))
    have h₃ : OuterOverlapSubFlat A W j (a + 1) fun k q ↦ (1 + A.eps (A.base k) * C.speed k q) *
        (C.den w k q * (C.charge k q + A.eps (A.base k) * C.curvature k q) +
          (-1 + C.charge k q + A.eps (A.base k) * C.slope k q)) * A.one w k q :=
      OuterOverlapFlat.mul (OuterOverlapFlat.mul hS (OuterOverlapFlat.add (OuterOverlapFlat.mul hden
        (OuterOverlapFlat.add (hC.charge (a + 1)) (hε (hC.curvature (a + 1)))))
          (OuterOverlapFlat.add (OuterOverlapFlat.add (const (-1)) (hC.charge (a + 1)))
            (hε (hC.slope (a + 1)))))) hone
    refine OuterOverlapFlat.of_time A.time_pos (h.cls hw.1) ((OuterOverlapFlat.sub (OuterOverlapFlat.sub
      (OuterOverlapFlat.add hG' h₂) (OuterOverlapFlat.add h₁ h₃)) (OuterOverlapFlat.mul hX hDw)).congr fun k q hq ↦ ?_)
    have h₄ := hres (j k) q (h.dom hq)
    unfold SeedTaperCoeff.res at h₄
    have h₅ : C.den w (j k) q = (1 + A.eps (A.base (j k)) * C.velocity (j k) q) *
        ((1 + A.eps (A.base (j k)) * C.velocity (j k) q) -
          A.eps (A.base (j k)) ^ 2 * (C.root (j k) q * A.one w (j k) q)) := rfl
    change seedTaperDir (seedTaperTimeDir A.time) w (j k) q = _
    beta_reduce
    linear_combination h₄ - seedTaperDir (seedTaperTimeDir A.time) w (j k) q * h₅

end OuterOverlapSub

end NLW
