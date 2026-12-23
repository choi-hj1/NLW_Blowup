module

public import NLW.Acoustic.OuterExactQuietFast
public import NLW.Acoustic.SeedTaperTraces
public import NLW.Acoustic.SeedTaperReduce
public import NLW.Acoustic.SeedTaperOutgoingGood
import NLW.Acoustic.OuterExactQuietInverse
import NLW.Acoustic.SeedTaperDeriv
import NLW.Acoustic.SeedTaperParts
import NLW.Angular.LayerSphericalOutgoingPrimitive
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The correction `B₁` is `O(ε^∞)` away from the packets

Lemma 3.10. On the quiet window the outgoing primitive vanishes near `κ = 1`, and the scaled inward
velocity at `κ = 1` is the sum of a function of the slow variables and of a quiet family. So the
normalized tilt has the same form, and the correction `B₁`, the time inverse of its part without
angular mean, is quiet.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

open SeedTaperPacketFamily

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

/-- For small `ε` the outgoing primitive of the packet charts vanishes on the quiet window: the
characteristics move the position by at most two. -/
theorem exists_outerExactQuiet_outgoing {N Λ : ℕ} (hN : 1 ≤ N) (hΛ : 0 < Λ) : ∃ δ₀ > (0 : ℝ),
    ∀ {ι : Type*} {aStar : ℝ} (P : SeedTaperPacketFamily ι N Λ aStar) {δ : ℝ}, δ ≤ δ₀ →
      ∀ (k : P.OuterExactQuietIndex δ), ∀ q ∈ (P.outerExactQuietWindow δ).dom k,
        P.outgoing k.1.1 q = 0 := by
  obtain ⟨δ₁, hδ₁, hshift⟩ := exists_layer_outgoing_translation_slab hN hΛ
  refine ⟨min 1 (δ₁ / 2), by positivity, fun {ι aStar} P {δ} hδ k q hq ↦ ?_⟩
  have hpos := outerExactQuiet_pos hq
  have hε := k.2.1
  obtain ⟨⟨⟨i, k | e⟩, c⟩, hc⟩ := k
  · refine layer_actual_outgoing_primitive_eq_zero_off_translated_support _ _ q.1.1 q.1.2 q.2 fun j ↦ ?_
    refine OuterExactQuietAt.sub_notMem hpos (hshift j _ ?_)
    have he := P.eps_pos i
    have h₁ : P.eps i ≤ 1 := P.eps_le_one i
    have h₂ : P.eps i ≤ δ₁ / 2 := (hε.trans hδ).trans (min_le_right _ _)
    have h₃ : -2 < q.1.1 := hq.1.1.1
    have h₄ : q.1.1 < 2 := hq.1.1.2
    have h₅ := mul_lt_mul_of_pos_left h₃ he
    have h₆ := mul_lt_mul_of_pos_left h₄ he
    exact ⟨by linarith only [h₁, h₅], by linarith only [h₂, h₆]⟩
  · rfl

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The traces belong to the history `H`: the outgoing primitive and the charge are those of the packets of
`H`, and the inward velocity is that of `H` minus `ε² κ₀`. This holds with `κ₀ = 0` for the traces of the
history itself, and with a constant `κ₀` for the shifted traces of `exists_shifted_traces`. -/
structure OuterExactQuietTraces (T : SeedTaperTraces H.family.atlas) (κ₀ : ℝ) : Prop where
  outgoing_eq : T.outgoing = H.family.outgoing
  charge_eq : T.charge = seedTaperCharge H.family.atlas H.family.outgoing
  wave_eq : ∀ k q, T.wave k q = H.wave k q - k.1.eps * κ₀

variable {H} {T : SeedTaperTraces H.family.atlas} {κ₀ δ : ℝ}

/-- The part of the scaled inward velocity at `κ = 1` which depends on the slow variables. -/
private def slowWave (κ₀ : ℝ) (k : H.family.ChartIndex) (z : ℝ × (ℝ × ℝ)) : ℝ :=
  k.1.eps * (H.radialDefect k ((0, z.2), 0) * H.recip k ((0, z.2), 0) +
    2 * H.slowRateSum k ((0, z.2), 0)) - k.1.eps * κ₀

/-- The part of the scaled inward velocity at `κ = 1` which depends on the angles. -/
private def fastWave (k : H.family.OuterExactQuietIndex δ) (q : Lift) : ℝ :=
  2 * seedTaperZero (seedTaperDir ((1, 0), 0) fun k ↦ H.fastFirst k.1.1) k q +
    H.family.outerExactQuietEps δ k *
      (2 * seedTaperZero (seedTaperDir ((1, 0), 0) fun k ↦ H.fastNext k.1.1) k q)

private theorem zero_mem {k : H.family.OuterExactQuietIndex δ} {q : Lift}
    (hq : q ∈ (H.family.outerExactQuietWindow δ).dom k) :
    ((0, q.1.2), q.2) ∈ (H.family.outerExactQuietWindow δ).dom k :=
  ⟨⟨⟨by change (-2 : ℝ) < 0; norm_num, by change (0 : ℝ) < 2; norm_num⟩, hq.1.2⟩, mem_univ _⟩

private theorem wave_split (h : H.OuterExactQuietTraces T κ₀) {k : H.family.OuterExactQuietIndex δ} {q : Lift}
    (hq : q ∈ (H.family.outerExactQuietWindow δ).dom k) :
    seedTaperZero T.wave k.1.1 q = slowWave κ₀ k.1.1 q.1 + fastWave k q := by
  have h₁ := H.wave_eq (outerExactQuiet_dom (zero_mem hq))
  have h₂ := h.wave_eq k.1.1 ((0, q.1.2), q.2)
  rw [h₁] at h₂
  change T.wave k.1.1 ((0, q.1.2), q.2) = _
  rw [h₂]
  unfold slowWave fastWave
  change -(0 * _) + 2 * seedTaperDir ((1, 0), 0) H.fastFirst k.1.1 ((0, q.1.2), q.2) +
    k.1.1.1.eps * (H.radialDefect k.1.1 ((0, q.1.2), 0) * H.recip k.1.1 ((0, q.1.2), 0) +
      2 * (H.slowRateSum k.1.1 ((0, q.1.2), 0) +
        seedTaperDir ((1, 0), 0) H.fastNext k.1.1 ((0, q.1.2), q.2))) - k.1.1.1.eps * κ₀ =
    k.1.1.1.eps * (H.radialDefect k.1.1 ((0, q.1.2), 0) * H.recip k.1.1 ((0, q.1.2), 0) +
      2 * H.slowRateSum k.1.1 ((0, q.1.2), 0)) - k.1.1.1.eps * κ₀ +
      (2 * seedTaperDir ((1, 0), 0) H.fastFirst k.1.1 ((0, q.1.2), q.2) +
        k.1.1.1.eps * (2 * seedTaperDir ((1, 0), 0) H.fastNext k.1.1 ((0, q.1.2), q.2)))
  ring

/-- The part which depends on the angles is quiet. -/
private theorem fastWave_quiet (hq : ∀ m ≤ r + 2,
    H.family.OuterExactQuiet δ fun k ↦ H.family.onPackets (H.fastPart m) k.1.1) :
    H.family.OuterExactQuiet δ (fastWave (H := H) (δ := δ)) := by
  have hτ : SeedTaperClass (H.family.outerExactQuietWindow δ) fun k ↦ H.family.taper k.1.1 :=
    (H.family.taper_class H.family_wide).outerExactQuiet_restrict
  have he (m : ℕ) (k : H.family.OuterExactQuietIndex δ) : |k.1.1.1.eps ^ m| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg k.1.1.1.eps_pos.le _)]
    exact pow_le_one₀ k.1.1.1.eps_pos.le (H.scales k.1.1.1).eps_le_one
  have h₁ : H.family.OuterExactQuiet δ fun k ↦ H.fastFirst k.1.1 :=
    ((hq 0 (Nat.zero_le _)).class_mul hτ).congr fun k q _ ↦
      congrArg (H.family.taper k.1.1 q * ·) (H.axialEval_first k.1.1 q)
  have h₂ : H.family.OuterExactQuiet δ fun k ↦ H.family.onPackets H.fastRest k.1.1 := by
    refine (OuterExactQuiet.sum (Finset.range (r + 2)) (F := fun m k q ↦ k.1.1.1.eps ^ m *
      H.family.onPackets (H.fastPart (m + 1)) k.1.1 q) fun m hm ↦
        (hq (m + 1) (by have := Finset.mem_range.mp hm; omega)).const_mul (he m)).congr fun k q _ ↦ ?_
    obtain ⟨⟨⟨u, k | e⟩, c⟩, hc⟩ := k
    · rfl
    · change (0 : ℝ) = ∑ m ∈ Finset.range (r + 2), u.eps ^ m * 0
      simp only [mul_zero, Finset.sum_const_zero]
  have h₃ : H.family.OuterExactQuiet δ fun k ↦ H.fastNext k.1.1 := h₂.class_mul hτ
  have h2 (k : H.family.OuterExactQuietIndex δ) : |(2 : ℝ)| ≤ 2 := by norm_num
  exact ((h₁.dir _).slice.const_mul (c := fun _ ↦ 2) h2).add
    (((h₃.dir _).slice.const_mul (c := fun _ ↦ 2) h2).const_mul (c := H.family.outerExactQuietEps δ)
      (C := 1) fun k ↦ by
        have h := he 1 k
        rw [pow_one] at h
        exact h)

/-- Away from the packets the tilt before the correction is `-w / ε + w²` with the scaled velocity `w`
at `κ = 1`. -/
private theorem base_eq (h : H.OuterExactQuietTraces T κ₀)
    (hout : ∀ (k : H.family.OuterExactQuietIndex δ), ∀ q ∈ (H.family.outerExactQuietWindow δ).dom k,
      H.family.outgoing k.1.1 q = 0) {k : H.family.OuterExactQuietIndex δ} {q : Lift}
    (hq : q ∈ (H.family.outerExactQuietWindow δ).dom k) :
    T.base k.1.1 q = -((H.family.outerExactQuietEps δ k)⁻¹ * seedTaperZero T.wave k.1.1 q) +
      seedTaperZero T.wave k.1.1 q ^ 2 := by
  have hz := zero_mem hq
  have hopen := (H.family.outerExactQuietWindow δ).isOpen_dom k
  have hev (p : Lift) (hp : p ∈ (H.family.outerExactQuietWindow δ).dom k) :
      T.outgoing k.1.1 =ᶠ[𝓝 p] fun _ ↦ 0 := by
    rw [h.outgoing_eq]
    have h₀ : EqOn (H.family.outgoing k.1.1) (fun _ ↦ 0) ((H.family.outerExactQuietWindow δ).dom k) :=
      fun x hx ↦ hout k x hx
    exact h₀.eventuallyEq_of_mem (hopen.mem_nhds hp)
  have h₁ (p : Lift) (hp : p ∈ (H.family.outerExactQuietWindow δ).dom k) :
      fderiv ℝ (T.outgoing k.1.1) p = 0 := by
    rw [(hev p hp).fderiv_eq]
    exact fderiv_const_apply 0
  have hdir (e : Lift) : seedTaperDir e T.outgoing k.1.1 =ᶠ[𝓝 ((0, q.1.2), q.2)] fun _ ↦ 0 := by
    filter_upwards [hopen.mem_nhds hz] with p hp
    change fderiv ℝ (T.outgoing k.1.1) p e = 0
    rw [h₁ p hp, zero_apply]
  have hc : T.charge k.1.1 q = 0 := by
    rw [h.charge_eq, ← h.outgoing_eq]
    change fderiv ℝ (seedTaperDir (seedTaperTimeDir H.family.atlas.time) T.outgoing k.1.1)
      ((0, q.1.2), q.2) ((1, 0), 0) = 0
    rw [(hdir _).fderiv_eq, fderiv_const_apply, zero_apply]
  have hr (a : Fin 3 × Fin 3) : seedTaperZero (H.family.atlas.rot a T.outgoing) k.1.1 q = 0 := by
    change fderiv ℝ (T.outgoing k.1.1) ((0, q.1.2), q.2) _ = 0
    rw [h₁ _ hz, zero_apply]
  have hv : H.family.outerExactQuietEps δ k * T.value k.1.1 q = seedTaperZero T.wave k.1.1 q := by
    have h₂ := T.value_eq k.1.1 q (outerExactQuiet_dom hq)
    have h₃ : seedTaperZero (seedTaperDir (seedTaperTimeDir H.family.atlas.time) T.outgoing) k.1.1 q = 0 :=
      (hdir _).self_of_nhds
    rw [h₃, sub_zero] at h₂
    exact h₂.symm
  have hv' : T.value k.1.1 q = (H.family.outerExactQuietEps δ k)⁻¹ * seedTaperZero T.wave k.1.1 q := by
    rw [← hv, inv_mul_cancel_left₀ (outerExactQuietEps_pos k).ne']
  unfold SeedTaperTraces.base
  rw [hc, hv']
  simp only [hr]
  norm_num

/-- Lemma 3.10: the correction `B₁` of the layer construction is `O(ε^∞)` with all derivatives away
from the packets. The bound `δ` for `ε` depends on the history alone. For every shift `κ₀` and all
traces `T` of the history the correction `T.correction` is quiet on the window. -/
theorem exists_outerExactQuiet_correction (H : SeedTaperHistory hN hΛ aStar d r) (hd : 0 < d) :
    ∃ δ > (0 : ℝ), ∀ (κ₀ : ℝ) (T : SeedTaperTraces H.family.atlas), H.OuterExactQuietTraces T κ₀ →
      H.family.OuterExactQuiet δ fun k ↦ T.correction k.1.1 := by
  obtain ⟨δ₁, hδ₁, hfast⟩ := H.exists_outerExactQuiet_fastPart hd
  obtain ⟨δ₂, hδ₂, hout⟩ := exists_outerExactQuiet_outgoing (N := N) (Λ := Λ) hN (by omega)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun κ₀ T hT ↦ ?_⟩
  set δ := min δ₁ δ₂
  have hb := fastWave_quiet (H := H) (δ := δ) fun m hm ↦ (hfast m hm).mono (min_le_left _ _)
  have hw : SeedTaperClass (H.family.outerExactQuietWindow δ) fun k ↦ seedTaperZero T.wave k.1.1 :=
    (T.wave_good.1.outerExactQuiet_restrict (δ := δ)).outerExactQuiet_zero
  -- The part of the tilt which depends on the angles.
  let g (k : H.family.OuterExactQuietIndex δ) (q : Lift) : ℝ :=
    -((H.family.outerExactQuietEps δ k)⁻¹ * fastWave k q) +
      ((2 * seedTaperZero T.wave k.1.1 q) * fastWave k q + -(fastWave k q * fastWave k q))
  have hg : H.family.OuterExactQuiet δ g :=
    hb.inv_eps_mul.neg.add ((hb.class_mul (hw.const_mul (c := fun _ ↦ 2) (C := 2) fun _ ↦ by norm_num)).add
      (hb.class_mul hb.toClass).neg)
  refine (hg.timeInv H.family.atlas.time_pos).neg.congr fun k q hq ↦ ?_
  let a : ℝ := -((H.family.outerExactQuietEps δ k)⁻¹ * slowWave κ₀ k.1.1 q.1) + slowWave κ₀ k.1.1 q.1 ^ 2
  have hq' (θ : ℝ × ℝ) : (q.1, θ) ∈ (H.family.outerExactQuietWindow δ).dom k := ⟨hq.1, mem_univ _⟩
  have hc : Continuous fun θ : ℝ × ℝ ↦ T.base k.1.1 (q.1, θ) :=
    (T.base_good.reg.smooth k.1.1).continuousOn.comp_continuous (by fun_prop)
      fun θ ↦ outerExactQuiet_dom (hq' θ)
  have h := outerExactQuiet_timeInv (P := H.family.atlas.time) (f := T.base) (g := g) (k := k.1.1) (k' := k)
    (q := q) hc 1 a fun θ ↦ by
      rw [base_eq hT (hout H.family (min_le_right _ _)) (hq' θ), one_mul]
      have h₁ := wave_split hT (hq' θ)
      change g k (q.1, θ) = _
      simp only [g, a]
      rw [h₁]
      ring
  rw [one_mul] at h
  exact congrArg Neg.neg h.symm

end SeedTaperHistory

end NLW
