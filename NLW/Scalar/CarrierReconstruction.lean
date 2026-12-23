module

public import NLW.Scalar.CarrierSystem
public import NLW.Scalar.CarrierCutoff

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reconstruction from the carrier amplitudes

The inverse carrier matrix acts separately at each time on spatial Fourier data.
Conservation of the Hill energy bounds its coefficients at every angle.
-/

public section

open Filter MeasureTheory Set

namespace NLW

/-- The carrier coefficients are bounded at every angle by the conserved Hill energy.
The displacement bound follows from the potential part of that energy. -/
theorem carrier_oscillator_bounds {p : ℕ} {P g : ℝ → ℝ} (hp : 1 < p) (ho : Odd p)
    (hP : ∀ t, HasDerivAt P (g t) t) (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t)
    (t : ℝ) :
    let α := oscillatorAlpha p
    let E := smallHillEnergy p P g
    |g t| ≤ Real.sqrt E ∧ |P t| ≤ max 1 (E / α) := by
  intro α E
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hα : 0 < α := div_pos zero_lt_two (sub_pos.mpr hp')
  have he : E = (1 + α) * g t ^ 2 + α * |P t| ^ (p + 1) := by
    rw [ho.add_one.pow_abs]
    exact smallHillEnergy_eq hp hP hg t
  have hpot : 0 ≤ α * |P t| ^ (p + 1) := by positivity
  have hkin : 0 ≤ (1 + α) * g t ^ 2 := by positivity
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    nlinarith only [he, hpot, mul_nonneg hα.le (sq_nonneg (g t))]
  · by_cases ht : |P t| ≤ 1
    · exact ht.trans (le_max_left ..)
    · have hpow : |P t| ≤ |P t| ^ (p + 1) := by
        simpa only [pow_one] using pow_le_pow_right₀ (le_of_not_ge ht)
          (Nat.succ_le_succ (Nat.zero_le p))
      apply le_max_of_le_right
      apply (le_div_iff₀ hα).2
      have hm := mul_le_mul_of_nonneg_left hpow hα.le
      linarith only [he, hm, hkin]

variable {𝕂 : Type*} [RCLike 𝕂]

/-- The inverse carrier matrix at angle `r`, on displacement and momentum data.
Its second entry is the scaled amplitude `H v`. -/
@[expose] noncomputable def carrierInverse {F : Type*} [AddCommGroup F] [Module ℝ F]
    (p : ℕ) (P g : ℝ → ℝ) (r : ℝ) (w z : F) : F × F :=
  let E := smallHillEnergy p P g
  let α := oscillatorAlpha p
  (((1 + α) * g r / E) • w - (α * P r / E) • z,
    (g r / E) • z + (P r ^ p / E) • w)

/-- At fixed time the inverse commutes with real-linear spatial transforms,
including multiplication by a real Fourier weight. -/
theorem carrierInverse_map {F G : Type*} [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] (L : F →ₗ[ℝ] G)
    (p : ℕ) (P g : ℝ → ℝ) (r : ℝ) (w z : F) :
    let uv := carrierInverse p P g r w z
    (L uv.1, L uv.2) = carrierInverse p P g r (L w) (L z) := by
  simp only [carrierInverse, map_sub, map_add, map_smul]

/-- The inverse on displacement and momentum agrees with the characteristic amplitudes
after scaling the second amplitude by `H`. -/
theorem carrierInverse_momentum {p : ℕ} {P g H θ b : ℝ → ℝ} {c δ t : ℝ}
    (w : ℝ → 𝕂) (hH : H t ≠ 0) :
    carrierInverse p P g (θ t) (w t) (carrierMomentum H b c δ w t) =
      let uv := carrierAmplitudes p P g H θ b c δ w t
      (uv.1, H t • uv.2) := by
  have hH' : (H t : 𝕂) ≠ 0 := RCLike.ofReal_ne_zero.mpr hH
  apply Prod.ext
  · simp only [carrierInverse, carrierAmplitudes, RCLike.real_smul_eq_coe_mul,
      RCLike.ofReal_div]
    ring
  · simp only [carrierInverse, carrierAmplitudes, RCLike.real_smul_eq_coe_mul,
      RCLike.ofReal_div, RCLike.ofReal_neg]
    rw [mul_comm (H t : 𝕂), div_mul_cancel₀ _ hH']
    ring

/-- Reapplying the first row of the carrier matrix recovers the displacement. -/
theorem carrierInverse_reconstruct {p : ℕ} {P g : ℝ → ℝ}
    (hp : 1 < p) (ho : Odd p) (hP : ∀ t, HasDerivAt P (g t) t)
    (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t) (h₀ : P 0 ≠ 0)
    (r : ℝ) (w z : 𝕂) :
    let uv := carrierInverse p P g r w z
    w = g r • uv.1 + (oscillatorAlpha p * P r) • uv.2 := by
  have hE : (smallHillEnergy p P g : 𝕂) ≠ 0 :=
    RCLike.ofReal_ne_zero.mpr (smallHillEnergy_pos hp ho hP hg h₀).ne'
  have he := congrArg (fun x : ℝ => (x : 𝕂)) (smallHillEnergy_eq hp hP hg r)
  simp only [RCLike.ofReal_add, RCLike.ofReal_mul, RCLike.ofReal_pow, RCLike.ofReal_one,
    pow_succ (P r)] at he
  simp only [carrierInverse, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_div,
    RCLike.ofReal_add, RCLike.ofReal_mul, RCLike.ofReal_one, RCLike.ofReal_pow]
  field_simp [hE]
  rw [he]
  ring

/-- The inverse applied to the Fourier transforms of `w` and `HDw`.
The momentum adds the exact shift `H(c + δ/2)w`. -/
@[expose] noncomputable def carrierFourierInverse {X : Type*} (p : ℕ)
    (P g H θ : ℝ → ℝ) (c δ : ℝ) (w hdw : ℝ × X → 𝕂) (x : ℝ × X) : 𝕂 × 𝕂 :=
  carrierInverse p P g (θ x.1) (w x) (hdw x + (H x.1 * (c + δ / 2)) • w x)

private theorem memLp_carrier_smul {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X}
    {m : X → ℝ} {f : X → F} {C : ℝ} (hm : Measurable m)
    (hC : 0 ≤ C) (hf : MemLp f 2 μ) (hbound : ∀ᵐ x ∂μ, |m x| ≤ C) :
    MemLp (fun x => m x • f x) 2 μ ∧
      lpNorm (fun x => m x • f x) 2 μ ≤ C * lpNorm f 2 μ := by
  have hmf := hm.aestronglyMeasurable.smul hf.aestronglyMeasurable
  have hscaled := hf.const_smul C
  have hnorm : ∀ᵐ x ∂μ, ‖m x • f x‖ ≤ ‖(C • f) x‖ := hbound.mono fun x hx => by
    simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  refine ⟨hscaled.mono hmf hnorm, ?_⟩
  calc
    _ ≤ lpNorm (C • f) 2 μ := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono hscaled.eLpNorm_ne_top (eLpNorm_mono_ae hmf hnorm)
    _ = _ := by
      rw [lpNorm_const_smul]
      change ‖C‖ * _ = _
      rw [Real.norm_of_nonneg hC]

section Fourier

variable {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure (ℝ × X)} {p : ℕ} {P g H θ : ℝ → ℝ} {h c δ : ℝ}

/-- The weighted inverse maps the spatial bracket of `w` and the weighted `HDw`
to `q₀u` and `q₀Hv`, with separate row bounds. -/
theorem memLp_carrierFourierInverse
    (hp : 1 < p) (ho : Odd p) (hP : ∀ t, HasDerivAt P (g t) t)
    (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t) (h₀ : P 0 ≠ 0)
    (hH : Measurable H) (hθ : Measurable θ) (hh : 0 ≤ h)
    (hscale : ∀ᵐ x ∂μ, H x.1 ∈ Icc 0 h)
    {w hdw : ℝ × X → 𝕂}
    (hw : AEStronglyMeasurable w μ)
    (hbr : MemLp (fun x => japaneseBracket x.2 • w x) 2 μ)
    (hqd : MemLp (fun x => carrierQ (H x.1) x.2 • hdw x) 2 μ) :
    let α := oscillatorAlpha p
    let E := smallHillEnergy p P g
    let A := max 1 (E / α)
    let W := lpNorm (fun x => japaneseBracket x.2 • w x) 2 μ
    let Z := lpNorm (fun x => carrierQ (H x.1) x.2 • hdw x) 2 μ + h * |c + δ / 2| * W
    let uv := carrierFourierInverse p P g H θ c δ w hdw
    let qu := fun x => carrierQ (H x.1) x.2 • (uv x).1
    let qHv := fun x => carrierQ (H x.1) x.2 • (uv x).2
    (MemLp qu 2 μ ∧ lpNorm qu 2 μ ≤ ((1 + α) * Real.sqrt E / E) * W + (α * A / E) * Z) ∧
    (MemLp qHv 2 μ ∧ lpNorm qHv 2 μ ≤ (Real.sqrt E / E) * Z + (A ^ p / E) * W) := by
  intro α E A W Z uv qu qHv
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hα : 0 < α := div_pos zero_lt_two (sub_pos.mpr hp')
  have hE : 0 < E := smallHillEnergy_pos hp ho hP hg h₀
  have hPc := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
  have hgc := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  let phase : ℝ × X → ℝ := θ ∘ Prod.fst
  have hphase : Measurable phase := hθ.comp measurable_fst
  have hmP : Measurable (fun x => P (phase x)) := hPc.measurable.comp hphase
  have hmg : Measurable (fun x => g (phase x)) := hgc.measurable.comp hphase
  let qw : ℝ × X → 𝕂 := fun x => carrierQ (H x.1) x.2 • w x
  let qz : ℝ × X → 𝕂 := fun x =>
    carrierQ (H x.1) x.2 • hdw x + (H x.1 * (c + δ / 2)) • qw x
  obtain ⟨hqw, hW⟩ := memLp_carrierQ_of_bracket hH hw hbr
  have hshift := memLp_carrier_smul ((hH.comp measurable_fst).mul_const (c + δ / 2))
    (mul_nonneg hh (abs_nonneg (c + δ / 2))) hqw
    (hscale.mono fun x hx => by
      change |H x.1 * (c + δ / 2)| ≤ _
      rw [abs_mul, abs_of_nonneg hx.1]
      exact mul_le_mul_of_nonneg_right hx.2 (abs_nonneg _))
  have hqz : MemLp qz 2 μ := hqd.add hshift.1
  have hZ : lpNorm qz 2 μ ≤ Z :=
    (lpNorm_add_le hqd (by norm_num)).trans
      (add_le_add le_rfl (hshift.2.trans (mul_le_mul_of_nonneg_left hW (by positivity))))
  have hn : 0 ≤ (1 + α) * Real.sqrt E / E :=
    div_nonneg (mul_nonneg (add_nonneg zero_le_one hα.le) (Real.sqrt_nonneg E)) hE.le
  have hgs : 0 ≤ Real.sqrt E / E := div_nonneg (Real.sqrt_nonneg E) hE.le
  have hnw := memLp_carrier_smul ((hmg.const_mul (1 + α)).div_const E)
    hn hqw (Eventually.of_forall fun x => by
      rw [abs_div, abs_mul, abs_of_pos hE, abs_of_nonneg (add_nonneg zero_le_one hα.le)]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (carrier_oscillator_bounds hp ho hP hg (phase x)).1
          (add_nonneg zero_le_one hα.le)) hE.le)
  have hlz := memLp_carrier_smul ((hmP.const_mul α).div_const E)
    (by positivity : 0 ≤ α * A / E) hqz (Eventually.of_forall fun x => by
      rw [abs_div, abs_mul, abs_of_pos hα, abs_of_pos hE]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (carrier_oscillator_bounds hp ho hP hg (phase x)).2
          hα.le) hE.le)
  have hgz := memLp_carrier_smul (hmg.div_const E) hgs hqz
    (Eventually.of_forall fun x => by
      rw [abs_div, abs_of_pos hE]
      exact div_le_div_of_nonneg_right (carrier_oscillator_bounds hp ho hP hg (phase x)).1 hE.le)
  have hjw := memLp_carrier_smul ((hmP.pow_const p).div_const E)
    (by positivity : 0 ≤ A ^ p / E) hqw (Eventually.of_forall fun x => by
      rw [abs_div, abs_pow, abs_of_pos hE]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (carrier_oscillator_bounds hp ho hP hg (phase x)).2 p)
        hE.le)
  have hqz_apply (x : ℝ × X) :
      carrierQ (H x.1) x.2 • (hdw x + (H x.1 * (c + δ / 2)) • w x) = qz x := by
    rw [smul_add, smul_comm (carrierQ (H x.1) x.2) (H x.1 * (c + δ / 2))]
  have hinverse (x : ℝ × X) : (qu x, qHv x) =
      carrierInverse p P g (phase x) (qw x) (qz x) := by
    let L : 𝕂 →ₗ[ℝ] 𝕂 := carrierQ (H x.1) x.2 • LinearMap.id
    have hm := carrierInverse_map L p P g (θ x.1) (w x)
      (hdw x + (H x.1 * (c + δ / 2)) • w x)
    simpa only [qu, qHv, uv, carrierFourierInverse, phase, Function.comp_apply, qw,
      L, LinearMap.smul_apply, LinearMap.id_apply, hqz_apply] using hm
  have hu : qu = (fun x => ((1 + α) * g (phase x) / E) • qw x) -
      (fun x => (α * P (phase x) / E) • qz x) :=
    funext fun x => congrArg Prod.fst (hinverse x)
  have hv : qHv = (fun x => (g (phase x) / E) • qz x) +
      (fun x => (P (phase x) ^ p / E) • qw x) :=
    funext fun x => congrArg Prod.snd (hinverse x)
  rw [hu, hv]
  refine ⟨⟨hnw.1.sub hlz.1, ?_⟩, ⟨hgz.1.add hjw.1, ?_⟩⟩
  · exact (lpNorm_sub_le hnw.1 (by norm_num)).trans (add_le_add
      (hnw.2.trans (mul_le_mul_of_nonneg_left hW hn))
      (hlz.2.trans (mul_le_mul_of_nonneg_left hZ (by positivity))))
  · exact (lpNorm_add_le hgz.1 (by norm_num)).trans (add_le_add
      (hgz.2.trans (mul_le_mul_of_nonneg_left hZ hgs))
      (hjw.2.trans (mul_le_mul_of_nonneg_left hW (by positivity))))

/-- Reconstruction on space-time Fourier data. The spatial `H¹` norm is the
Japanese-bracket norm of the low amplitude. The reconstruction error gains
the initial scale `h`, with explicit coefficients and no restriction on the angle. -/
theorem carrier_fourier_reconstruction
    (hp : 1 < p) (ho : Odd p) (hP : ∀ t, HasDerivAt P (g t) t)
    (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t) (h₀ : P 0 ≠ 0)
    (hH : Measurable H) (hθ : Measurable θ) (hh : 0 ≤ h)
    (hscale : ∀ᵐ x ∂μ, H x.1 ∈ Ioc 0 h)
    {χ : ℝ → ℝ} {K : ℝ} (hK : 1 ≤ K) (hχ : Measurable χ)
    (hbounded : ∀ x, χ x ∈ Icc 0 1) (hone : ∀ x, x ≤ K → χ x = 1)
    (hzero : ∀ x, 2 * K ≤ x → χ x = 0)
    {w hdw : ℝ × X → 𝕂}
    (hw : AEStronglyMeasurable w μ)
    (hbr : MemLp (fun x => japaneseBracket x.2 • w x) 2 μ)
    (hqd : MemLp (fun x => carrierQ (H x.1) x.2 • hdw x) 2 μ) :
    let α := oscillatorAlpha p
    let E := smallHillEnergy p P g
    let A := max 1 (E / α)
    let W := lpNorm (fun x => japaneseBracket x.2 • w x) 2 μ
    let Z := lpNorm (fun x => carrierQ (H x.1) x.2 • hdw x) 2 μ + h * |c + δ / 2| * W
    let U := ((1 + α) * Real.sqrt E / E) * W + (α * A / E) * Z
    let uv := carrierFourierInverse p P g H θ c δ w hdw
    let v := fun x => (H x.1)⁻¹ • (uv x).2
    let low := fun x => (japaneseBracket x.2 * carrierP χ (H x.1) x.2) • (uv x).1
    let err := fun x => w x - g (θ x.1) • (carrierP χ (H x.1) x.2 • (uv x).1)
    (MemLp low 2 μ ∧ lpNorm low 2 μ ≤ Real.sqrt (1 + (2 * K) ^ 2) * U) ∧
    (MemLp v 2 μ → MemLp err 2 μ ∧
      lpNorm err 2 μ ≤ h * (Real.sqrt E * Real.sqrt 2 * U + α * A * lpNorm v 2 μ)) := by
  intro α E A W Z U uv v low err
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hα : 0 < α := div_pos zero_lt_two (sub_pos.mpr hp')
  let u : ℝ × X → 𝕂 := fun x => (uv x).1
  let q : ℝ × X → ℝ := fun x => carrierQ (H x.1) x.2
  have hscale' : ∀ᵐ x ∂μ, H x.1 ∈ Icc 0 h := hscale.mono fun _ hx => ⟨hx.1.le, hx.2⟩
  obtain ⟨⟨hqu, hU⟩, _⟩ :=
    memLp_carrierFourierInverse hp ho hP hg h₀ hH hθ hh hscale' hw hbr hqd
  have hq : Measurable q := by
    have hb : Measurable (fun x : ℝ × X => japaneseBracket x.2) :=
      lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd
    exact hb.div (Real.continuous_sqrt.measurable.comp
      (measurable_const.add (((hH.comp measurable_fst).mul hb).pow_const 2)))
  have hu : AEStronglyMeasurable u μ := by
    have he : (fun x => (q x)⁻¹ • (q x • u x)) = u := funext fun x => by
      rw [smul_smul, inv_mul_cancel₀ (carrierQ_pos_le_bracket (H x.1) x.2).1.ne', one_smul]
    rw [← he]
    exact hq.inv.aestronglyMeasurable.smul hqu.aestronglyMeasurable
  have hcut := memLp_bracket_carrierP_of_carrierQ hK hχ
    (fun x => by rw [abs_of_nonneg (hbounded x).1]; exact (hbounded x).2)
    hzero hH (hscale'.mono fun _ hx => hx.1) hu hqu
  refine ⟨⟨hcut.1, hcut.2.trans (mul_le_mul_of_nonneg_left hU (Real.sqrt_nonneg _))⟩, ?_⟩
  intro hV
  have hPc := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
  have hgc := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hphase : Measurable (fun x : ℝ × X => θ x.1) := hθ.comp measurable_fst
  let tail : ℝ × X → 𝕂 := fun x => (1 - carrierP χ (H x.1) x.2) • u x
  have htail : MemLp tail 2 μ ∧ lpNorm tail 2 μ ≤ Real.sqrt 2 * h * lpNorm (fun x => q x • u x) 2 μ :=
    memLp_one_sub_carrierP_of_carrierQ hh hK hχ hbounded hone hH hscale' hu hqu
  have hgt := memLp_carrier_smul (hgc.measurable.comp hphase) (Real.sqrt_nonneg E)
    htail.1 (Eventually.of_forall fun x => (carrier_oscillator_bounds hp ho hP hg (θ x.1)).1)
  have hhV := memLp_carrier_smul (hH.comp measurable_fst) hh hV
    (hscale.mono fun x hx => by change |H x.1| ≤ h; rw [abs_of_pos hx.1]; exact hx.2)
  have hℓV := memLp_carrier_smul ((hPc.measurable.comp hphase).const_mul α)
    (by positivity : 0 ≤ α * A) hhV.1 (Eventually.of_forall fun x => by
      change |α * P (θ x.1)| ≤ α * A
      rw [abs_mul, abs_of_pos hα]
      exact mul_le_mul_of_nonneg_left (carrier_oscillator_bounds hp ho hP hg (θ x.1)).2 hα.le)
  let rhs : ℝ × X → 𝕂 :=
    (fun x => g (θ x.1) • tail x) + fun x => (α * P (θ x.1)) • (H x.1 • v x)
  have heq : rhs =ᵐ[μ] err := hscale.mono fun x hx => by
    have hvx : H x.1 • v x = (uv x).2 := by
      simp only [v, smul_smul, mul_inv_cancel₀ hx.1.ne', one_smul]
    have hr := carrierInverse_reconstruct hp ho hP hg h₀ (θ x.1) (w x)
      (hdw x + (H x.1 * (c + δ / 2)) • w x)
    change w x = g (θ x.1) • u x + (α * P (θ x.1)) • (uv x).2 at hr
    change g (θ x.1) • tail x + (α * P (θ x.1)) • (H x.1 • v x) =
      w x - g (θ x.1) • (carrierP χ (H x.1) x.2 • u x)
    rw [hvx, hr]
    simp only [tail, sub_smul, one_smul, smul_sub]
    abel
  have hrhs : MemLp rhs 2 μ := hgt.1.add hℓV.1
  refine ⟨hrhs.ae_eq heq, ?_⟩
  have hnorm : lpNorm err 2 μ = lpNorm rhs 2 μ := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_congr_ae heq]
  rw [hnorm]
  calc
    lpNorm rhs 2 μ ≤ _ := lpNorm_add_le hgt.1 (by norm_num)
    _ ≤ Real.sqrt E * (Real.sqrt 2 * h * U) + α * A * (h * lpNorm v 2 μ) :=
      add_le_add
        (hgt.2.trans (mul_le_mul_of_nonneg_left
          (htail.2.trans (mul_le_mul_of_nonneg_left hU (by positivity))) (Real.sqrt_nonneg E)))
        (hℓV.2.trans (mul_le_mul_of_nonneg_left hhV.2 (by positivity)))
    _ = _ := by ring

end Fourier

end NLW
