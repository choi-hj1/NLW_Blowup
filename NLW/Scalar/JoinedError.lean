module

public import NLW.Scalar.SourceNeumann
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Error operators for the joined inverse

The full-exponential weighted estimates (9.32) and (9.43) control both profiles of the source norm.
Almost-everywhere real linearity then gives continuous operators on the weighted L² coordinates used
for correction.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace NLW

variable {μ : Measure (ℝ × Space)} {H f : ℝ → ℝ} {W : ℝ × Space → ℝ}

private theorem lpNorm_le_of_profile_le {u v : ℝ × Space → ℂ}
    (hu : AEStronglyMeasurable u μ) (hv : MemLp v 2 μ)
    (hle : ∀ᵐ z ∂μ, ‖u z‖ ≤ ‖v z‖) :
    lpNorm u 2 μ ≤ lpNorm v 2 μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hv.eLpNorm_ne_top (eLpNorm_mono_ae hu hle)

/-- Two weighted L² comparisons give a continuous real-linear error operator.
The operator represents the specified error after decoding, and its bounds
use the sum of the two profile estimates. -/
theorem exists_sourceEncodedError
    (hH : Measurable H) (hf : Measurable f) (hW : Measurable W)
    (hpos : ∀ᵐ z ∂μ, 0 < H z.1 ∧ H z.1 < 1 ∧ 0 < W z)
    (E B₀ B₃ : Lp ℂ 2 μ → ℝ × Space → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hE : ∀ u, AEStronglyMeasurable (E u) μ)
    (hadd : ∀ u v, E (u + v) =ᵐ[μ] E u + E v)
    (hsmul : ∀ (r : ℝ) u, E (r • u) =ᵐ[μ] r • E u)
    (hB₀ : ∀ u, MemLp (B₀ u) 2 μ)
    (hB₃ : ∀ u, MemLp (B₃ u) 2 μ)
    (hle₀ : ∀ u, ∀ᵐ z ∂μ, ‖sourceX0Profile H W (E u) z‖ ≤ ‖B₀ u z‖)
    (hle₃ : ∀ u, ∀ᵐ z ∂μ, ‖sourceHighProfile H f (E u) z‖ ≤ ‖B₃ u z‖)
    (hbound₀ : ∀ u, lpNorm (B₀ u) 2 μ ≤ C * sourceXNorm μ H f W u)
    (hbound₃ : ∀ u, lpNorm (B₃ u) 2 μ ≤ C * sourceXNorm μ H f W u) :
    ∃ A : Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ,
      (∀ u, sourceDecode H f W (A u) =ᵐ[μ] E u) ∧
      (∀ u, sourceXNorm μ H f W (A u) ≤ (2 * C) * sourceXNorm μ H f W u) ∧
      ‖A‖ ≤ 4 * C := by
  have hfreq : Measurable (fun z : ℝ × Space ↦ japaneseBracket z.2) :=
    (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd
  have htime : Measurable (fun z : ℝ × Space ↦ sourceTimeWeight H z.1) :=
    (Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 4 : ℝ))).measurable.comp
      (Real.measurable_log.comp (hH.comp measurable_fst).inv)
  have hmeas₀ (u : Lp ℂ 2 μ) : AEStronglyMeasurable (sourceX0Profile H W (E u)) μ :=
    htime.aestronglyMeasurable.smul ((hW.mul hfreq.inv).aestronglyMeasurable.smul (hE u))
  have hmeas₃ (u : Lp ℂ 2 μ) : AEStronglyMeasurable (sourceHighProfile H f (E u)) μ := by
    have hcoef := (Real.continuous_exp.measurable.comp (hf.comp measurable_fst)).mul
      (((hH.comp measurable_fst).pow_const 20).mul (hfreq.pow_const 3))
    exact (htime.aestronglyMeasurable.smul (hcoef.aestronglyMeasurable.smul (hE u))).indicator
      (measurableSet_sourceHighSet hH)
  have hmem₀ (u : Lp ℂ 2 μ) := (hB₀ u).of_le (hmeas₀ u) (hle₀ u)
  have hmem₃ (u : Lp ℂ 2 μ) := (hB₃ u).of_le (hmeas₃ u) (hle₃ u)
  have hmem (u : Lp ℂ 2 μ) : MemLp (sourceEncode H f W (E u)) 2 μ :=
    (memLp_sourceEncode_iff hH hf hW hpos).2 ⟨hmem₀ u, hmem₃ u⟩
  let value := fun u ↦ (hmem u).toLp (sourceEncode H f W (E u))
  have hvalue (u : Lp ℂ 2 μ) : value u =ᵐ[μ] sourceEncode H f W (E u) :=
    (hmem u).coeFn_toLp
  let A : Lp ℂ 2 μ →ₗ[ℝ] Lp ℂ 2 μ :=
    { toFun := value
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [hvalue (u + v), hvalue u, hvalue v, Lp.coeFn_add (value u) (value v),
          hadd u v] with z huv hu hv hsum hraw
        rw [huv, hsum, Pi.add_apply, hu, hv]
        simp only [sourceEncode, hraw, Pi.add_apply, smul_add]
      map_smul' := by
        intro r u
        change value (r • u) = r • value u
        apply Lp.ext
        filter_upwards [hvalue (r • u), hvalue u, Lp.coeFn_smul r (value u), hsmul r u]
          with z hru hu hscale hraw
        rw [hru, hscale, Pi.smul_apply, hu]
        simp only [sourceEncode, hraw, Pi.smul_apply, smul_comm r] }
  have hrep (u : Lp ℂ 2 μ) : sourceDecode H f W (A u) =ᵐ[μ] E u := by
    refine EventuallyEq.trans ?_ (sourceDecode_encode_ae (f := f) hpos)
    filter_upwards [hvalue u] with z hz
    change (sourceTotalWeight H f W z)⁻¹ • value u z =
      (sourceTotalWeight H f W z)⁻¹ • sourceEncode H f W (E u) z
    rw [hz]
  have hbound (u : Lp ℂ 2 μ) :
      sourceXNorm μ H f W (A u) ≤ (2 * C) * sourceXNorm μ H f W u := by
    rw [sourceXNorm, sourceX_congr_ae (hrep u), sourceX, sourceX0, sourceXHigh, two_mul, add_mul]
    exact add_le_add
      ((lpNorm_le_of_profile_le (hmeas₀ u) (hB₀ u) (hle₀ u)).trans (hbound₀ u))
      ((lpNorm_le_of_profile_le (hmeas₃ u) (hB₃ u) (hle₃ u)).trans (hbound₃ u))
  have hA (u : Lp ℂ 2 μ) : ‖A u‖ ≤ (4 * C) * ‖u‖ := calc
    ‖A u‖ ≤ sourceXNorm μ H f W (A u) := (sourceXNorm_bounds hH hf hW hpos _).1
    _ ≤ (2 * C) * sourceXNorm μ H f W u := hbound u
    _ ≤ (2 * C) * (2 * ‖u‖) :=
      mul_le_mul_of_nonneg_left (sourceXNorm_bounds hH hf hW hpos u).2
        (mul_nonneg (by norm_num) hC)
    _ = (4 * C) * ‖u‖ := by ring
  exact ⟨A.mkContinuous (4 * C) hA, hrep, hbound,
    A.mkContinuous_norm_le (mul_nonneg (by norm_num) hC) hA⟩

/-- A represented error preserves Hermitian coordinates when it sends Hermitian
decoded fields to jointly Hermitian representatives and the weight is even. -/
theorem mapsTo_jointHermitianSubspace_of_sourceDecode_ae
    {ν : Measure ℝ}
    (hpos : ∀ᵐ z ∂ν.prod (volume : Measure Space), 0 < H z.1 ∧ H z.1 < 1 ∧ 0 < W z)
    (heven : ∀ᵐ z ∂ν.prod (volume : Measure Space), W (z.1, -z.2) = W z)
    {A : Lp ℂ 2 (ν.prod (volume : Measure Space)) →
      Lp ℂ 2 (ν.prod (volume : Measure Space))}
    {E : Lp ℂ 2 (ν.prod (volume : Measure Space)) → ℝ × Space → ℂ}
    (hrep : ∀ u, sourceDecode H f W (A u) =ᵐ[ν.prod volume] E u)
    (hE : ∀ u : Lp ℂ 2 (ν.prod (volume : Measure Space)), joint_hermitian_ae (ν.prod volume) (sourceDecode H f W u) →
      joint_hermitian_ae (ν.prod volume) (E u)) :
    MapsTo A (jointHermitianSubspace ν) (jointHermitianSubspace ν) := by
  intro u hu
  have hin := ((mem_jointHermitianSubspace_iff u).mp hu).sourceDecode
    (H := H) (f := f) heven
  have hout := (hE u hin).congr (hrep u).symm
  exact (mem_jointHermitianSubspace_iff (A u)).mpr
    ((hout.sourceEncode heven).congr (sourceEncode_decode_ae hpos))

/-- The unprojected third-order profile used for the terminal error in (9.43). -/
@[expose] noncomputable def terminalErrorHighProfile (H f : ℝ → ℝ)
    (F : ℝ × Space → ℂ) (z : ℝ × Space) : ℂ :=
  sourceTimeWeight H z.1 • (Real.exp (f z.1) * (H z.1 ^ 20 * japaneseBracket z.2 ^ 3)) • F z

/-- The exact comparison profile in (9.32), with the inverse-order factor and the full exponential
weight. -/
@[expose] noncomputable def joinedErrorProfile (H f : ℝ → ℝ)
    (F : ℝ × Space → ℂ) (z : ℝ × Space) : ℂ :=
  sourceTimeWeight H z.1 •
    (Real.exp (f z.1) * ((japaneseBracket z.2)⁻¹ * d4 (H z.1) (japaneseBracket z.2))) • F z

private theorem norm_sourceX0Profile_le_fullExp (F : ℝ × Space → ℂ) (z : ℝ × Space)
    (hW₀ : 0 ≤ W z) (hW₁ : W z ≤ Real.exp (f z.1)) :
    ‖sourceX0Profile H W F z‖ ≤
      ‖sourceX0Profile H (fun z ↦ Real.exp (f z.1)) F z‖ := by
  have hInv := (inv_nonneg.mpr (japaneseBracket_pos z.2).le)
  simp only [sourceX0Profile, norm_smul, Real.norm_of_nonneg (mul_nonneg hW₀ hInv),
    Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) hInv)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW₁ hInv) (norm_nonneg _))
    (norm_nonneg _)

private theorem norm_sourceHighProfile_le_terminalErrorHighProfile
    (F : ℝ × Space → ℂ) (z : ℝ × Space) :
    ‖sourceHighProfile H f F z‖ ≤ ‖terminalErrorHighProfile H f F z‖ := by
  by_cases hz : z ∈ sourceHighSet H
  · rw [sourceHighProfile, Set.indicator_of_mem hz]
    rfl
  · rw [sourceHighProfile, Set.indicator_of_notMem hz, norm_zero]
    exact norm_nonneg _

private theorem inv_mul_d4_eq (H : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    lam⁻¹ * d4 H lam = lam⁻¹ + H ^ 20 * lam ^ 3 := by
  unfold d4
  field_simp [hlam.ne']

/-- The full-exponential inverse-order profile is dominated by the exact
commutator comparison profile. -/
theorem norm_fullExp_sourceX0Profile_le_joinedErrorProfile
    (F : ℝ × Space → ℂ) (z : ℝ × Space) :
    ‖sourceX0Profile H (fun z ↦ Real.exp (f z.1)) F z‖ ≤ ‖joinedErrorProfile H f F z‖ := by
  have hInv := inv_nonneg.mpr (japaneseBracket_pos z.2).le
  have h₃ : 0 ≤ H z.1 ^ 20 * japaneseBracket z.2 ^ 3 :=
    mul_nonneg (Even.pow_nonneg (show Even (20 : ℕ) from ⟨10, rfl⟩) _)
      (pow_nonneg (japaneseBracket_pos z.2).le _)
  simp only [sourceX0Profile, joinedErrorProfile, inv_mul_d4_eq _ (japaneseBracket_pos z.2),
    norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) hInv),
    Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (add_nonneg hInv h₃))]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h₃) (Real.exp_nonneg _)) (norm_nonneg _))
    (norm_nonneg _)

/-- The full-exponential unprojected third-order profile is dominated by the
exact commutator comparison profile. -/
theorem norm_terminalErrorHighProfile_le_joinedErrorProfile
    (F : ℝ × Space → ℂ) (z : ℝ × Space) :
    ‖terminalErrorHighProfile H f F z‖ ≤ ‖joinedErrorProfile H f F z‖ := by
  have hInv := inv_nonneg.mpr (japaneseBracket_pos z.2).le
  have h₃ : 0 ≤ H z.1 ^ 20 * japaneseBracket z.2 ^ 3 :=
    mul_nonneg (Even.pow_nonneg (show Even (20 : ℕ) from ⟨10, rfl⟩) _)
      (pow_nonneg (japaneseBracket_pos z.2).le _)
  simp only [terminalErrorHighProfile, joinedErrorProfile, inv_mul_d4_eq _ (japaneseBracket_pos z.2),
    norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) h₃),
    Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (add_nonneg hInv h₃))]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hInv) (Real.exp_nonneg _)) (norm_nonneg _))
    (norm_nonneg _)

/-- Nonnegative active increments make the scheduled plus weight no larger
than the full exponential. -/
theorem sourcePlusWeight_le_exp_sourceFullExponent
    (levels : ℝ → Finset ℕ) (K : ℕ → ℝ) (Δ : ℕ → ℝ → ℝ)
    (F₀ H : ℝ → ℝ) (C : ℝ) (z : ℝ × Space) (hΔ : ∀ i ∈ levels z.1, 0 ≤ Δ i z.1) :
    sourcePlusWeight levels K Δ F₀ H C z ≤ Real.exp (sourceFullExponent levels Δ F₀ z.1) := by
  rw [sourcePlusWeight, thresholdWeightPlus, thresholdWeight, sourceFullExponent]
  apply Real.exp_le_exp.mpr
  apply add_le_add_right
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ hi ↦ (mem_thresholdLevels.mp hi).1)
    (fun i hi _ ↦ hΔ i hi)

/-- Eq:join-error, with its (X_0) input bound, yields the commutator
operator on the weighted source coordinates. -/
theorem exists_sourceJoinedError
    (hH : Measurable H) (hf : Measurable f) (hW : Measurable W)
    (hpos : ∀ᵐ z ∂μ, 0 < H z.1 ∧ H z.1 < 1 ∧ 0 < W z)
    (hWle : ∀ᵐ z ∂μ, W z ≤ Real.exp (f z.1))
    (E : Lp ℂ 2 μ → ℝ × Space → ℂ) {aStar C : ℝ} (hC : 0 ≤ C)
    (hstart : 0 < H aStar ∧ H aStar ≤ 1)
    (hE : ∀ u, AEStronglyMeasurable (E u) μ)
    (hadd : ∀ u v, E (u + v) =ᵐ[μ] E u + E v)
    (hsmul : ∀ (r : ℝ) u, E (r • u) =ᵐ[μ] r • E u)
    (hmem : ∀ u, MemLp (joinedErrorProfile H f (E u)) 2 μ)
    (hbound : ∀ u, lpNorm (joinedErrorProfile H f (E u)) 2 μ ≤
      (C * (Real.log ((H aStar)⁻¹)) ^ (-(3 / 4 : ℝ))) * sourceX0 μ H W (sourceDecode H f W u)) :
    ∃ A : Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ,
      (∀ u, sourceDecode H f W (A u) =ᵐ[μ] E u) ∧
      (∀ u, sourceXNorm μ H f W (A u) ≤
        (2 * (C * (Real.log ((H aStar)⁻¹)) ^ (-(3 / 4 : ℝ)))) * sourceXNorm μ H f W u) ∧
      ‖A‖ ≤ 4 * (C * (Real.log ((H aStar)⁻¹)) ^ (-(3 / 4 : ℝ))) := by
  have hrate := mul_nonneg hC
    (Real.rpow_nonneg (Real.log_nonneg ((one_le_inv₀ hstart.1).mpr hstart.2)) (-(3 / 4 : ℝ)))
  have hX (u : Lp ℂ 2 μ) : lpNorm (joinedErrorProfile H f (E u)) 2 μ ≤
      (C * (Real.log ((H aStar)⁻¹)) ^ (-(3 / 4 : ℝ))) * sourceXNorm μ H f W u :=
    (hbound u).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right lpNorm_nonneg) hrate)
  refine exists_sourceEncodedError hH hf hW hpos E
    (fun u ↦ joinedErrorProfile H f (E u)) (fun u ↦ joinedErrorProfile H f (E u))
    hrate hE hadd hsmul hmem hmem ?_ ?_ hX hX
  · intro u
    filter_upwards [hpos, hWle] with z hz hle
    exact (norm_sourceX0Profile_le_fullExp (E u) z hz.2.2.le hle).trans
      (norm_fullExp_sourceX0Profile_le_joinedErrorProfile (E u) z)
  · exact fun u ↦ Eventually.of_forall fun z ↦
      (norm_sourceHighProfile_le_terminalErrorHighProfile (E u) z).trans
        (norm_terminalErrorHighProfile_le_joinedErrorProfile (E u) z)

/-- The two unprojected full-exponential estimates for the terminal potential error give a
source-coordinate operator with bound `2 C H(aStar)^2`. -/
theorem exists_sourceTerminalError
    (hH : Measurable H) (hf : Measurable f) (hW : Measurable W)
    (hpos : ∀ᵐ z ∂μ, 0 < H z.1 ∧ H z.1 < 1 ∧ 0 < W z)
    (hWle : ∀ᵐ z ∂μ, W z ≤ Real.exp (f z.1))
    (E : Lp ℂ 2 μ → ℝ × Space → ℂ) {aStar C : ℝ} (hC : 0 ≤ C)
    (hE : ∀ u, AEStronglyMeasurable (E u) μ)
    (hadd : ∀ u v, E (u + v) =ᵐ[μ] E u + E v)
    (hsmul : ∀ (r : ℝ) u, E (r • u) =ᵐ[μ] r • E u)
    (hmem₀ : ∀ u, MemLp (sourceX0Profile H (fun z ↦ Real.exp (f z.1)) (E u)) 2 μ)
    (hmem₃ : ∀ u, MemLp (terminalErrorHighProfile H f (E u)) 2 μ)
    (hbound₀ : ∀ u, lpNorm (sourceX0Profile H (fun z ↦ Real.exp (f z.1)) (E u)) 2 μ ≤
      (C * H aStar ^ 2) * sourceXNorm μ H f W u)
    (hbound₃ : ∀ u, lpNorm (terminalErrorHighProfile H f (E u)) 2 μ ≤
      (C * H aStar ^ 2) * sourceXNorm μ H f W u) :
    ∃ A : Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ,
      (∀ u, sourceDecode H f W (A u) =ᵐ[μ] E u) ∧
      (∀ u, sourceXNorm μ H f W (A u) ≤
        (2 * (C * H aStar ^ 2)) * sourceXNorm μ H f W u) ∧
      ‖A‖ ≤ 4 * (C * H aStar ^ 2) := by
  refine exists_sourceEncodedError hH hf hW hpos E
    (fun u ↦ sourceX0Profile H (fun z ↦ Real.exp (f z.1)) (E u))
    (fun u ↦ terminalErrorHighProfile H f (E u)) (mul_nonneg hC (sq_nonneg _))
    hE hadd hsmul hmem₀ hmem₃ ?_ ?_ hbound₀ hbound₃
  · intro u
    filter_upwards [hpos, hWle] with z hz hle
    exact norm_sourceX0Profile_le_fullExp (E u) z hz.2.2.le hle
  · exact fun u ↦ Eventually.of_forall (norm_sourceHighProfile_le_terminalErrorHighProfile (E u))

section Correction

variable {ν : Measure ℝ}

local notation "ρ" => ν.prod (volume : Measure Space)
local notation "X" => Lp ℂ 2 (ν.prod (volume : Measure Space))

/-- The weighted commutator and terminal estimates supply both inputs to
`sourceNeumann`. The correction satisfies the source equation almost everywhere
on decoded representatives. If both errors preserve Hermitian representatives
and the source weight is even, the correction preserves the Hermitian subspace. -/
theorem exists_sourceNeumann_of_joinedErrors
    (hH : Measurable H) (hf : Measurable f) (hW : Measurable W)
    (hpos : ∀ᵐ z ∂ρ, 0 < H z.1 ∧ H z.1 < 1 ∧ 0 < W z)
    (hWle : ∀ᵐ z ∂ρ, W z ≤ Real.exp (f z.1))
    (E₁ E₂ : X → ℝ × Space → ℂ) {aStar C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hstart : 0 < H aStar ∧ H aStar ≤ 1)
    (hE₁ : ∀ u, AEStronglyMeasurable (E₁ u) ρ)
    (hE₂ : ∀ u, AEStronglyMeasurable (E₂ u) ρ)
    (hadd₁ : ∀ u v, E₁ (u + v) =ᵐ[ρ] E₁ u + E₁ v)
    (hadd₂ : ∀ u v, E₂ (u + v) =ᵐ[ρ] E₂ u + E₂ v)
    (hsmul₁ : ∀ (r : ℝ) u, E₁ (r • u) =ᵐ[ρ] r • E₁ u)
    (hsmul₂ : ∀ (r : ℝ) u, E₂ (r • u) =ᵐ[ρ] r • E₂ u)
    (hmem₁ : ∀ u, MemLp (joinedErrorProfile H f (E₁ u)) 2 ρ)
    (hmem₂₀ : ∀ u, MemLp (sourceX0Profile H (fun z ↦ Real.exp (f z.1)) (E₂ u)) 2 ρ)
    (hmem₂₃ : ∀ u, MemLp (terminalErrorHighProfile H f (E₂ u)) 2 ρ)
    (hbound₁ : ∀ u, lpNorm (joinedErrorProfile H f (E₁ u)) 2 ρ ≤
      (C₁ * (Real.log ((H aStar)⁻¹)) ^ (-(3 / 4 : ℝ))) * sourceX0 ρ H W (sourceDecode H f W u))
    (hbound₂₀ : ∀ u, lpNorm (sourceX0Profile H (fun z ↦ Real.exp (f z.1)) (E₂ u)) 2 ρ ≤
      (C₂ * H aStar ^ 2) * sourceXNorm ρ H f W u)
    (hbound₂₃ : ∀ u, lpNorm (terminalErrorHighProfile H f (E₂ u)) 2 ρ ≤
      (C₂ * H aStar ^ 2) * sourceXNorm ρ H f W u)
    (hsmall : 2 * (C₁ * (Real.log ((H aStar)⁻¹)) ^ (-(3 / 4 : ℝ))) +
      2 * (C₂ * H aStar ^ 2) ≤ 1 / 2) :
    ∃ R : X →L[ℝ] X,
      (∀ F : X, sourceDecode H f W (R F) =ᵐ[ρ]
        sourceDecode H f W F - (E₁ (R F) + E₂ (R F))) ∧
      (∀ F, sourceXNorm ρ H f W (R F) ≤ 2 * sourceXNorm ρ H f W F) ∧
      ‖R‖ ≤ 4 ∧
      ((∀ᵐ z ∂ρ, W (z.1, -z.2) = W z) →
        (∀ u : X, joint_hermitian_ae ρ (sourceDecode H f W u) → joint_hermitian_ae ρ (E₁ u)) →
        (∀ u : X, joint_hermitian_ae ρ (sourceDecode H f W u) → joint_hermitian_ae ρ (E₂ u)) →
        MapsTo R (jointHermitianSubspace ν) (jointHermitianSubspace ν)) := by
  obtain ⟨A₁, hrep₁, h₁, _⟩ :=
    exists_sourceJoinedError hH hf hW hpos hWle E₁ hC₁ hstart hE₁ hadd₁ hsmul₁ hmem₁ hbound₁
  obtain ⟨A₂, hrep₂, h₂, _⟩ :=
    exists_sourceTerminalError hH hf hW hpos hWle E₂ hC₂ hE₂ hadd₂ hsmul₂
      hmem₂₀ hmem₂₃ hbound₂₀ hbound₂₃
  let R := sourceNeumann hH hf hW hpos A₁.toLinearMap A₂.toLinearMap h₁ h₂ hsmall
  refine ⟨R, ?_, sourceXNorm_sourceNeumann_le hH hf hW hpos _ _ h₁ h₂ hsmall,
    norm_sourceNeumann_le hH hf hW hpos _ _ h₁ h₂ hsmall, ?_⟩
  · intro F
    have heq : R F = F - (A₁ (R F) + A₂ (R F)) :=
      sourceNeumann_apply_eq_sub hH hf hW hpos _ _ h₁ h₂ hsmall F
    conv_lhs => rw [heq]
    refine (sourceDecode_sub_ae F (A₁ (R F) + A₂ (R F))).trans ?_
    filter_upwards [Lp.coeFn_add (A₁ (R F)) (A₂ (R F)), hrep₁ (R F), hrep₂ (R F)]
      with z hsum hz₁ hz₂
    simp only [Pi.sub_apply, Pi.add_apply, sourceDecode, hsum, smul_add] at hz₁ hz₂ ⊢
    rw [hz₁, hz₂]
  · intro heven hherm₁ hherm₂
    exact sourceNeumann_mapsTo_jointHermitianSubspace hH hf hW hpos _ _ h₁ h₂ hsmall
      (mapsTo_jointHermitianSubspace_of_sourceDecode_ae hpos heven hrep₁ hherm₁)
      (mapsTo_jointHermitianSubspace_of_sourceDecode_ae hpos heven hrep₂ hherm₂)

end Correction

end NLW
