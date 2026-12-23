module

public import NLW.Acoustic.FiniteNonlinearTame
public import NLW.Acoustic.FinitePhysicalInitialEnergyLimit
public import NLW.Acoustic.FinitePhysicalTrialEnergyLimit
public import NLW.Acoustic.FinitePhysicalLimitWords
public import NLW.Acoustic.FinitePhysicalCapCoercivity
import all NLW.Acoustic.FinitePhysicalCapCoercivity
import Mathlib.Topology.Order.Bornology
import all NLW.Acoustic.FiniteTrialUniformCoefficients
import all NLW.Acoustic.FiniteTrialRhs
import all NLW.Acoustic.FiniteTrialNormalVelocity
import all NLW.Acoustic.FiniteNonlinearTame
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.ShiftedTorusContinuation

/-! # Tame coefficient and energy bounds for finite physical trials

For a fixed background on a finite slab, the differentiated Galerkin energy
has a rate bound linear in one plus the energy, with the state dependence
restricted to a compact admissible range and the order-`m - 1` word bound.
The proof uses a mixed sup/L² chain rule, the rotationally corrected flux
splitting, and a separate coercive solve for the top velocity words.

Weak lower semicontinuity transfers the bound to a convergent Galerkin limit.
The horizon application assumes that such approximations with the common
range and lower norm controls are available; it does not construct them on
arbitrary physical evolution intervals.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Matrix NNReal Topology

local notation "X" => OuterTorus × UnitSphere
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "V" => shiftedAcousticTrial
local notation "D" => shiftedAcousticTrialTangentialDeriv
local notation "W" => graphTangentialWord
local notation "μ" => outerTransverseMeasure
local notation "P" => continuousMatrixMultiplier (ν := outerTransverseMeasure)

/-- Appendix B.2: for the actual substituted coefficients, the uniform word bound and the
coefficient of the linear L² bound can be chosen before the top state norm and the Galerkin cutoff.
-/
theorem exists_finiteAcousticTrialCoefficientWord_tame
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ)
    {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    {G : FiniteAcousticCoefficientTuple → F} (hG : ContDiff ℝ ∞ G)
    {J : ℝ} (hJ : 4 ≤ J) {m k : ℕ} (hk : m / 2 + 4 ≤ k)
    (background : ℝ → C(X, FiniteAcousticBackground)) (L Bsup : ℝ) (B₂ : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (N : ℕ) (p : ℝ × V N),
      (∀ x, finiteAcousticTrialPoint N background p x ∈ K) →
      shiftedProjectedWordNorm J k p.2 ≤ L →
      (∀ v : List Letter, v.length ≤ m → Continuous (finiteTrialWord J v (background p.1))) →
      (∀ (v : List Letter) (j : Letter) (x : X), v.length < m →
        DifferentiableAt ℝ (fun s => finiteTrialWord J v (background p.1)
          (finiteTrialFlow J j s x)) 0) →
      (∀ v : List Letter, v.length ≤ m →
        eLpNorm (finiteTrialWord J v (background p.1)) 2 μ ≤ (B₂ : ℝ≥0∞)) →
      (∀ v : List Letter, v.length ≤ m / 2 → ∀ x, ‖finiteTrialWord J v (background p.1) x‖ ≤ Bsup) →
      let a := G ∘ finiteAcousticPointCoefficients mode ε α ℓ δ γ ∘
        finiteAcousticTrialPoint N background p
      (∀ w : List Letter, w.length ≤ m → eLpNorm (finiteTrialWord J w a) 2 μ ≤
        (C : ℝ≥0∞) * max 1 ((B₂ : ℝ≥0∞) + 6 * ENNReal.ofReal (shiftedProjectedWordNorm J m p.2))) ∧
      (∀ w : List Letter, w.length ≤ m / 2 → ∀ x, ‖finiteTrialWord J w a x‖ ≤ (C : ℝ)) := by
  classical
  let S := 536 * √(4 * Real.pi * J ^ 2)
  let B := max 1 (max Bsup (S * L))
  let words := graphWordsThrough Letter m
  have hf := hG.comp_contDiffOn (contDiffOn_finiteAcousticPointCoefficients mode hε α ℓ δ γ)
  have hword (w : ↥words) := exists_eLpNorm_finiteTrialWord_comp_le
    (isOpen_finiteAcousticPointDomain mode hε α ℓ γ) hK hKU hf
    (low := m / 2) (by omega) w.val (mem_graphWordsThrough.mp w.property)
    (show 1 ≤ B from le_max_left _ _)
  choose C hC using hword
  let A := words.attach.sup C
  refine ⟨A, ?_⟩
  intro N p hp hL hbc hbd hb₂ hbSup
  let u := finiteAcousticTrialPoint N background p
  let z (v : List Letter) := W (D N J) v p.2
  let g (v : List Letter) := shiftedAcousticTrialArrayLift N (z v)
  have hsplit (v : List Letter) (hv : v.length ≤ m) :
      finiteTrialWord J v u = fun x => (finiteTrialWord J v (background p.1) x, g v x) :=
    funext (finiteTrialWord_trialPoint N J v background p (fun r j x hr => hbd r j x (hr.trans_le hv)))
  have hc (v : List Letter) (hv : v.length ≤ m) : Continuous (finiteTrialWord J v u) := by
    rw [hsplit v hv]
    exact (hbc v hv).prodMk (g v).continuous
  have hd (v : List Letter) (j : Letter) (x : X) (hv : v.length < m) :
      DifferentiableAt ℝ (fun s => finiteTrialWord J v u (finiteTrialFlow J j s x)) 0 := by
    rw [hsplit v hv.le]
    apply (hbd v j x hv).prodMk
    have ha : HasDerivAt (fun s => g v (finiteTrialFlow J j s x)) (g (j :: v) x) 0 := by
      apply hasDerivAt_pi.mpr
      intro i
      exact (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_shiftedAcousticTrialLift N J j (z v) i)
    exact ha.differentiableAt
  let M := (B₂ : ℝ≥0∞) + 6 * ENNReal.ofReal (shiftedProjectedWordNorm J m p.2)
  have h₂ (v : List Letter) (hv : v.length ≤ m) : eLpNorm (finiteTrialWord J v u) 2 μ ≤ M := by
    rw [hsplit v hv]
    exact (eLpNorm_prodMk_le (hbc v hv) (g v).continuous).trans
      (add_le_add (hb₂ v hv) ((eLpNorm_trialArrayLift_le (z v)).trans
        (mul_le_mul_right (ENNReal.ofReal_le_ofReal (norm_shifted_projected_word_le_word_norm hv p.2)) _)))
  have hSup (v : List Letter) (hv : v.length ≤ m / 2) (x : X) : ‖finiteTrialWord J v u x‖ ≤ B := by
    rw [hsplit v (by omega)]
    apply max_le
    · exact (hbSup v hv x).trans ((le_max_left _ _).trans (le_max_right _ _))
    · have hle := (shifted_projected_word_norm_mono J (show v.length + 4 ≤ k by omega) p.2).trans hL
      exact (norm_shiftedAcousticTrialArrayLift_word_apply_le hJ v p.2 x).trans
        ((mul_le_mul_of_nonneg_left hle (show 0 ≤ S by dsimp [S]; positivity)).trans
          ((le_max_right _ _).trans (le_max_right _ _)))
  have hA (w : ↥words) : C w ≤ A := Finset.le_sup (Finset.mem_attach words w)
  have hest (w : ↥words) := hC w J u (fun x _ => hp x) hc hd M h₂ hSup
  constructor
  · intro w hw
    let v : ↥words := ⟨w, mem_graphWordsThrough.mpr hw⟩
    exact (hest v).1.trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr (hA v)) _)
  · intro w hw x
    let v : ↥words := ⟨w, mem_graphWordsThrough.mpr (by omega)⟩
    exact ((hest v).2 hw x).trans (NNReal.coe_le_coe.mpr (hA v))

private theorem exists_matrix_word_family_mixed
    (N : ℕ) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ J : ℝ)
    (m : ℕ) (B : ℝ → C(X, FiniteAcousticBackground)) (p : ℝ × V N)
    (hp : ∀ x, finiteAcousticTrialPoint N B p x ∈ finiteAcousticPointDomain mode ε α ℓ γ)
    (hb : ∀ w : List Letter, w.length ≤ m → Continuous (finiteTrialWord J w (B p.1)))
    (hd : ∀ (w : List Letter) (j : Letter) (x : X), w.length < m → DifferentiableAt ℝ
      (fun s => finiteTrialWord J w (B p.1) (finiteTrialFlow J j s x)) 0)
    {G : FiniteAcousticCoefficientTuple → (Fin 6 → Fin 6 → ℝ)} (hG : ContDiff ℝ ∞ G)
    (l b : ℝ≥0)
    (h₂ : ∀ w : List Letter, w.length ≤ m →
      eLpNorm (finiteTrialWord J w (G ∘ finiteAcousticPointCoefficients mode ε α ℓ δ γ ∘
        finiteAcousticTrialPoint N B p)) 2 μ ≤ (b : ℝ≥0∞))
    (hSup : ∀ w : List Letter, w.length ≤ m / 2 → ∀ x,
      ‖finiteTrialWord J w (G ∘ finiteAcousticPointCoefficients mode ε α ℓ δ γ ∘
        finiteAcousticTrialPoint N B p) x‖ ≤ (l : ℝ)) :
    ∃ A : List Letter → C(X, Fin 6 → Fin 6 → ℝ),
      (∀ x, A [] x = G (finiteAcousticPointCoefficients mode ε α ℓ δ γ (finiteAcousticTrialPoint N B p x))) ∧
      (∀ w : List Letter, w.length < m → ∀ j,
        HasShiftedCoefficientDeriv J j (P (A w)) (P (A (j :: w)))) ∧
      (∀ w : List Letter, w.length ≤ m / 2 → ‖A w‖ ≤ (l : ℝ)) ∧
      ∀ w : List Letter, w.length ≤ m → ∀ i j, ‖shiftedCoefficientEntryL2 (A w) i j‖ ≤ (b : ℝ) := by
  classical
  obtain ⟨A, hA, hder⟩ :=
    exists_hasShiftedCoefficientDeriv_finiteAcousticTrial N mode hε α ℓ δ γ hG J m B p hp hb hd
  let F (w : List Letter) : C(X, Fin 6 → Fin 6 → ℝ) := if hw : w.length ≤ m then A w hw else 0
  have hF (w : List Letter) (hw : w.length ≤ m) : F w = A w hw := dite_eq_left hw
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hF [] (Nat.zero_le _)]
    exact congrFun (hA [] (Nat.zero_le m)) x
  · intro w hw j
    rw [hF w hw.le, hF (j :: w) hw]
    exact hder w hw j
  · intro w hw
    rw [hF w (by omega)]
    apply (ContinuousMap.norm_le _ l.coe_nonneg).2
    intro x
    rw [congrFun (hA w (by omega)) x]
    exact hSup w hw x
  · intro w hw i j
    apply norm_shiftedCoefficientEntryL2_le _ _ _ b
    rw [hF w hw, hA w hw]
    exact h₂ w hw

/-- Appendix B.2: actual trial mass, lower and flux words have bounded low jets and linearly bounded
high jets. The projected additive forcing satisfies the same linear bound. -/
theorem exists_finiteAcousticTrialMatrixWords_tame
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ)
    {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    {J : ℝ} (hJ : 4 ≤ J) {m k : ℕ} (hk : m / 2 + 4 ≤ k)
    (B : ℝ → C(X, FiniteAcousticBackground)) (L Bsup : ℝ) (B₂ : ℝ≥0) :
    ∃ l b f : ℝ≥0, ∀ (N : ℕ) (p : ℝ × V N),
      (∀ x, finiteAcousticTrialPoint N B p x ∈ K) →
      shiftedProjectedWordNorm J k p.2 ≤ L →
      (∀ v : List Letter, v.length ≤ m → Continuous (finiteTrialWord J v (B p.1))) →
      (∀ (v : List Letter) (j : Letter) (x : X), v.length < m →
        DifferentiableAt ℝ (fun s => finiteTrialWord J v (B p.1) (finiteTrialFlow J j s x)) 0) →
      (∀ v : List Letter, v.length ≤ m → eLpNorm (finiteTrialWord J v (B p.1)) 2 μ ≤ (B₂ : ℝ≥0∞)) →
      (∀ v : List Letter, v.length ≤ m / 2 → ∀ x, ‖finiteTrialWord J v (B p.1) x‖ ≤ Bsup) →
      let C := finiteAcousticTrialCoefficients N mode hε α ℓ δ γ B p
      let R : ℝ := 1 + shiftedProjectedWordNorm J m p.2
      Nonempty (FiniteAcousticTrialMatrixWords J m l ((b : ℝ) * R) C) ∧
        shiftedProjectedWordNorm J m (finiteAcousticTrialProjectedSource N C) ≤ (f : ℝ) * R := by
  classical
  have hmatrix (i : MatrixComponent) := exists_finiteAcousticTrialCoefficientWord_tame
    mode hε α ℓ δ γ hK hKU (contDiff_trialMatrixComponent i) hJ hk B L Bsup B₂
  choose C hC using hmatrix
  let b := Finset.univ.sup C
  have hb (i : MatrixComponent) : C i ≤ b := Finset.le_sup (Finset.mem_univ i)
  obtain ⟨s, hs⟩ := exists_finiteAcousticTrialCoefficientWord_tame mode hε α ℓ δ γ hK hKU
    (contDiff_snd.snd.snd : ContDiff ℝ ∞ (fun y : FiniteAcousticCoefficientTuple => y.2.2.2))
    hJ hk B L Bsup B₂
  let q : ℝ≥0 := 7 + B₂
  let f₀ : ℝ := √(graphWordsThrough Letter m).card * √6 * (s * q : ℝ≥0)
  have hf₀ : 0 ≤ f₀ := by dsimp only [f₀]; positivity
  refine ⟨b, b * q, ⟨f₀,hf₀⟩, fun N p hp hL hbc hbd hb₂ hbSup => ?_⟩
  dsimp only
  let U := shiftedProjectedWordNorm J m p.2
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  let R : ℝ≥0 := ⟨1 + U, by positivity⟩
  have hR : max 1 ((B₂ : ℝ≥0∞) + 6 * ENNReal.ofReal U) ≤ ((q * R : ℝ≥0) : ℝ≥0∞) := by
    have hh : max 1 (B₂ + 6 * U.toNNReal) ≤ q * R := by
      apply NNReal.coe_le_coe.mp
      push_cast
      rw [Real.coe_toNNReal U hU]
      change max 1 ((B₂ : ℝ) + 6 * U) ≤ (7 + (B₂ : ℝ)) * (1 + U)
      have hbU := mul_nonneg B₂.coe_nonneg hU
      exact max_le (by linarith only [hbU, hU, B₂.coe_nonneg])
        (by linarith only [hbU, hU, B₂.coe_nonneg])
    simpa only [ENNReal.coe_max, ENNReal.coe_one, ENNReal.coe_add, ENNReal.coe_mul,
      ENNReal.coe_ofNat, ENNReal.ofReal] using ENNReal.coe_le_coe.mpr hh
  have hpU (x : X) := hKU (hp x)
  have hA (i : MatrixComponent) := hC i N p hp hL hbc hbd hb₂ hbSup
  have hW (i : MatrixComponent) := exists_matrix_word_family_mixed N mode hε α ℓ δ γ J m B p hpU hbc hbd
    (contDiff_trialMatrixComponent i) b (b * q * R)
    (fun w hw => ((hA i).1 w hw).trans (by
      push_cast
      rw [mul_assoc]
      exact mul_le_mul' (ENNReal.coe_le_coe.mpr (hb i)) (by push_cast at hR; exact hR)))
    (fun w hw x => ((hA i).2 w hw x).trans (NNReal.coe_le_coe.mpr (hb i)))
  choose A hzero hder hlo hhi using hW
  let C₀ := finiteAcousticTrialCoefficients N mode hε α ℓ δ γ B p
  have he (x : X) :
      (C₀.1 x, fun j => C₀.2.1 j x, C₀.2.2.1 x, C₀.2.2.2 x) =
        finiteAcousticPointCoefficients mode ε α ℓ δ γ (finiteAcousticTrialPoint N B p x) :=
    finiteAcousticTrialCoefficients_apply N mode hε α ℓ δ γ B hpU x
  refine ⟨⟨{ mass := A none, lower := A (some none), flux := fun j => A (some (some j))
             mass_nil := ?_, lower_nil := ?_, flux_nil := ?_, deriv := ?_, low := ?_, l2 := ?_ }⟩, ?_⟩
  · exact ContinuousMap.ext fun x => (hzero none x).trans (congrArg Prod.fst (he x)).symm
  · exact ContinuousMap.ext fun x => (hzero (some none) x).trans
      (congrArg (fun y : FiniteAcousticCoefficientTuple => y.2.2.1) (he x)).symm
  · intro j
    exact ContinuousMap.ext fun x => (hzero (some (some j)) x).trans
      (congrArg (fun y : FiniteAcousticCoefficientTuple => y.2.1 j) (he x)).symm
  · exact fun w hw j => ⟨hder none w hw j, hder (some none) w hw j, fun i => hder (some (some i)) w hw j⟩
  · exact fun w hw => ⟨hlo none w hw, hlo (some none) w hw, fun i => hlo (some (some i)) w hw⟩
  · intro w hw i j
    have hcast : ((b * q * R : ℝ≥0) : ℝ) = ((b * q : ℝ≥0) : ℝ) * (1 + U) := NNReal.coe_mul _ _
    exact ⟨(hhi none w hw i j).trans_eq hcast, (hhi (some none) w hw i j).trans_eq hcast,
      fun k => (hhi (some (some k)) w hw i j).trans_eq hcast⟩
  · have hs₀ : ⇑C₀.2.2.2 =
        (fun y : FiniteAcousticCoefficientTuple => y.2.2.2) ∘ finiteAcousticPointCoefficients mode ε α ℓ δ γ ∘
          finiteAcousticTrialPoint N B p := by
      funext x
      exact congrArg (fun y : FiniteAcousticCoefficientTuple => y.2.2.2) (he x)
    obtain ⟨hSc, hSd⟩ := trialSource_words N mode hε α ℓ δ γ J m B p hpU hbc hbd
    have hh := norm_projected_source_of_source_words J m N C₀ (s * q * R) hSc hSd
      (fun w hw => by
        rw [hs₀]
        refine ((hs N p hp hL hbc hbd hb₂ hbSup).1 w hw).trans ?_
        push_cast
        rw [mul_assoc]
        exact mul_le_mul_right (by push_cast at hR; exact hR) _)
    change _ ≤ f₀ * (1 + U)
    rw [NNReal.coe_mul (s * q) R] at hh
    change _ ≤ √(graphWordsThrough Letter m).card * (√6 * (↑(s * q : ℝ≥0) * (1 + U))) at hh
    exact hh.trans_eq (by dsimp only [f₀]; ring)

local notation "H" => L2Array (Fin 6) μ

/-- The commuted forcing for the actual projected equation is linear in the
high state and velocity norms when the complementary low norms are bounded.
The flux words include the correction for the rotational Lie brackets. -/
theorem norm_finiteAcousticTrialCommutedSource_tame_le
    {N m k : ℕ} {J : ℝ} (hJ : 4 ≤ J) (hm : 10 ≤ m) (hk : m / 2 + 5 ≤ k)
    (Ω : ℝ × ℝ) {C : FiniteAcousticSectionCoefficients} (u v : V N)
    (he : FiniteAcousticProjectedEquation N J Ω C u v)
    {l b f L : ℝ} (hl : 0 ≤ l) (hb : 0 ≤ b) (_hf : 0 ≤ f) (_hL : 0 ≤ L)
    (A : FiniteAcousticTrialMatrixWords J m l (b * (1 + shiftedProjectedWordNorm J m u)) C)
    (hF : shiftedProjectedWordNorm J m (finiteAcousticTrialProjectedSource N C) ≤
      f * (1 + shiftedProjectedWordNorm J m u))
    (hul : shiftedProjectedWordNorm J k u ≤ L)
    (hvl : shiftedProjectedWordNorm J (m / 2 + 4) v ≤ L) :
    let E := 536 * √(4 * Real.pi * J ^ 2)
    let α := (1 + shiftedTrialFluxBracketBound J) ^ (m / 2) * finiteAcousticClockNormBound Ω
    let β := (1 + shiftedTrialFluxBracketBound J) ^ m * finiteAcousticClockNormBound Ω
    ∀ w : List Letter, w.length ≤ m →
      ‖finiteAcousticTrialCommutedSource N J Ω C u v w‖ ≤
        (f + (2 : ℝ) ^ m * (36 * (α * l) + 252 * (β * b) * E * L)) *
          (1 + shiftedProjectedWordNorm J m u) +
        ((2 : ℝ) ^ m * (6 * (α * l))) * shiftedProjectedWordNorm J (m - 1) v := by
  dsimp only
  let E := 536 * √(4 * Real.pi * J ^ 2)
  let d := 1 + shiftedTrialFluxBracketBound J
  let q := finiteAcousticClockNormBound Ω
  let R := 1 + shiftedProjectedWordNorm J m u
  let l' := (d ^ (m / 2) * q) * l
  let b' := (d ^ m * q) * b
  have hu₀ : 0 ≤ shiftedProjectedWordNorm J m u := Real.sqrt_nonneg _
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hd : 1 ≤ d := le_add_of_nonneg_right (shiftedTrialFluxBracketBound_nonneg J)
  have hq : 1 ≤ q := by
    simpa only [q, finiteAcousticClockDirections_succ, norm_one, mul_one] using
      norm_finiteAcousticClockDirections_le Ω (fun _ => (1 : ℝ)) (0 : Fin 3).succ
        (R := 1) (fun _ => by rw [norm_one])
  have hl' : l ≤ l' := le_mul_of_one_le_left hl
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd) hq)
  have hb' : b ≤ b' := le_mul_of_one_le_left hb
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd) hq)
  let S := trialMatrixGeneratorFlux Ω A.flux
  let S' := shiftedTrialFluxWord J S
  let F := finiteAcousticTrialProjectedSource N C
  have hSlow (p : List Letter) (hp : p.length ≤ m / 2) (j : Letter) : ‖S p j‖ ≤ q * l :=
    norm_finiteAcousticGeneratorFlux_le Ω _ j ((A.low p hp).2.2)
  have hSl2 (p : List Letter) (hp : p.length ≤ m) (a b₀ : Fin 6) (j : Letter) :
      ‖shiftedCoefficientEntryL2 (S p j) a b₀‖ ≤ q * (b * R) :=
    norm_generatorFlux_entry_le Ω (fun i => A.flux i p) a b₀ j ((A.l2 p hp a b₀).2.2)
  obtain ⟨hS'lo, hS'l2⟩ := shiftedTrialFluxWord_tame_bounds J S
    (mul_nonneg (zero_le_one.trans hq) hl) (by positivity : 0 ≤ q * (b * R)) hSlow hSl2
  have hS₀ : (fun j => graphGalerkinCompression (V N) (P (S [] j))) =
      finiteAcousticTrialGeneratorFlux N Ω C := trialGeneratorFlux_compression Ω A
  have heS : graphGalerkinCompression (V N) (P (A.mass [])) v +
      (∑ j, graphGalerkinCompression (V N) (P (S' [] j)) (D N J j u)) =
      graphGalerkinCompression (V N) (P (A.lower [])) u + F := by
    simp only [S', shiftedTrialFluxWord_nil, A.mass_nil, A.lower_nil]
    change _ + (∑ j, (fun i => graphGalerkinCompression (V N) (P (S [] i))) j (D N J j u)) = _
    rw [hS₀]
    exact projectedEquation_compressed he
  have hSob (k₀ : ℕ) (w : List Letter) (x : V N) (_ : k₀ ≤ m) (hw : w.length + 4 ≤ k₀) :
      ‖shiftedAcousticTrialArrayLift N (W (D N J) w x)‖ ≤ E * shiftedProjectedWordNorm J k₀ x :=
    (norm_shiftedAcousticTrialArrayLift_word_le hJ w x).trans
      (mul_le_mul_of_nonneg_left (shifted_projected_word_norm_mono J hw x) hE)
  obtain ⟨hcomm, _⟩ := norm_shifted_trial_commuted_forcing_tame_le hm (hl.trans hl')
    (mul_nonneg (hb.trans hb') hR) hE A.mass A.lower S' u v F
    (fun p hp i => ⟨(A.deriv p hp i).1, (A.deriv p hp i).2.1,
      fun j => has_shifted_coefficient_deriv_shiftedTrialFluxWord S
        (trialGeneratorFlux_deriv Ω A) p hp i j⟩) heS
    (fun p hp => ⟨(A.low p hp).1.trans hl', (A.low p hp).2.1.trans hl', fun j =>
      (hS'lo p hp j).trans_eq (by dsimp only [l']; ring)⟩)
    (fun p _ hp a b₀ => ⟨(A.l2 p hp a b₀).1.trans (mul_le_mul_of_nonneg_right hb' hR),
      (A.l2 p hp a b₀).2.1.trans (mul_le_mul_of_nonneg_right hb' hR), fun j =>
      (hS'l2 p hp a b₀ j).trans_eq (by dsimp only [b']; ring)⟩) hSob
  intro w hw
  rw [finiteAcousticTrialCommutedSource_eq_graph N J Ω C u v he w]
  have hh := hcomm w hw
  simp only [A.mass_nil, A.lower_nil, S', shiftedTrialFluxWord_nil] at hh
  rw [hS₀] at hh
  rw [map_add]
  let Z := (6 * l' * R + 36 * (b' * R) * E * L) +
    (6 * l' * shiftedProjectedWordNorm J (m - 1) v + 36 * (b' * R) * E * L) +
    5 * (6 * l' * R + 36 * (b' * R) * E * L)
  refine hh.trans ((show _ ≤ f * R + (2 : ℝ) ^ m * Z from
    add_le_add ((norm_shifted_projected_word_le_word_norm hw F).trans hF)
      (mul_le_mul_of_nonneg_left ?_ (by positivity))).trans_eq ?_)
  · dsimp only [Z]
    have hp (x : V N) (n j : ℕ) (a : ℝ) (h : shiftedProjectedWordNorm J j x ≤ L)
        (ha : shiftedProjectedWordNorm J n x ≤ a) :
        6 * l' * shiftedProjectedWordNorm J n x + 36 * (b' * R) * E * shiftedProjectedWordNorm J j x ≤
          6 * l' * a + 36 * (b' * R) * E * L :=
      add_le_add (mul_le_mul_of_nonneg_left ha (by positivity)) (mul_le_mul_of_nonneg_left h (by positivity))
    have hur : shiftedProjectedWordNorm J m u ≤ R := le_add_of_nonneg_left zero_le_one
    have hc : (Fintype.card Letter : ℝ) = 5 := by simp
    rw [hc]
    exact add_le_add (add_le_add
      (hp u m _ R ((shifted_projected_word_norm_mono J (by omega) u).trans hul) hur)
      (hp v _ _ _ hvl le_rfl))
      (mul_le_mul_of_nonneg_left (hp u m _ R ((shifted_projected_word_norm_mono J hk u).trans hul) hur)
        (by norm_num))
  · change f * R + (2 : ℝ) ^ m * _ = (f + (2 : ℝ) ^ m * (36 * l' + 252 * b' * E * L)) * R + _
    dsimp only [Z]
    ring

local notation "T" => fun N => graphGalerkinCompression (V N)

private theorem norm_trial_product_word_le_linear
    {N m k : ℕ} {J l b L : ℝ} (hJ : 4 ≤ J) (hk : m / 2 + 5 ≤ k)
    (hl : 0 ≤ l) (hb : 0 ≤ b)
    (A : List Letter → C(X, Fin 6 → Fin 6 → ℝ))
    (hA : ∀ p : List Letter, p.length < m → ∀ i,
      HasShiftedCoefficientDeriv J i (P (A p)) (P (A (i :: p))))
    (u : V N) (hul : shiftedProjectedWordNorm J k u ≤ L)
    (hlo : ∀ p : List Letter, p.length ≤ m / 2 → ‖A p‖ ≤ l)
    (hhi : ∀ p : List Letter, m / 2 < p.length → p.length ≤ m → ∀ i j,
      ‖shiftedCoefficientEntryL2 (A p) i j‖ ≤ b * (1 + shiftedProjectedWordNorm J m u))
    (w v : List Letter) (hw : w.length + v.length ≤ m) :
    let E := 536 * √(4 * Real.pi * J ^ 2)
    ‖W (D N J) w (T N (P (A [])) (W (D N J) v u))‖ ≤
      (2 : ℝ) ^ w.length * (6 * l + 36 * b * E * L) * (1 + shiftedProjectedWordNorm J m u) := by
  let E := 536 * √(4 * Real.pi * J ^ 2)
  let R := 1 + shiftedProjectedWordNorm J m u
  have hU : 0 ≤ shiftedProjectedWordNorm J m u := Real.sqrt_nonneg _
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  change _ ≤ _ * (6 * l + 36 * b * E * L) * R
  rw [trial_word_mul_eq A hA _ w [] (by simpa only [List.length_nil, add_zero] using
    (Nat.le_trans (Nat.le_add_right w.length v.length) hw))]
  simp only [List.append_nil]
  rw [mul_assoc, ← show ((graphWordSplits w).length : ℝ) = (2 : ℝ) ^ w.length by
    exact_mod_cast trial_word_splits_card w]
  apply norm_mapped_trial_sum_le
  intro q hq
  have hlen := graphWordSplits_length hq
  rw [← graph_tangentialWord_append_apply]
  have hh := norm_shifted_trial_tame_product_le (m := m) (d := k) hl (mul_nonneg hb hR) hE A u q.1 (q.2 ++ v)
    (hlo q.1) (fun hp => hhi q.1 hp (by omega))
    (fun hs => (norm_shiftedAcousticTrialArrayLift_word_le hJ _ u).trans
      (mul_le_mul_of_nonneg_left (shifted_projected_word_norm_mono J hs u) hE))
    (n := m) (by rw [List.length_append]; omega) (fun hp => by rw [List.length_append]; omega)
  exact hh.trans ((add_le_add
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity : 0 ≤ 6 * l))
    (mul_le_mul_of_nonneg_left hul (by positivity : 0 ≤ 36 * (b * R) * E))).trans_eq (by ring))

/-- The tame mass solve places the top velocity one derivative below the
state. Only velocity through order `m - 2` is used as a low bound. -/
theorem shiftedProjectedWordNorm_velocity_tame_le
    {N m k : ℕ} {J c l b f L M : ℝ} (hJ : 4 ≤ J) (hm : 12 ≤ m) (hk : m / 2 + 5 ≤ k)
    (hc : 0 < c) (hl : 0 ≤ l) (hb : 0 ≤ b) (hf : 0 ≤ f) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (Ω : ℝ × ℝ) {C : FiniteAcousticSectionCoefficients} (u v : V N)
    (he : FiniteAcousticProjectedEquation N J Ω C u v)
    (hcoer : ∀ z : H, c * ‖z‖ ^ 2 ≤ inner ℝ z (P C.1 z))
    (A : FiniteAcousticTrialMatrixWords J m l (b * (1 + shiftedProjectedWordNorm J m u)) C)
    (hF : shiftedProjectedWordNorm J m (finiteAcousticTrialProjectedSource N C) ≤
      f * (1 + shiftedProjectedWordNorm J m u))
    (hul : shiftedProjectedWordNorm J k u ≤ L)
    (hvl : shiftedProjectedWordNorm J (m - 2) v ≤ M) :
    let E := 536 * √(4 * Real.pi * J ^ 2)
    let q := finiteAcousticClockNormBound Ω
    let C₀ := (2 : ℝ) ^ (m - 1) * (6 * (6 * (q * l) + 36 * (q * b) * E * L) +
      (6 * l + 36 * b * E) * M) + f
    shiftedProjectedWordNorm J (m - 1) v ≤
      (√(graphWordsThrough Letter (m - 1)).card * (C₀ / c)) * (1 + shiftedProjectedWordNorm J m u) := by
  dsimp only
  let E := 536 * √(4 * Real.pi * J ^ 2)
  let q := finiteAcousticClockNormBound Ω
  let R := 1 + shiftedProjectedWordNorm J m u
  let U := (2 : ℝ) ^ (m - 1)
  let Z := 6 * (q * l) + 36 * (q * b) * E * L
  let B₀ := U * (6 * Z + (6 * l + 36 * b * E) * M) + f
  have hR : 0 ≤ R := add_nonneg zero_le_one (Real.sqrt_nonneg _)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hq : 1 ≤ q := by
    simpa only [q, finiteAcousticClockDirections_succ, norm_one, mul_one] using
      norm_finiteAcousticClockDirections_le Ω (fun _ => (1 : ℝ)) (0 : Fin 3).succ
        (R := 1) (fun _ => by rw [norm_one])
  have hq₀ : 0 ≤ q := zero_le_one.trans hq
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀, U]; positivity
  let S := trialMatrixGeneratorFlux Ω A.flux
  let F := finiteAcousticTrialProjectedSource N C
  let mass := T N (P (A.mass []))
  let rhs := T N (P (A.lower [])) u + F - ∑ j, T N (P (S [] j)) (D N J j u)
  have hS₀ : (fun j => T N (P (S [] j))) = finiteAcousticTrialGeneratorFlux N Ω C :=
    trialGeneratorFlux_compression Ω A
  have heq : mass v = rhs := by
    dsimp only [mass, rhs, F]
    rw [A.mass_nil, A.lower_nil, eq_sub_iff_add_eq]
    change _ + (∑ j, (fun i => T N (P (S [] i))) j (D N J j u)) = _
    rw [hS₀]
    exact projectedEquation_compressed he
  have hcoer' : ∀ z : V N, c * ‖(z : H)‖ ^ 2 ≤ inner ℝ (z : H) (P (A.mass []) z) := by
    rw [A.mass_nil]
    exact fun z => hcoer z
  have hbound (w : List Letter) (hw : w.length ≤ m - 1) : ‖W (D N J) w v‖ ≤ (B₀ / c) * R := by
    have hpow : (2 : ℝ) ^ w.length * Z * R ≤ U * Z * R :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hw) hZ) hR
    have hlo : l ≤ q * l := le_mul_of_one_le_left hl hq
    have hhi : b ≤ q * b := le_mul_of_one_le_left hb hq
    have hlower := norm_trial_product_word_le_linear hJ hk (mul_nonneg hq₀ hl) (mul_nonneg hq₀ hb)
      A.lower (fun p hp i => (A.deriv p hp i).2.1) u hul (fun p hp => ((A.low p hp).2.1).trans hlo)
      (fun p _ hp i j => ((A.l2 p hp i j).2.1).trans (mul_le_mul_of_nonneg_right hhi hR)) w []
      (by simpa only [List.length_nil, add_zero] using hw.trans (Nat.sub_le m 1))
    simp only [graphTangentialWord, ContinuousLinearMap.id_apply] at hlower
    have hflux (j : Letter) : ‖W (D N J) w (T N (P (S [] j)) (D N J j u))‖ ≤ U * Z * R := by
      have hh := norm_trial_product_word_le_linear hJ hk (mul_nonneg hq₀ hl) (mul_nonneg hq₀ hb)
        (fun p => S p j) (fun p hp i => trialGeneratorFlux_deriv Ω A p hp i j) u hul
        (fun p hp => norm_finiteAcousticGeneratorFlux_le Ω _ j ((A.low p hp).2.2))
        (fun p _ hp a b₀ => (norm_generatorFlux_entry_le Ω (fun i => A.flux i p) a b₀ j
          ((A.l2 p hp a b₀).2.2)).trans_eq (mul_assoc q b R).symm) w [j]
        (by simp only [List.length_singleton]; omega)
      exact (by simpa only [graphTangentialWord, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
        using hh : ‖W (D N J) w (T N (P (S [] j)) (D N J j u))‖ ≤ (2 : ℝ) ^ w.length * Z * R).trans hpow
    have hsum : ‖∑ j, W (D N J) w (T N (P (S [] j)) (D N J j u))‖ ≤ 5 * (U * Z * R) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hflux j).trans_eq (by simp))
    have hrhs : ‖W (D N J) w rhs‖ ≤ U * Z * R + f * R + 5 * (U * Z * R) := by
      dsimp only [rhs]
      rw [map_sub, map_add, map_sum]
      exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (hlower.trans hpow) ((norm_shifted_projected_word_le_word_norm (hw.trans (Nat.sub_le m 1)) F).trans hF))) hsum)
    have hcomm := norm_shifted_projected_mass_commutator_tame_le (by omega : 10 ≤ m)
      (Nat.sub_le m 1) hl (mul_nonneg hb hR) hE A.mass (fun p hp i => (A.deriv p hp i).1)
      (fun p hp => (A.low p hp).1) (fun p _ hp a b₀ => (A.l2 p hp a b₀).1) v
      (fun q hq => (norm_shiftedAcousticTrialArrayLift_word_le hJ q v).trans
        (mul_le_mul_of_nonneg_left (shifted_projected_word_norm_mono J hq v) hE)) w hw
    change ‖W (D N J) w (mass v) - mass (W (D N J) w v)‖ ≤ _ at hcomm
    rw [heq] at hcomm
    have hdiff : ‖W (D N J) w rhs - mass (W (D N J) w v)‖ ≤
        U * (6 * l * M + 36 * (b * R) * E * M) :=
      hcomm.trans (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (by simpa only [Nat.sub_sub, Nat.reduceAdd] using hvl) (by positivity))
        (mul_le_mul_of_nonneg_left ((shifted_projected_word_norm_mono J
          (show min (m - 1 - 1) (m / 2 + 4) ≤ m - 2 by omega) v).trans hvl) (by positivity))) (by positivity))
    have hmass : c * ‖W (D N J) w v‖ ≤ B₀ * R := calc
      _ ≤ ‖mass (W (D N J) w v)‖ := mul_norm_le_graphGalerkinCompression (V N) (P (A.mass [])) hcoer' _
      _ = ‖W (D N J) w rhs - (W (D N J) w rhs - mass (W (D N J) w v))‖ := by rw [sub_sub_cancel]
      _ ≤ _ := (norm_sub_le _ _).trans ((add_le_add hrhs hdiff).trans ?_)
    · rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hc).mpr ((mul_comm _ _).le.trans hmass)
    · dsimp only [B₀]
      have hM' := mul_le_mul_of_nonneg_left (show M ≤ M * R from
        le_mul_of_one_le_right hM (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
        (show 0 ≤ U * (6 * l) from by dsimp [U]; positivity)
      linarith only [hM']
  exact (word_norm_le_of_word_bounds le_rfl v (mul_nonneg (div_nonneg hB₀ hc.le) hR) hbound).trans_eq
    (mul_assoc _ _ _).symm

/-- Appendix B.2: the trial energy has a linear differential inequality with no bound on the top
word norm in the constant. Background derivative bounds are on the prescribed time slab. -/
theorem exists_hasDerivAt_finiteAcousticTrialEnergy_tame_le
    (N₀ m : ℕ) (hm : 12 ≤ m) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) {J : ℝ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J)
    {B : ℝ → C(X, FiniteAcousticBackground)} (hB : ContDiff ℝ ∞ B)
    (a τ : ℝ) {c : ℝ} (hc : 0 < c) {L : ℝ} (hL : 0 ≤ L)
    {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    (hBg : ∀ w : List Letter, w.length ≤ m → Continuous
      (fun p : ℝ × X => finiteTrialWord J w (B p.1) p.2))
    (hBd : ∀ (t : ℝ) (w : List Letter) (j : Letter) (x : X), w.length < m → DifferentiableAt ℝ
      (fun s => finiteTrialWord J w (B t) (finiteTrialFlow J j s x)) 0) :
    ∃ C ≥ (0 : ℝ), ∀ N ≥ N₀, ∀ (u : ℝ → V N) (t : ℝ), t ∈ Icc a (a + τ) →
      (∀ x, finiteAcousticTrialPoint N B (t, u t) x ∈ K) →
      (t, u t) ∈ finiteAcousticPositiveTube N mode hε α ℓ δ γ B →
      (∀ z : H, c * ‖z‖ ^ 2 ≤ inner ℝ z (finiteAcousticTrialMassOperator N mode hε α ℓ δ γ B (t, u t) z)) →
      shiftedProjectedWordNorm J (m - 1) (u t) ≤ L →
      HasDerivAt u (finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω B (t, u t)) t →
      ∃ d, HasDerivAt (fun s => finiteAcousticTrialEnergy N m mode hε α ℓ δ γ J B (s, u s)) d t ∧
        d ≤ C * (1 + finiteAcousticTrialEnergy N m mode hε α ℓ δ γ J B (t, u t)) := by
  classical
  let I := Icc a (a + τ)
  have hbc (t : ℝ) (w : List Letter) (hw : w.length ≤ m) : Continuous (finiteTrialWord J w (B t)) :=
    (hBg w hw).comp (continuous_const.prodMk continuous_id)
  let ws := graphWordsThrough Letter m
  have hcomp : IsCompact (I ×ˢ (univ : Set X)) := isCompact_Icc.prod isCompact_univ
  have hbnd (w : ↥ws) := hcomp.bddAbove_image
    ((hBg w (mem_graphWordsThrough.mp w.property)).norm.continuousOn)
  choose A₀ hA₀ using hbnd
  let b₀ : ℝ≥0 := ws.attach.sup fun w => (A₀ w).toNNReal
  have hsup (t : ℝ) (ht : t ∈ I) (w : List Letter) (hw : w.length ≤ m) (x : X) :
      ‖finiteTrialWord J w (B t) x‖ ≤ (b₀ : ℝ) := by
    let v : ↥ws := ⟨w, mem_graphWordsThrough.mpr hw⟩
    exact (hA₀ v (mem_image_of_mem _ (show (t,x) ∈ I ×ˢ univ from ⟨ht, mem_univ x⟩))).trans
      ((A₀ v).le_coe_toNNReal.trans (NNReal.coe_le_coe.mpr
        (Finset.le_sup (f := fun w => (A₀ w).toNNReal) (Finset.mem_attach ws v))))
  have h₂ (t : ℝ) (ht : t ∈ I) (w : List Letter) (hw : w.length ≤ m) :
      eLpNorm (finiteTrialWord J w (B t)) 2 μ ≤ (b₀ : ℝ≥0∞) := by
    simpa only [measure_univ, ENNReal.one_rpow, one_mul, ENNReal.ofReal_coe_nnreal] using
      (eLpNorm_le_of_ae_bound («μ» := μ) (p := 2) (hbc t w hw).aestronglyMeasurable
        (Eventually.of_forall (hsup t ht w hw)))
  have hk : m / 2 + 5 ≤ m - 1 := by omega
  obtain ⟨l, b, f, hwords⟩ := exists_finiteAcousticTrialMatrixWords_tame mode hε α ℓ δ γ hK hKU hJ
    (show m / 2 + 4 ≤ m - 1 by omega) B L b₀ b₀
  have hTame := finiteAcousticSpatialTame_of_continuous_background_words N₀ (m - 1) (by omega)
    mode hε α ℓ δ γ Ω hJ B a hc (fun w hw => hBg w (by omega)) (fun t w j x hw => hBd t w j x (by omega))
  obtain ⟨M, M', l', G, hl', _, hlow⟩ := hTame L τ K hK hKU
  obtain ⟨Dmass, hD, hmass⟩ := exists_bound_finiteAcousticTrialMass_total mode hε α ℓ δ γ hK hKU
  obtain ⟨D₀, hD₀⟩ := isCompact_Icc.bddAbove_image
    ((hB.continuous_deriv (by simp)).norm.continuousOn (s := I))
  let D₁ := Dmass * max (max 0 D₀) (M : ℝ)
  have hD₁ : 0 ≤ D₁ := by dsimp only [D₁]; positivity
  let E := 536 * √(4 * Real.pi * J ^ 2)
  let q := finiteAcousticClockNormBound Ω
  have hq : 0 ≤ q := (zero_le_one : (0 : ℝ) ≤ 1).trans (by
    simpa only [q, finiteAcousticClockDirections_succ, norm_one, mul_one] using
      norm_finiteAcousticClockDirections_le Ω (fun _ => (1 : ℝ)) (0 : Fin 3).succ
        (R := 1) (fun _ => by rw [norm_one]))
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  let L₁ := max L (M' : ℝ)
  have hL₁ : 0 ≤ L₁ := le_max_left _ _ |>.trans' hL
  let α₁ := (1 + shiftedTrialFluxBracketBound J) ^ (m / 2) * q
  let β₁ := (1 + shiftedTrialFluxBracketBound J) ^ m * q
  have hd : 0 ≤ 1 + shiftedTrialFluxBracketBound J := by
    exact add_nonneg zero_le_one (shiftedTrialFluxBracketBound_nonneg J)
  have hα₁ : 0 ≤ α₁ := mul_nonneg (pow_nonneg hd _) hq
  have hβ₁ : 0 ≤ β₁ := mul_nonneg (pow_nonneg hd _) hq
  let V₁ := √(graphWordsThrough Letter (m - 1)).card *
    (((2 : ℝ) ^ (m - 1) * (6 * (6 * (q * l) + 36 * (q * b) * E * L) +
      (6 * l + 36 * b * E) * (M' : ℝ)) + f) / c)
  have hV₁ : 0 ≤ V₁ := by dsimp only [V₁]; positivity
  let G₁ := (f : ℝ) + (2 : ℝ) ^ m * (36 * (α₁ * l) + 252 * (β₁ * b) * E * L₁) +
    ((2 : ℝ) ^ m * (6 * (α₁ * l))) * V₁
  have hG₁ : 0 ≤ G₁ := by dsimp only [G₁]; positivity
  let C₁ := (graphWordsThrough Letter m).card * (D₁ + 5 * l' + 4 * G₁)
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  refine ⟨C₁ * max 1 c⁻¹, by positivity, ?_⟩
  intro N hN u t ht hp htube hcoer hul hu
  let p := (t, u t)
  let v := finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω B p
  let U := shiftedProjectedWordNorm J m (u t)
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  obtain ⟨hv, hvl, ⟨P', hP'⟩, _⟩ := hlow N hN p ht hp htube hcoer hul
  obtain ⟨⟨A⟩, hF⟩ := hwords N p hp hul (hbc t) (hBd t) (h₂ t ht)
    (fun w hw => hsup t ht w (by omega))
  have he := finiteAcousticNonlinearField_projected N mode hε α ℓ δ γ J Ω htube
  have hvtop : shiftedProjectedWordNorm J (m - 1) v ≤ V₁ * (1 + U) :=
    shiftedProjectedWordNorm_velocity_tame_le hJ hm hk hc l.coe_nonneg b.coe_nonneg f.coe_nonneg hL
      M'.coe_nonneg Ω (u t) v he hcoer A hF hul (by simpa only [Nat.sub_sub, Nat.reduceAdd] using hvl)
  have hcomm := norm_finiteAcousticTrialCommutedSource_tame_le hJ (by omega) hk Ω (u t) v he
    l.coe_nonneg b.coe_nonneg f.coe_nonneg hL₁ A hF (hul.trans (le_max_left _ _))
    ((shifted_projected_word_norm_mono J (show m / 2 + 4 ≤ m - 1 - 1 by omega) v).trans
      (hvl.trans (le_max_right _ _)))
  have hComm w hw : ‖finiteAcousticTrialCommutedSource N J Ω
      (finiteAcousticTrialCoefficients N mode hε α ℓ δ γ B p) (u t) v w‖ ≤ G₁ * (1 + U) :=
    (hcomm w hw).trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hvtop
      (show 0 ≤ (2 : ℝ) ^ m * (6 * (α₁ * l)) by positivity))).trans_eq (by
        dsimp only [G₁]
        change (_ + _) * (1 + U) + _ * (V₁ * (1 + U)) = _
        ring))
  obtain ⟨A', hAd, hAb⟩ := hmass N hB hu hp
  have hAb' : ‖A'‖ ≤ D₁ := hAb.trans (mul_le_mul_of_nonneg_left
    (max_le_max ((hD₀ (mem_image_of_mem _ ht)).trans (le_max_right _ _)) hv) hD)
  obtain ⟨d, hd', hineq⟩ := exists_hasDerivAt_finiteAcousticTrialEnergy_le N m mode hε α ℓ δ γ J Ω hu
    htube.1 hAd hU hD₁ hl' (mul_nonneg hG₁ (by positivity)) hAb' (fun j => (hP' j).1)
    le_rfl (fun j => (hP' j).2) he hComm
  refine ⟨d, hd', hineq.trans ?_⟩
  have hco := mul_shiftedProjectedWordNorm_sq_le_energy N m mode hε α ℓ δ γ J B p hcoer
  have hcontrol : 1 + U ^ 2 ≤ max 1 c⁻¹ * (1 + finiteAcousticTrialEnergy N m mode hε α ℓ δ γ J B p) := by
    have he₀ := (mul_nonneg hc.le (sq_nonneg U)).trans hco
    have hu' := (le_div_iff₀ hc).2 (by simpa only [mul_comm] using hco)
    rw [div_eq_inv_mul] at hu'
    rw [mul_add, mul_one]
    exact add_le_add (le_max_left _ _) (hu'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he₀))
  refine (show _ ≤ C₁ * (1 + U ^ 2) from ?_).trans
    ((mul_le_mul_of_nonneg_left hcontrol hC₁).trans_eq (mul_assoc _ _ _).symm)
  dsimp only [C₁]
  rw [mul_assoc (↑(graphWordsThrough Letter m).card : ℝ) (D₁ + 5 * l' + 4 * G₁)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hX : U ≤ 1 + U ^ 2 := by nlinarith only [sq_nonneg (U - 1)]
  have hX' := mul_le_mul_of_nonneg_left hX (show 0 ≤ 2 * G₁ by positivity)
  linarith only [hX', hD₁, hl', hG₁]

private theorem one_add_energy_le_exp {E : ℝ → ℝ} {a t C : ℝ} (hat : a ≤ t)
    (h : ∀ s ∈ Icc a t, ∃ d, HasDerivAt E d s ∧ d ≤ C * (1 + E s)) :
    1 + E t ≤ (1 + E a) * Real.exp (C * (t - a)) := by
  let F (s : ℝ) := (1 + E s) * Real.exp (-(C * (s - a)))
  have hF (s : ℝ) (hs : s ∈ Icc a t) : ∃ d ≤ 0, HasDerivAt F d s := by
    obtain ⟨d, hd, hdle⟩ := h s hs
    have he : HasDerivAt (fun s => Real.exp (-(C * (s - a))))
        (Real.exp (-(C * (s - a))) * (-C)) s := by
      exact (((hasDerivAt_id s).sub_const a).const_mul C).neg.exp.congr_deriv (by simp)
    refine ⟨d * Real.exp (-(C * (s - a))) + (1 + E s) * (Real.exp (-(C * (s - a))) * (-C)), ?_,
      (hd.const_add 1).mul he⟩
    calc
      _ = (d - C * (1 + E s)) * Real.exp (-(C * (s - a))) := by ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hdle) (Real.exp_nonneg _)
  have hmono : AntitoneOn F (Icc a t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun s hs => (hF s hs).choose_spec.2.continuousAt.continuousWithinAt
    · intro s hs
      exact (hF s (interior_subset hs)).choose_spec.2.differentiableAt.differentiableWithinAt
    · intro s hs
      obtain ⟨d, hle, hd⟩ := hF s (interior_subset hs)
      rw [hd.deriv]
      exact hle
  have hh := hmono (show a ∈ Icc a t from ⟨le_rfl, hat⟩) (show t ∈ Icc a t from ⟨hat, le_rfl⟩) hat
  change (1 + E t) * Real.exp (-(C * (t - a))) ≤ (1 + E a) * Real.exp (-(C * (a - a))) at hh
  rw [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one, Real.exp_neg] at hh
  exact (div_le_iff₀ (Real.exp_pos _)).mp (by rwa [div_eq_mul_inv])

/-- Appendix B.2: on an arbitrary finite slab the tame trial estimate bounds the weighted word
energy exponentially. No uniform top word bound is required of the family of trial evolutions. -/
theorem exists_finiteAcousticTrialEnergy_tame_growth
    (N₀ m : ℕ) (hm : 12 ≤ m) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) {J : ℝ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J)
    {B : ℝ → C(X, FiniteAcousticBackground)} (hB : ContDiff ℝ ∞ B)
    (a τ : ℝ) {c : ℝ} (hc : 0 < c) {L : ℝ} (hL : 0 ≤ L)
    {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    (hBg : ∀ w : List Letter, w.length ≤ m → Continuous
      (fun p : ℝ × X => finiteTrialWord J w (B p.1) p.2))
    (hBd : ∀ (t : ℝ) (w : List Letter) (j : Letter) (x : X), w.length < m → DifferentiableAt ℝ
      (fun s => finiteTrialWord J w (B t) (finiteTrialFlow J j s x)) 0) :
    ∃ C ≥ (0 : ℝ), ∀ b ∈ Icc a (a + τ), ∀ N ≥ N₀, ∀ (u : ℝ → V N),
      (∀ t ∈ Icc a b,
        (∀ x, finiteAcousticTrialPoint N B (t, u t) x ∈ K) ∧
        (t, u t) ∈ finiteAcousticPositiveTube N mode hε α ℓ δ γ B ∧
        (∀ z : H, c * ‖z‖ ^ 2 ≤ inner ℝ z (finiteAcousticTrialMassOperator N mode hε α ℓ δ γ B (t, u t) z)) ∧
        shiftedProjectedWordNorm J (m - 1) (u t) ≤ L ∧
        HasDerivAt u (finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω B (t, u t)) t) →
      ∀ t ∈ Icc a b,
        1 + finiteAcousticTrialEnergy N m mode hε α ℓ δ γ J B (t, u t) ≤
          (1 + finiteAcousticTrialEnergy N m mode hε α ℓ δ γ J B (a, u a)) * Real.exp (C * (t - a)) := by
  obtain ⟨C, hC, hrate⟩ := exists_hasDerivAt_finiteAcousticTrialEnergy_tame_le N₀ m hm mode hε α ℓ δ γ
    Ω hJ hB a τ hc hL hK hKU hBg hBd
  refine ⟨C, hC, fun b hb N hN u hu t ht => ?_⟩
  refine one_add_energy_le_exp (E := fun s => finiteAcousticTrialEnergy N m mode hε α ℓ δ γ J B (s, u s))
    (C := C) ht.1 fun s hs => ?_
  have hs' : s ∈ Icc a (a + τ) := ⟨hs.1, hs.2.trans (ht.2.trans hb.2)⟩
  obtain ⟨hp, hpos, hmass, hword, hder⟩ := hu s ⟨hs.1, hs.2.trans ht.2⟩
  exact hrate N hN u s hs' hp hpos hmass hword hder

/-- Appendix B.2: the tame energy bound passes to an unprojected trace on any slab admitting
convergent trial solutions with the stated range and lower word bounds. In particular, a uniform
bound on the top trial words follows rather than being assumed. -/
theorem exists_finiteAcousticTopEnergy_tame_growth_of_trials
    (m : ℕ) (hm : 12 ≤ m) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) {J : ℝ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J)
    {B : ℝ → C(X, FiniteAcousticBackground)} (hB : ContDiff ℝ ∞ B)
    (a τ : ℝ) {c : ℝ} (hc : 0 < c) {L : ℝ} (hL : 0 ≤ L)
    {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    (hMass : ∀ p ∈ K, ∀ z : Fin 6 → ℝ, c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z))
    (hBg : ∀ w : List Letter, w.length ≤ m → Continuous
      (fun p : ℝ × X => finiteTrialWord J w (B p.1) p.2))
    (hBd : ∀ (t : ℝ) (w : List Letter) (j : Letter) (x : X), w.length < m → DifferentiableAt ℝ
      (fun s => finiteTrialWord J w (B t) (finiteTrialFlow J j s x)) 0) :
    ∃ C ≥ (0 : ℝ), ∀ b ∈ Icc a (a + τ), ∀ {degree : ℕ → ℕ}, Tendsto degree atTop atTop →
      ∀ (u : (n : ℕ) → ℝ → V (degree n)) (G : ℝ → C(X, Fin 6 → ℝ)),
      TendstoUniformlyOn (fun n t => shiftedAcousticTrialArrayLift (degree n) (u n t)) G atTop
        (Icc a b) →
      (∀ n t, t ∈ Icc a b → ∀ x, finiteAcousticTrialPoint (degree n) B (t, u n t) x ∈ K) →
      (∀ n t, t ∈ Icc a b → (t, u n t) ∈ finiteAcousticPositiveTube (degree n) mode hε α ℓ δ γ B) →
      (∀ n t, t ∈ Icc a b → shiftedProjectedWordNorm J (m - 1) (u n t) ≤ L) →
      (∀ n t, t ∈ Icc a b → HasDerivAt (u n)
        (finiteAcousticNonlinearField (degree n) mode hε α ℓ δ γ J Ω B (t, u n t)) t) →
      (∀ n, u n a = (V (degree n)).orthogonalProjectionOnto (shiftedAcousticArrayToL2 (G a))) →
      ∀ d₀ : List Letter → H,
      (∀ w : List Letter, w.length ≤ m → HasShiftedAcousticTangentialWord J w
        (shiftedAcousticArrayToL2 (G a)) (d₀ w)) →
      ∃ y : ℝ → List Letter → H, ∀ t ∈ Icc a b,
        (∀ w : List Letter, w.length ≤ m → HasShiftedAcousticTangentialWord J w
          (shiftedAcousticArrayToL2 (G t)) (y t w)) ∧
        1 + finiteAcousticTopEnergy mode hε α ℓ δ γ ((B t).prodMk (G t)) m (y t) ≤
          (1 + finiteAcousticTopEnergy mode hε α ℓ δ γ ((B a).prodMk (G a)) m d₀) * Real.exp (C * (t - a)) := by
  obtain ⟨C, hC, hgrowth⟩ := exists_finiteAcousticTrialEnergy_tame_growth 0 m hm mode hε α ℓ δ γ
    Ω hJ hB a τ hc hL hK hKU hBg hBd
  refine ⟨C, hC, ?_⟩
  intro b hb degree hdeg u G hG hp htube hlow hder hinit d₀ hd₀
  let I := Icc a b
  have ha : a ∈ I := ⟨le_rfl, hb.1⟩
  let energy (n : ℕ) (t : ℝ) := finiteAcousticTrialEnergy (degree n) m mode hε α ℓ δ γ J B (t, u n t)
  let E₀ := finiteAcousticTopEnergy mode hε α ℓ δ γ ((B a).prodMk (G a)) m d₀
  have hinitE : Tendsto (fun n => energy n a) atTop (𝓝 E₀) := by
    unfold E₀ finiteAcousticTopEnergy
    exact tendsto_finiteAcoustic_initial_trial_energy mode hε α ℓ δ γ B u G hG hK hKU hp hMass ha
      hdeg J m (G a) rfl hinit d₀ hd₀
  have hcoer n t (ht : t ∈ I) (z : H) : c * ‖z‖ ^ 2 ≤
      inner ℝ z (finiteAcousticTrialMassOperator (degree n) mode hε α ℓ δ γ B (t, u n t) z) :=
    finiteAcousticTrialMass_coercive (degree n) mode hε α ℓ δ γ B
      (fun x => hKU (hp n t ht x)) (fun x v => hMass _ (hp n t ht x) v) z
  have hE n t (ht : t ∈ I) : 1 + energy n t ≤ (1 + energy n a) * Real.exp (C * (t - a)) :=
    hgrowth b hb (degree n) (Nat.zero_le _) (u n) (fun s hs =>
      ⟨hp n s hs, htube n s hs, hcoer n s hs, hlow n s hs, hder n s hs⟩) t ht
  have hbounded := (isBounded_iff_bddBelow_bddAbove.mp
    (Metric.isBounded_range_of_tendsto (fun n => energy n a) hinitE)).2
  obtain ⟨R₀, hR₀⟩ := hbounded
  have hnorm n t (ht : t ∈ I) : shiftedProjectedWordNorm J m (u n t) ≤
      √((1 + max R₀ 0) * Real.exp (C * τ) / c) := by
    have hpos : 0 ≤ energy n a := (mul_nonneg hc.le (sq_nonneg _)).trans
      (mul_shiftedProjectedWordNorm_sq_le_energy (degree n) m mode hε α ℓ δ γ J B (a, u n a) (hcoer n a ha))
    have htime : t - a ≤ τ := sub_le_iff_le_add'.mpr (ht.2.trans hb.2)
    have hin : 1 + energy n a ≤ 1 + max R₀ 0 := add_le_add_right ((hR₀ (mem_range_self n)).trans (le_max_left _ _)) 1
    have hUpper := (hE n t ht).trans (mul_le_mul hin
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htime hC)) (Real.exp_nonneg _)
      (add_nonneg zero_le_one (le_max_right _ _)))
    have hineq := (mul_shiftedProjectedWordNorm_sq_le_energy (degree n) m mode hε α ℓ δ γ J B
      (t, u n t) (hcoer n t ht)).trans ((le_add_of_nonneg_left zero_le_one).trans hUpper)
    exact (Real.sqrt_sq (Real.sqrt_nonneg _)).symm.le.trans
      (Real.sqrt_le_sqrt ((le_div_iff₀ hc).mpr ((mul_comm _ _).le.trans hineq)))
  obtain ⟨hconv, _, y, hy⟩ := exists_finiteAcoustic_limit_words u G hG hnorm
  refine ⟨y, fun t ht => ⟨hy t ht, ?_⟩⟩
  have htend : Tendsto (fun n => (1 + energy n a) * Real.exp (C * (t - a)) - 1) atTop
      (𝓝 ((1 + E₀) * Real.exp (C * (t - a)) - 1)) :=
    ((tendsto_const_nhds.add hinitE).mul tendsto_const_nhds).sub tendsto_const_nhds
  have hlim := finiteAcoustic_trial_energy_limit_le mode hε α ℓ δ γ B u G hG hK hKU hp
    hMass ht hc J m (fun n => hnorm n t ht) (hconv t ht) htend
    (fun n => by have hh := hE n t ht; dsimp only [energy] at hh ⊢; linarith only [hh]) (y t) (hy t ht)
  unfold finiteAcousticTopEnergy
  unfold E₀ finiteAcousticTopEnergy at hlim
  linarith only [hlim]

/-- Lemma B.4(ii), continuation of the solution: if the competing local evolutions have Galerkin
approximation with common compact range and lower word bounds, the tame trial estimate supplies the
uniform a priori bound needed by `FinitePhysicalHorizon`. The approximation hypothesis does not
require any uniform top-order bound on the approximants. -/
theorem exists_finiteAcousticNonlinearEvolution_of_trial_controls
    (m : ℕ) (hm : 12 ≤ m) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) {J : ℝ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J)
    (B : ℝ → C(X, FiniteAcousticBackground))
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (z : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), z) = F (t, (θ, z)))
    {a b : ℝ} (hab : a < b) (g : C(X, Fin 6 → ℝ)) {Q : ℝ}
    (hg : FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 g) Q)
    {c L : ℝ} (hc : 0 < c) (hL : 0 ≤ L) {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    (hInitial : ∀ x : X, (B a x, g x) ∈ K)
    (hMass : ∀ p ∈ K, ∀ z : Fin 6 → ℝ, c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z))
    (hApprox : ∀ t : ℝ, a < t → t ≤ b →
      ∀ (G : List Letter → ℝ → C(X, Fin 6 → ℝ)) (v : ℝ → C(X, Fin 6 → ℝ)),
      FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a t (c / 4) (m - 5) g G v →
      (∃ S : ℝ, ∀ r ∈ Icc a t, FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] r)) S) →
      ∃ (degree : ℕ → ℕ) (u : (n : ℕ) → ℝ → V (degree n)), Tendsto degree atTop atTop ∧
        TendstoUniformlyOn (fun n r => shiftedAcousticTrialArrayLift (degree n) (u n r)) (G []) atTop (Icc a t) ∧
        (∀ n r, r ∈ Icc a t → ∀ x, finiteAcousticTrialPoint (degree n) B (r, u n r) x ∈ K) ∧
        (∀ n r, r ∈ Icc a t → (r, u n r) ∈ finiteAcousticPositiveTube (degree n) mode hε α ℓ δ γ B) ∧
        (∀ n r, r ∈ Icc a t → shiftedProjectedWordNorm J (m - 1) (u n r) ≤ L) ∧
        (∀ n r, r ∈ Icc a t → HasDerivAt (u n)
          (finiteAcousticNonlinearField (degree n) mode hε α ℓ δ γ J Ω B (r, u n r)) r) ∧
        (∀ n, u n a = (V (degree n)).orthogonalProjectionOnto (shiftedAcousticArrayToL2 g))) :
    ∃ (G : List Letter → ℝ → C(X, Fin 6 → ℝ)) (v : ℝ → C(X, Fin 6 → ℝ)) (R : ℝ),
      FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c (m - 5) g G v ∧
      ∀ r ∈ Icc a b, FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] r)) R ∧
        ∀ x : X, (B r x, G [] r x) ∈ K := by
  obtain ⟨hBt, hBg, hBd⟩ := finiteAcousticBackground_regular_of_ambient J B F hF hB
  obtain ⟨C, hC, hbound⟩ := exists_finiteAcousticTopEnergy_tame_growth_of_trials m hm mode hε α ℓ δ γ
    Ω hJ hBt a (b - a) hc hL hK hKU hMass (fun w _ => hBg w) (fun t w j x _ => hBd t w j x 0)
  have hg₀ := hg
  obtain ⟨d₀, hd₀, _⟩ := hg₀
  let E₀ := finiteAcousticTopEnergy mode hε α ℓ δ γ ((B a).prodMk g) m d₀
  let E := max 0 (1 + E₀) * Real.exp (C * (b - a))
  let R := √(E / (c / 4))
  suffices hresult : ∃ (G : List Letter → ℝ → C(X, Fin 6 → ℝ)) (v : ℝ → C(X, Fin 6 → ℝ)),
      FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c (m - 5) g G v ∧
      ∀ r ∈ Icc a b, FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] r)) R ∧
        ∀ x : X, (B r x, G [] r x) ∈ K by
    obtain ⟨G, v, he, hR⟩ := hresult
    exact ⟨G, v, R, he, hR⟩
  refine exists_finiteAcousticNonlinearEvolution_of_apriori m (by omega) mode hε α ℓ δ γ
    Ω hJ B F hF hB a g hg hc hab R hK hKU hInitial hMass ?_
  intro t hat htb G v he hS
  obtain ⟨degree, u, hdeg, huG, hp, hpos, hlow, hder, hinit⟩ := hApprox t hat htb G v he hS
  have ht : t ∈ Icc a (a + (b - a)) := ⟨hat.le, by linarith⟩
  obtain ⟨y, hy⟩ := hbound t ht hdeg u (G []) huG hp hpos hlow hder
    (by simpa only [he.1] using hinit) d₀ (by simpa only [he.1] using hd₀)
  intro r hr
  have hyE := (hy r hr).2
  rw [he.1] at hyE
  have hrb : r - a ≤ b - a := sub_le_sub_right (hr.2.trans htb) a
  have hE := hyE.trans (mul_le_mul (le_max_right 0 (1 + E₀))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrb hC)) (Real.exp_nonneg _) (le_max_left _ _))
  refine ⟨he.finiteAcousticWordBound_of_topEnergy_le (by positivity) hr (hy r hr).1
    ((le_add_of_nonneg_left zero_le_one).trans hE), fun x => ?_⟩
  have hlim := ((ContinuousMap.evalCLM ℝ x).continuous.tendsto (G [] r)).comp (huG.tendsto_at hr)
  exact hK.isClosed.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds hlim)
    (Eventually.of_forall fun n => hp n r hr x)

/-- A strict allowance in the low bound transfers from the unprojected
trace to sufficiently high cutoffs, provided the approximation is already
bounded one order above the low norm. This applies in particular on a local
Galerkin restart interval. -/
theorem eventually_shiftedProjectedWordNorm_le_of_limit
    {a b J R L η : ℝ} {k m : ℕ} {degree : ℕ → ℕ}
    (hJ : J ≠ 0) (hR : 0 ≤ R) (hL : 0 ≤ L) (hη : 0 < η) (hk : k < m)
    (u : (n : ℕ) → ℝ → V (degree n)) (U : ℝ → H)
    (hconv : TendstoUniformlyOn (fun n t => (u n t : H)) U atTop (Icc a b))
    (hc : ∀ n, ContinuousOn (u n) (Icc a b))
    (hu : ∀ n t, t ∈ Icc a b → shiftedProjectedWordNorm J m (u n t) ≤ R)
    (hUl : ∀ t ∈ Icc a b, FiniteAcousticWordBound J k (U t) L) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc a b, shiftedProjectedWordNorm J k (u n t) ≤ L + η := by
  obtain ⟨F, hF, _, hFb, hFa⟩ := exists_finiteAcoustic_strong_word_limits hJ hR u U hconv hc hu
  let S := graphWordsThrough Letter k
  let gap := (L + η) ^ 2 - L ^ 2
  have hg : 0 < gap := sub_pos.mpr ((sq_lt_sq₀ hL (add_nonneg hL hη.le)).2 (lt_add_of_pos_right _ hη))
  let C : ℝ := (S.card : ℝ) * (2 * R)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let δ := gap / (1 + C)
  have hδ : 0 < δ := div_pos hg (by positivity)
  have hclose : ∀ᶠ n in atTop, ∀ w ∈ S, ∀ t ∈ Icc a b,
      dist (W (D (degree n) J) w (u n t) : H) (F w t) < δ :=
    (Filter.eventually_all_finset S).mpr fun w hw => by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hF w ((mem_graphWordsThrough.mp hw).trans_lt hk)) δ hδ] with n hn t ht
      rw [dist_comm]
      exact hn t ht
  filter_upwards [hclose] with n hn t ht
  obtain ⟨d, hd, hdL⟩ := hUl t ht
  have hsum : (∑ w ∈ S, ‖F w t‖ ^ 2) ≤ L ^ 2 := by
    have hF' (w : List Letter) (hw : w ∈ S) : F w t = d w :=
      (hFa w ((mem_graphWordsThrough.mp hw).trans_lt hk) t ht).unique (hd w (mem_graphWordsThrough.mp hw))
    have heq : (∑ w ∈ S, ‖F w t‖ ^ 2) = ∑ w ∈ S, ‖d w‖ ^ 2 :=
      Finset.sum_congr rfl fun w hw => by rw [hF' w hw]
    rw [heq]
    exact (Real.sqrt_le_iff.mp hdL).2
  have hterm (w : List Letter) (hw : w ∈ S) :
      ‖W (D (degree n) J) w (u n t)‖ ^ 2 ≤ ‖F w t‖ ^ 2 + δ * (2 * R) := by
    let x := W (D (degree n) J) w (u n t)
    have hx : ‖x‖ ≤ R := ((norm_shifted_projected_word_le_word_norm
      ((mem_graphWordsThrough.mp hw).trans hk.le) (u n t))).trans (hu n t ht)
    have hy := hFb w ((mem_graphWordsThrough.mp hw).trans_lt hk) t ht
    have hdif : ‖x‖ - ‖F w t‖ ≤ δ := (norm_sub_norm_le (x : H) (F w t)).trans
      (by simpa only [dist_eq_norm] using (hn w hw t ht).le)
    have hmul := mul_le_mul hdif (show ‖x‖ + ‖F w t‖ ≤ 2 * R by linarith)
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) hδ.le
    linarith only [hmul]
  unfold shiftedProjectedWordNorm
  apply (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ w ∈ S, (‖F w t‖ ^ 2 + δ * (2 * R)) := Finset.sum_le_sum hterm
    _ ≤ L ^ 2 + C * δ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      dsimp only [C]
      rw [mul_comm δ, ← mul_assoc]
      exact add_le_add_left hsum _
    _ ≤ (L + η) ^ 2 := by
      have hsmall : C * δ ≤ gap := calc
        _ ≤ (1 + C) * δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hδ.le
        _ = _ := by dsimp only [δ]; field_simp
      linarith only [hsmall]

end NLW
