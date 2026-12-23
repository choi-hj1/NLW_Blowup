module

public import NLW.Statement

/-! # Gluing forward solutions up to the supremum of their lifespans -/

public section

open Set
open scoped Topology

namespace NLW

/-- Agreement on the shorter half-open interval identifies the within derivatives there,
including at the common left endpoint. -/
theorem derivWithin_Ico_eq_of_eqOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → F} {a b c : ℝ} (hbc : b ≤ c) (hfg : EqOn f g (Ico a b))
    {t : ℝ} (ht : t ∈ Ico a b) :
    derivWithin f (Ico a c) t = derivWithin g (Ico a b) t := by
  calc
    derivWithin f (Ico a c) t = derivWithin f (Ico a c ∩ Iio b) t :=
      (derivWithin_inter (Iio_mem_nhds ht.2)).symm
    _ = derivWithin f (Ico a b) t := by rw [Ico_inter_Iio, min_eq_right hbc]
    _ = derivWithin g (Ico a b) t := derivWithin_congr hfg (hfg ht)

/-- Pairwise compatible forward solutions on positive, bounded lifespans glue to a
forward solution on the half-open interval ending at their supremum. -/
theorem exists_isForwardSolution_sSup_of_agree {p : ℕ} {u₀ u₁ : Space → ℝ}
    {T : ℕ → ℝ} {B : ℝ} {u : ℕ → ℝ → Space → ℝ}
    (hT : ∀ n, 0 < T n) (hB : ∀ n, T n ≤ B)
    (hsolve : ∀ n, IsForwardSolution p u₀ u₁ (T n) (u n))
    (hagree : ∀ n m t, t ∈ Ico 0 (T n) → t ∈ Ico 0 (T m) → ∀ x, u n t x = u m t x) :
    ∃ U : ℝ → Space → ℝ, IsForwardSolution p u₀ u₁ (sSup (range T)) U ∧
      ∀ n, ∀ t ∈ Ico 0 (T n), ∀ x, U t x = u n t x := by
  classical
  let S := sSup (range T)
  have hbounded : BddAbove (range T) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hB n
  have hle (n : ℕ) : T n ≤ S := le_csSup hbounded (mem_range_self n)
  have hcover {t : ℝ} (ht : t ∈ Ico 0 S) : ∃ n, t ∈ Ico 0 (T n) := by
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := exists_lt_of_lt_csSup (range_nonempty T) ht.2
    exact ⟨n, ht.1, hn⟩
  let U (t : ℝ) : Space → ℝ :=
    if h : ∃ n, t ∈ Ico 0 (T n) then u h.choose t else u 0 t
  have hU (n : ℕ) {t : ℝ} (ht : t ∈ Ico 0 (T n)) (x : Space) : U t x = u n t x := by
    have hex : ∃ m, t ∈ Ico 0 (T m) := ⟨n, ht⟩
    dsimp only [U]
    rw [dite_eq_left hex]
    exact hagree hex.choose n t hex.choose_spec ht x
  have hfirst (n : ℕ) (x : Space) :
      EqOn (derivWithin (fun s => U s x) (Ico 0 S))
        (derivWithin (fun s => u n s x) (Ico 0 (T n))) (Ico 0 (T n)) :=
    fun _ ht => derivWithin_Ico_eq_of_eqOn (hle n) (fun _ hs => hU n hs x) ht
  refine ⟨U, ⟨(hT 0).trans_le (hle 0), ?_, ?_, ?_⟩, fun n _ ht x => hU n ht x⟩
  · intro z hz
    obtain ⟨n, hn⟩ := hcover hz.1
    have hlocal : z ∈ Ico 0 (T n) ×ˢ (univ : Set Space) := ⟨hn, hz.2⟩
    have hnhds : Iio (T n) ×ˢ (univ : Set Space) ∈ 𝓝 z :=
      (isOpen_Iio.prod isOpen_univ).mem_nhds ⟨hn.2, hz.2⟩
    apply (contDiffWithinAt_inter hnhds).mp
    rw [prod_inter_prod, Ico_inter_Iio, min_eq_right (hle n), inter_self]
    exact ((hsolve n).2.1 z hlocal).congr_of_mem (fun _ hy => hU n hy.1 _) hlocal
  · intro x
    have hzero : (0 : ℝ) ∈ Ico 0 (T 0) := ⟨le_rfl, hT 0⟩
    exact ⟨(hU 0 hzero x).trans ((hsolve 0).2.2.1 x).1,
      (hfirst 0 x hzero).trans ((hsolve 0).2.2.1 x).2⟩
  · intro t ht x
    obtain ⟨n, hn⟩ := hcover ht
    have hsecond := derivWithin_Ico_eq_of_eqOn (hle n) (hfirst n x) hn
    have hslice : U t = u n t := funext (hU n hn)
    change derivWithin (derivWithin (fun s => U s x) (Ico 0 S)) (Ico 0 S) t -
      Laplacian.laplacian (U t) x + U t x ^ p = 0
    rw [hsecond, hslice]
    exact (hsolve n).2.2.2 t hn x

end NLW

end
