import Desingularization.SemistableReduction.PthRootSeries.TangentSetting
import Desingularization.SemistableReduction.PthRootSeries.DiscCoordinates
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerSumApproximation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0) (p : ℕ) {n : ℕ} (t : Fin n → K) (s : ℕ)
  (B : Set K)

def HasPowerSumApproximation (N : ℕ) (g : K) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (b c : ι → K), (∀ x, b x ∈ B) ∧ (∀ x, v (b x * c x ^ p ^ N) ≤ v g) ∧
    v (g - ∑ x, b x * c x ^ p ^ N) < v g

lemma exists_powerSum_approximation_zero (N : ℕ) : ∃ (ι : Type) (_ : Fintype ι) (b c : ι → K), (∀ x, b x ∈ B) ∧
    (∀ x, v (b x * c x ^ p ^ N) ≤ v (0 : K)) ∧ (0 : K) - ∑ x, b x * c x ^ p ^ N = 0 :=
  ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun x => x.elim, fun x => x.elim, by simp⟩

variable {v p t s B}

theorem hasPowerSumApproximation_of_ne_zero [CharP K p] (hp : p.Prime) (hgr : Desingularization.NonarchimedeanAnalysis.IsGradedPBasis v p t s) (hB : ∀ m : Desingularization.NonarchimedeanAnalysis.FinBelow n s, t m.1 ∈ B)
    (hmul : ∀ x ∈ B, ∀ y ∈ B, x * y ∈ B) (hpow : ∀ x ∈ B, x ^ p ∈ B) (h1 : (1 : K) ∈ B) :
    ∀ (N : ℕ) (h : K), h ≠ 0 → HasPowerSumApproximation v p B N h := by
  haveI : ExpChar K p := ExpChar.prime hp
  haveI := Fact.mk hp
  intro N
  induction N with
  | zero =>
    intro h hh
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ => h, fun _ => h1, fun _ => by simp, ?_⟩
    simp only [pow_zero, pow_one, one_mul, Finset.univ_unique, Finset.sum_singleton, sub_self,
      map_zero]
    exact pos_iff_ne_zero.2 ((v.ne_zero_iff).2 hh)
  | succ N ih =>
    intro h hh
    have hvh : 0 < v h := by
      rw [pos_iff_ne_zero, Ne, Valuation.zero_iff]; exact hh
    obtain ⟨a, ha⟩ := hgr.2.2 h hh
    set S := ∑ I, (∏ m, t m.1 ^ (I m : ℕ)) * a I ^ p with hSdef
    have hS : v S = v h := by
      have := Valuation.map_eq_of_sub_lt v (show v (S - h) < v h by rwa [← Valuation.map_neg, neg_sub])
      exact this
    have hex : ∀ I, ∃ (ι : Type) (_ : Fintype ι) (b c : ι → K), (∀ x, b x ∈ B) ∧
        (∀ x, v (b x * c x ^ p ^ N) ≤ v (a I)) ∧
        (a I - ∑ x, b x * c x ^ p ^ N = 0 ∨ v (a I - ∑ x, b x * c x ^ p ^ N) < v (a I)) := by
      intro I
      by_cases h0 : a I = 0
      · obtain ⟨ι, fι, b, c, hb, hbd, he⟩ := exists_powerSum_approximation_zero v p B N
        exact ⟨ι, fι, b, c, hb, fun x => by rw [h0]; exact hbd x, Or.inl (by rw [h0]; exact he)⟩
      · obtain ⟨ι, fι, b, c, hb, hbd, he⟩ := ih (a I) h0
        exact ⟨ι, fι, b, c, hb, hbd, Or.inr he⟩
    choose ι fι b c hb hbd he using hex
    let mon : (Desingularization.NonarchimedeanAnalysis.FinBelow n s → Fin p) → K := fun I => ∏ m, t m.1 ^ (I m : ℕ)
    have hmonB : ∀ I, mon I ∈ B := by
      intro I
      simp only [mon]
      refine Finset.prod_induction _ (· ∈ B) (fun x y hx hy => hmul x hx y hy) h1 (fun m _ => ?_)
      induction (I m : ℕ) with
      | zero => simpa using h1
      | succ e ihe => rw [pow_succ]; exact hmul _ ihe _ (hB m)
    have hmon0 : ∀ I, v (mon I) ≠ 0 := by
      intro I
      rw [Ne, Valuation.zero_iff]
      exact Finset.prod_ne_zero_iff.2 fun m _ => pow_ne_zero _ (hgr.2.1 m)
    refine ⟨Σ I, ι I, inferInstance, fun x => mon x.1 * b x.1 x.2 ^ p, fun x => c x.1 x.2,
      fun x => hmul _ (hmonB _) _ (hpow _ (hb _ _)), fun x => ?_, ?_⟩
    · have e1 : mon x.1 * b x.1 x.2 ^ p * c x.1 x.2 ^ p ^ (N + 1) =
          mon x.1 * (b x.1 x.2 * c x.1 x.2 ^ p ^ N) ^ p := by ring
      rw [e1, ← hS]
      refine le_trans ?_ (hgr.1 a x.1)
      have hb1 := hbd x.1 x.2
      calc v (mon x.1 * (b x.1 x.2 * c x.1 x.2 ^ p ^ N) ^ p)
          = v (mon x.1) * v (b x.1 x.2 * c x.1 x.2 ^ p ^ N) ^ p := by rw [map_mul, map_pow]
        _ ≤ v (mon x.1) * v (a x.1) ^ p := mul_le_mul_of_nonneg_left (pow_le_pow_left' hb1 _) zero_le'
        _ = _ := by rw [map_mul, map_pow]
    · have key : ∀ I, mon I * a I ^ p - ∑ x : ι I, mon I * b I x ^ p * c I x ^ p ^ (N + 1) =
          mon I * (a I - ∑ x, b I x * c I x ^ p ^ N) ^ p := by
        intro I
        rw [sub_pow_char, sum_pow_char, mul_sub, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
      have hdec : h - ∑ x : (Σ I, ι I), mon x.1 * b x.1 x.2 ^ p * c x.1 x.2 ^ p ^ (N + 1) =
          (h - S) + ∑ I, mon I * (a I - ∑ x, b I x * c I x ^ p ^ N) ^ p := by
        rw [Fintype.sum_sigma]
        simp_rw [← key]
        rw [Finset.sum_sub_distrib]
        simp only [S, mon]
        ring
      rw [hdec]
      refine lt_of_le_of_lt (Valuation.map_add v _ _) (max_lt ha ?_)
      refine Valuation.map_sum_lt v (ne_of_gt hvh) fun I _ => ?_
      rcases he I with h0 | hlt
      · rw [h0, zero_pow hp.ne_zero, mul_zero, map_zero]; exact hvh
      · rw [map_mul, map_pow]
        refine lt_of_lt_of_le ?_ ((hgr.1 a I).trans_eq hS)
        rw [map_mul, map_pow]
        exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt zero_le hp.ne_zero)
          (pos_iff_ne_zero.2 (hmon0 I))

theorem exists_fin_of_hasPowerSumApproximation {N : ℕ} {h : K} (H : HasPowerSumApproximation v p B N h) : ∃ (r : ℕ) (b a : Fin r → K), (∀ x, b x ∈ B) ∧
    (∀ x, v (b x * a x ^ p ^ N) ≤ v h) ∧ v (h - ∑ x, b x * a x ^ p ^ N) < v h := by
  obtain ⟨ι, fι, b, c, hb, hbd, he⟩ := H
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun x => b (e.symm x), fun x => c (e.symm x), fun x => hb _, fun x => hbd _, ?_⟩
  rwa [Equiv.sum_comp e.symm (fun x => b x * c x ^ p ^ N)]

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerSumApproximation
