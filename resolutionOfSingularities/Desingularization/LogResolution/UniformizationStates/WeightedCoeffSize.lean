import Desingularization.LogResolution.UniformizationStates.TaylorStarData
import Desingularization.CompleteValuedFields.WeightedCoeffNorm
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.WeierstrassDivision

open Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {θ : K →ₐ[k] PowerSeries K} {ρ c : ℝ≥0} {A : Subalgebra k K}

noncomputable abbrev weightedCoeffSize (v : Valuation K ℝ≥0) (θ : K →ₐ[k] PowerSeries K) (ρ : ℝ≥0) (g : K) (n : ℕ) :
    ℝ≥0 := Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm v ρ (θ g) n

lemma weightedCoeffSize_def (g : K) (n : ℕ) : weightedCoeffSize v θ ρ g n = v (familyCoeff θ n g) * ρ ^ n := rfl

lemma valuation_natCast_le_one (n : ℕ) : v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact v.map_add_le ih (by rw [v.map_one])

lemma weightedCoeffSize_le_gaussNorm (hS : AlmostIterativeTaylorExpansion v θ ρ A c) {g : K} (hg : g ∈ A) (n : ℕ) : weightedCoeffSize v θ ρ g n ≤ gaussNorm v θ ρ g :=
  le_ciSup (hS.conv g hg).bddAbove_range n

lemma gaussNorm_le {g : K} {B : ℝ≥0} (h : ∀ n, weightedCoeffSize v θ ρ g n ≤ B) : gaussNorm v θ ρ g ≤ B := ciSup_le h

lemma weightedCoeffSize_index_zero (hS : AlmostIterativeTaylorExpansion v θ ρ A c) (g : K) : weightedCoeffSize v θ ρ g 0 = v g := by
  rw [weightedCoeffSize_def, hS.const, pow_zero, mul_one]

lemma weightedCoeffSize_familyCoeff_mul_pow_le (hS : AlmostIterativeTaylorExpansion v θ ρ A c) {g : K} (hg : g ∈ A) (l m : ℕ) :
    weightedCoeffSize v θ ρ (familyCoeff θ l g) m * ρ ^ l ≤ max (weightedCoeffSize v θ ρ g (m + l)) (c * gaussNorm v θ ρ g) := by
  have he := hS.characterDegree g hg l m
  set C : K := ((m + l).choose l : K)
  have hsplit : familyCoeff θ m (familyCoeff θ l g) = (familyCoeff θ m (familyCoeff θ l g) - C * familyCoeff θ (m + l) g) + C * familyCoeff θ (m + l) g := by ring
  rw [weightedCoeffSize_def, mul_assoc, ← pow_add, hsplit]
  calc v ((familyCoeff θ m (familyCoeff θ l g) - C * familyCoeff θ (m + l) g) + C * familyCoeff θ (m + l) g) * ρ ^ (m + l)
      ≤ max (v (familyCoeff θ m (familyCoeff θ l g) - C * familyCoeff θ (m + l) g)) (v (C * familyCoeff θ (m + l) g)) * ρ ^ (m + l) :=
        mul_le_mul_of_nonneg_right (v.map_add _ _) (by positivity)
    _ = max (v (familyCoeff θ m (familyCoeff θ l g) - C * familyCoeff θ (m + l) g) * ρ ^ (m + l))
          (v (C * familyCoeff θ (m + l) g) * ρ ^ (m + l)) := max_mul_of_nonneg _ _ (by positivity)
    _ ≤ _ := by
        refine max_le (le_max_of_le_right he) (le_max_of_le_left ?_)
        rw [map_mul, weightedCoeffSize_def, mul_assoc]
        calc v C * (v (familyCoeff θ (m + l) g) * ρ ^ (m + l)) ≤ 1 * (v (familyCoeff θ (m + l) g) * ρ ^ (m + l)) :=
              mul_le_mul_of_nonneg_right (valuation_natCast_le_one _) (by positivity)
          _ = _ := one_mul _

lemma exists_dominant_weightedCoeffSize_eq_gaussNorm (hS : AlmostIterativeTaylorExpansion v θ ρ A c) {g : K} (hg : g ∈ A) (hg0 : g ≠ 0) :
    ∃ i, (∀ m, m ≠ i → weightedCoeffSize v θ ρ g m < weightedCoeffSize v θ ρ g i) ∧ weightedCoeffSize v θ ρ g i = gaussNorm v θ ρ g := by
  have hvg : 0 < v g := by rw [pos_iff_ne_zero, Ne, Valuation.zero_iff]; exact hg0
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp ((hS.conv g hg).eventually_lt_const hvg)
  obtain ⟨i, -, hi⟩ := (Finset.range (N0 + 1)).exists_max_image (weightedCoeffSize v θ ρ g)
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hall : ∀ n, weightedCoeffSize v θ ρ g n ≤ weightedCoeffSize v θ ρ g i := by
    intro n
    by_cases hn : n < N0 + 1
    · exact hi n (Finset.mem_range.mpr hn)
    · calc weightedCoeffSize v θ ρ g n ≤ v g := (hN0 n (by omega)).le
        _ = weightedCoeffSize v θ ρ g 0 := (weightedCoeffSize_index_zero hS g).symm
        _ ≤ _ := hi 0 (Finset.mem_range.mpr (Nat.succ_pos _))
  have hipos : 0 < weightedCoeffSize v θ ρ g i := lt_of_lt_of_le (by rw [weightedCoeffSize_index_zero hS]; exact hvg) (hall 0)
  refine ⟨i, fun m hm => lt_of_le_of_ne (hall m) fun heq => hm ?_, le_antisymm (weightedCoeffSize_le_gaussNorm hS hg i) (gaussNorm_le hall)⟩
  have hcm : familyCoeff θ m g ≠ 0 := by
    intro h0
    rw [← heq, weightedCoeffSize_def, h0, map_zero, zero_mul] at hipos
    exact lt_irrefl _ hipos
  exact hS.irr _ _ m i hcm heq

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {θ : K →ₐ[k] PowerSeries K} {ρ c : ℝ≥0} {A : Subalgebra k K}

lemma valuation_natCast_eq_one_of_ne_zero {p : ℕ} [hp : Fact p.Prime] [CharP K p] {n : ℕ} (hn : (n : K) ≠ 0) :
    v (n : K) = 1 := by
  have hfr : (n : K) ^ p = n := by
    have := map_natCast (frobenius K p) n
    rwa [frobenius_def] at this
  have h0 : 0 < v (n : K) := by rw [pos_iff_ne_zero, Ne, Valuation.zero_iff]; exact hn
  refine le_antisymm (valuation_natCast_le_one n) (not_lt.mp fun hlt => ?_)
  have := pow_lt_self_of_lt_one₀ h0 hlt hp.out.one_lt
  rw [← map_pow, hfr] at this
  exact lt_irrefl _ this

lemma dominant_weightedCoeffSize_familyCoeff (hS : AlmostIterativeTaylorExpansion v θ ρ A c) {g : K} (hg : g ∈ A) {i l : ℕ}
    (hi : ∀ m, m ≠ i → weightedCoeffSize v θ ρ g m < weightedCoeffSize v θ ρ g i) (hipos : 0 < weightedCoeffSize v θ ρ g i) (hl : l ≤ i)
    (hC : v ((i.choose l : ℕ) : K) = 1) :
    (∀ m, m ≠ i - l → weightedCoeffSize v θ ρ (familyCoeff θ l g) m < weightedCoeffSize v θ ρ (familyCoeff θ l g) (i - l)) ∧
      weightedCoeffSize v θ ρ (familyCoeff θ l g) (i - l) * ρ ^ l = weightedCoeffSize v θ ρ g i := by
  have hgn : gaussNorm v θ ρ g = weightedCoeffSize v θ ρ g i := by
    refine le_antisymm (gaussNorm_le fun m => ?_) (weightedCoeffSize_le_gaussNorm hS hg i)
    by_cases h : m = i
    · rw [h]
    · exact (hi m h).le
  have hc : c * weightedCoeffSize v θ ρ g i < weightedCoeffSize v θ ρ g i := by
    calc c * weightedCoeffSize v θ ρ g i < 1 * weightedCoeffSize v θ ρ g i := mul_lt_mul_of_pos_right hS.lt hipos
      _ = _ := one_mul _
  have hval : weightedCoeffSize v θ ρ (familyCoeff θ l g) (i - l) * ρ ^ l = weightedCoeffSize v θ ρ g i := by
    have he := hS.characterDegree g hg l (i - l)
    rw [Nat.sub_add_cancel hl, hgn] at he
    set C : K := (i.choose l : K)
    have hsplit : familyCoeff θ (i - l) (familyCoeff θ l g) =
        (familyCoeff θ (i - l) (familyCoeff θ l g) - C * familyCoeff θ i g) + C * familyCoeff θ i g := by ring
    have hWeightedCoeffEq : v (C * familyCoeff θ i g) * ρ ^ i = weightedCoeffSize v θ ρ g i := by
      rw [map_mul, hC, one_mul]; rfl
    have hlt : v (familyCoeff θ (i - l) (familyCoeff θ l g) - C * familyCoeff θ i g) < v (C * familyCoeff θ i g) := by
      have := lt_of_le_of_lt he (hc.trans_eq hWeightedCoeffEq.symm)
      exact lt_of_mul_lt_mul_right this (by positivity)
    rw [weightedCoeffSize_def, mul_assoc, ← pow_add, Nat.sub_add_cancel hl, hsplit, v.map_add_eq_of_lt_right hlt,
      hWeightedCoeffEq]
  refine ⟨fun m hm => ?_, hval⟩
  have hs := weightedCoeffSize_familyCoeff_mul_pow_le hS hg l m
  rw [hgn] at hs
  have hml : m + l ≠ i := fun h => hm (by omega)
  have h1 : weightedCoeffSize v θ ρ (familyCoeff θ l g) m * ρ ^ l < weightedCoeffSize v θ ρ (familyCoeff θ l g) (i - l) * ρ ^ l := by
    rw [hval]; exact lt_of_le_of_lt hs (max_lt (hi _ hml) hc)
  exact lt_of_mul_lt_mul_right h1 (by positivity)

end

lemma choose_prime_pow_mul_modEq {p : ℕ} [hp : Fact p.Prime] (a r : ℕ) : (p ^ a * r).choose (p ^ a) ≡ r [MOD p] := by
  induction a with
  | zero => simp [Nat.ModEq]
  | succ a ih =>
    have hp0 : 0 < p := hp.out.pos
    refine (Choose.choose_modEq_choose_mod_mul_choose_div_nat).trans ?_
    have h1 : p ^ (a + 1) * r = p * (p ^ a * r) := by ring
    have h2 : p ^ (a + 1) = p * p ^ a := by ring
    rw [h1, h2, Nat.mul_mod_right, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp0,
      Nat.mul_div_cancel_left _ hp0, Nat.choose_self, one_mul]
    exact ih

lemma choose_prime_pow_mul_add_modEq_one {p : ℕ} [hp : Fact p.Prime] (a : ℕ) :
    ∀ M r, r < p ^ a → (p ^ a * M + r).choose (p ^ a * M) ≡ 1 [MOD p] := by
  induction a with
  | zero =>
    intro M r hr
    simp only [pow_zero, Nat.lt_one_iff] at hr
    subst hr
    simp [Nat.ModEq]
  | succ a ih =>
    intro M r hr
    have hp0 : 0 < p := hp.out.pos
    refine (Choose.choose_modEq_choose_mod_mul_choose_div_nat).trans ?_
    have e1 : p ^ (a + 1) * M = p * (p ^ a * M) := by ring
    have hmd := Nat.mod_add_div r p
    have e2 : p ^ (a + 1) * M + r = r % p + p * (p ^ a * M + r / p) := by
      rw [e1, mul_add]; omega
    have hn : (p ^ (a + 1) * M + r) % p = r % p := by
      rw [e2, Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hn' : (p ^ (a + 1) * M + r) / p = p ^ a * M + r / p := by
      rw [e2, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt (Nat.mod_lt _ hp0), zero_add]
    have hk : p ^ (a + 1) * M % p = 0 := by rw [e1, Nat.mul_mod_right]
    have hk' : p ^ (a + 1) * M / p = p ^ a * M := by rw [e1, Nat.mul_div_cancel_left _ hp0]
    rw [hn, hn', hk, hk', Nat.choose_zero_right, one_mul]
    refine ih M (r / p) ?_
    rw [Nat.div_lt_iff_lt_mul hp0, ← pow_succ]; exact hr

end Desingularization.LogResolution.AlgClosedValuedFields.WeierstrassDivision
