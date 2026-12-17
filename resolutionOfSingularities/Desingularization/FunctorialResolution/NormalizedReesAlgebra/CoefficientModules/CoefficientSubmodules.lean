import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.BireesAlgebra
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.CoefficientSubmodules
universe u

section

open Polynomial

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.coefficientSubmodule (E J : Submodule A K) (ν : ℕ × ℕ) : Submodule A K := E ^ ν.1 * J ^ ν.2

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.coefficientSubmodule_pow (E J : Submodule A K) (k : ℕ) (ν : ℕ × ℕ) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.coefficientSubmodule E J ν ^ k = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.coefficientSubmodule E J (k • ν) := by
  simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.coefficientSubmodule, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, ← pow_mul]
  rw [mul_comm ν.1 k, mul_comm ν.2 k]

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.coefficientSubmodule_mul_coefficientSubmodule (E J : Submodule A K) (α β : ℕ × ℕ) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.coefficientSubmodule E J α * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.coefficientSubmodule E J β = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.coefficientSubmodule E J (α + β) := by
  simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.coefficientSubmodule, Prod.fst_add, Prod.snd_add, pow_add]; ring

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.coefficientSubmodule_zero (E J : Submodule A K) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.coefficientSubmodule E J 0 = 1 := by simp [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.coefficientSubmodule]

variable (K) in
def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.bigradedReesAlgebra (E J : Submodule A K) : Subalgebra A (AddMonoidAlgebra K (ℕ × ℕ)) where
  carrier := {F | ∀ ν, F.coeff ν ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.coefficientSubmodule E J ν}
  mul_mem' {F H} hF hH ν := by
    classical
    rw [AddMonoidAlgebra.coeff_mul]
    unfold Finsupp.sum
    refine Submodule.sum_mem _ fun m₁ _ => Submodule.sum_mem _ fun m₂ _ => ?_
    dsimp only
    split_ifs with h
    · rw [← h, ← _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.coefficientSubmodule_mul_coefficientSubmodule]; exact Submodule.mul_mem_mul (hF _) (hH _)
    · exact Submodule.zero_mem _
  add_mem' {F H} hF hH ν := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact Submodule.add_mem _ (hF ν) (hH ν)
  algebraMap_mem' c ν := by
    rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    split_ifs with h
    · subst h; rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.coefficientSubmodule_zero]; exact Submodule.algebraMap_mem c
    · exact Submodule.zero_mem _

open AddMonoidAlgebra in
lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.isIntegral_single_of_integralOverPowers {E J : Submodule A K} {ν : ℕ × ℕ} {x : K}
    (h : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.coefficientSubmodule E J ν) x) : IsIntegral (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.bigradedReesAlgebra K E J) (single ν x) := by
  obtain ⟨n, a, ha, he⟩ := h
  have hb : ∀ i, single ((i + 1) • ν) (a (i + 1)) ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.bigradedReesAlgebra K E J := by
    intro i μ
    rw [coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h; rw [← _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.coefficientSubmodule_pow]; exact ha (i + 1)
    · exact Submodule.zero_mem _
  refine ⟨X ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), C (⟨_, hb i⟩ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.bigradedReesAlgebra K E J) * X ^ (n - i), ?_, ?_⟩
  · apply monic_X_pow_add
    refine (degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i _
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast (by omega : n - i < n + 1))
  · have hterm : ∀ i ∈ Finset.range (n + 1),
        eval₂ (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.bigradedReesAlgebra K E J) (AddMonoidAlgebra K (ℕ × ℕ))) (single ν x)
          (C (⟨_, hb i⟩ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.bigradedReesAlgebra K E J) * X ^ (n - i)) =
        single ((n + 1) • ν) (a (i + 1) * x ^ (n - i)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [eval₂_mul, eval₂_C, eval₂_X_pow, single_pow]
      change single _ _ * single _ _ = _
      rw [single_mul_single, ← add_smul, show i + 1 + (n - i) = n + 1 by omega]
    rw [eval₂_add, eval₂_finsetSum, Finset.sum_congr rfl hterm, eval₂_X_pow, single_pow]
    have hs : ∀ (m : ℕ × ℕ) (g : ℕ → K) (s : Finset ℕ),
        ∑ i ∈ s, single m (g i) = single m (∑ i ∈ s, g i) :=
      fun m g s => (map_sum (singleAddHom m) g s).symm
    rw [hs, ← single_add, he, single_zero]

open AddMonoidAlgebra in
lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.integralOverPowers_of_isIntegral_single {E J : Submodule A K} {ν : ℕ × ℕ} {x : K}
    (h : IsIntegral (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.bigradedReesAlgebra K E J) (single ν x)) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.coefficientSubmodule E J ν) x := by
  classical
  obtain ⟨p, hp, he⟩ := h
  obtain ⟨n, hn⟩ : ∃ n, p.natDegree = n := ⟨_, rfl⟩
  obtain ⟨f, hf1, hf2⟩ : ∃ f : ℕ → ℕ × ℕ → K, (∀ k μ, f k μ ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.coefficientSubmodule E J μ) ∧
      ∀ k μ, f k μ = ((p.coeff k : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.bigradedReesAlgebra K E J) : AddMonoidAlgebra K (ℕ × ℕ)).coeff μ :=
    ⟨_, fun k μ => (p.coeff k).2 μ, fun _ _ => rfl⟩
  have E : x ^ n + ∑ k ∈ Finset.range n, f k ((n - k) • ν) * x ^ k = 0 := by
    rw [hp.as_sum, hn] at he
    have := congrArg (fun F : AddMonoidAlgebra K (ℕ × ℕ) => F.coeff (n • ν)) he
    simp only [eval₂_add, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow, single_pow] at this
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    rw [← this]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [hf2, coeff_mul_single_eq_coeff_mul ((n - k) • ν)]
    · rfl
    · intro m _
      have e : (n - k) • ν + k • ν = n • ν := by rw [← add_smul, Nat.sub_add_cancel hk.le]
      exact ⟨fun h => add_right_cancel (h.trans e.symm), fun h => h ▸ e⟩
  refine ⟨n, fun j => if j ≤ n then f (n - j) (j • ν) else 0, fun j => ?_, ?_⟩
  · dsimp only
    split_ifs
    · rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.coefficientSubmodule_pow]; exact hf1 _ _
    · exact Submodule.zero_mem _
  · have E' := congrArg (x * ·) E
    simp only [mul_add, Finset.mul_sum, mul_zero] at E'
    dsimp only
    rw [Finset.sum_range_succ, if_neg (by omega), zero_mul, add_zero]
    rw [← Finset.sum_range_reflect] at E'
    rw [← E', pow_succ']
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [if_pos (by omega), show n - (i + 1) = n - 1 - i by omega,
      show n - (n - 1 - i) = i + 1 by omega, show n - i = n - 1 - i + 1 by omega, pow_succ']
    ring

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.integralOverPowers_coefficientSubmodule_iff {E J : Submodule A K} {ν : ℕ × ℕ} {x : K} :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.coefficientSubmodule E J ν) x ↔ IsIntegral (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.bigradedReesAlgebra K E J) (AddMonoidAlgebra.single ν x) :=
  ⟨_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.isIntegral_single_of_integralOverPowers, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.integralOverPowers_of_isIntegral_single⟩

end

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.CoefficientSubmodules
