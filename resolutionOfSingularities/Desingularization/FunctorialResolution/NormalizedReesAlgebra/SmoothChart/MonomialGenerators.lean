import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.SmoothCharts
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.BigradedReesAlgebra
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.GradedEvaluation
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.MonomialGenerators
universe u

section

open Pointwise

section
variable {A : Type u} [CommRing A] {r : ℕ}

def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.idealOfType (𝔞 𝔡 : Ideal A) (d : ℕ) (i : Fin 4) : Ideal A :=
  if i = 0 then 𝔞 ^ (2 * d) else if i = 1 then 𝔞 ^ (2 * d) else if i = 2 then 𝔞 ^ d * 𝔡 else 𝔡 ^ 2

def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exponentOfType (i : Fin 4) : ℕ := if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 3 else 4

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator (τ : Fin r → Fin 4) (x : Fin r → A) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r :=
  ∏ D, algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (x D) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D ^ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exponentOfType (τ D)

def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.generatorSet (𝔞 𝔡 : Ideal A) (d : ℕ) (D : Fin r) : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) :=
  {w | ∃ (i : Fin 4) (x : A), x ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.idealOfType 𝔞 𝔡 d i ∧ w = algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) x * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D ^ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exponentOfType i}

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ofIdeal_mul_span_le_span_generatorSet (𝔞 𝔡 : Ideal A) (d : ℕ) (D : Fin r) (i : Fin 4) (v : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)
    (hv : v = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D ^ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exponentOfType i) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.idealOfType 𝔞 𝔡 d i) * Submodule.span A {v} ≤ Submodule.span A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.generatorSet 𝔞 𝔡 d D) := by
  refine Submodule.mul_le.2 fun m hm n hn => ?_
  obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.1 hm
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hn
  rw [mul_smul_comm]
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨i, a, ha, by rw [hv]; rfl⟩)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.weightedFactor_le_span_generatorSet (𝔞 𝔡 : Ideal A) (d : ℕ) (D : Fin r) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor 𝔞 𝔡 d D ≤ Submodule.span A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.generatorSet 𝔞 𝔡 d D) := by
  unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor
  refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
  · intro w hw
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.1 hw
    exact Submodule.subset_span ⟨0, a, by simpa [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.idealOfType] using ha, by simp [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exponentOfType]⟩
  · exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ofIdeal_mul_span_le_span_generatorSet 𝔞 𝔡 d D 1 _ (by simp [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exponentOfType])
  · exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ofIdeal_mul_span_le_span_generatorSet 𝔞 𝔡 d D 2 _ (by simp [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exponentOfType])
  · exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ofIdeal_mul_span_le_span_generatorSet 𝔞 𝔡 d D 3 _ (by simp [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exponentOfType])

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.prod_weightedFactor_le_span_prod_generatorSet (𝔞 : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) (s : Finset (Fin r)) :
    ∏ D ∈ s, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor 𝔞 (𝔡 D) d D ≤ Submodule.span A (∏ D ∈ s, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.generatorSet 𝔞 (𝔡 D) d D) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact Submodule.one_eq_span_one_set.le
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ← Submodule.span_mul_span]
    exact mul_le_mul' (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.weightedFactor_le_span_generatorSet 𝔞 (𝔡 a) d a) ih

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exists_monomialGenerator_of_mem_prod (𝔞 : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) {g : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r}
    (hg : g ∈ ∏ D, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.generatorSet 𝔞 (𝔡 D) d D) :
    ∃ (τ : Fin r → Fin 4) (x : Fin r → A), (∀ D, x D ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.idealOfType 𝔞 (𝔡 D) d (τ D)) ∧ g = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator τ x := by
  obtain ⟨w, hw, rfl⟩ := (Set.mem_finsetProd _ _ _).1 hg
  choose τ x hx hwe using fun D => hw (Finset.mem_univ D)
  exact ⟨τ, x, hx, Finset.prod_congr rfl fun D _ => hwe D⟩

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.finset_prod_mem_prod_submodule {ι : Type*} [DecidableEq ι] {K : Type u} [CommRing K] [Algebra A K] (s : Finset ι)
    {x : ι → K} {p : ι → Submodule A K} (h : ∀ i ∈ s, x i ∈ p i) : ∏ i ∈ s, x i ∈ ∏ i ∈ s, p i := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact Submodule.one_le.1 le_rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Submodule.mul_mem_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.algebraMap_mul_pow_mem_weightedFactor (𝔞 𝔡 : Ideal A) (d : ℕ) (D : Fin r) (i : Fin 4) {a : A} (ha : a ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.idealOfType 𝔞 𝔡 d i) :
    algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D ^ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exponentOfType i ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor 𝔞 𝔡 d D := by
  unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
  rcases hi with rfl | rfl | rfl | rfl
  · simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.idealOfType, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exponentOfType, if_true, pow_zero, mul_one] at ha ⊢
    exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_map_of_mem ha)))
  · simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.idealOfType, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exponentOfType] at ha ⊢
    simp only [Fin.mk_one, one_ne_zero, if_false, if_true, pow_one] at ha ⊢
    exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right
      (Submodule.mul_mem_mul (Submodule.mem_map_of_mem ha) (Submodule.mem_span_singleton_self _))))
  · simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.idealOfType, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exponentOfType] at ha ⊢
    simp (config := {decide := true}) only [if_false, if_true, Fin.reduceEq] at ha ⊢
    exact Submodule.mem_sup_left (Submodule.mem_sup_right
      (Submodule.mul_mem_mul (Submodule.mem_map_of_mem ha) (Submodule.mem_span_singleton_self _)))
  · simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.idealOfType, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exponentOfType] at ha ⊢
    simp (config := {decide := true}) only [if_false, if_true, Fin.reduceEq] at ha ⊢
    exact Submodule.mem_sup_right
      (Submodule.mul_mem_mul (Submodule.mem_map_of_mem ha) (Submodule.mem_span_singleton_self _))

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator_mem_prod_weightedFactor (𝔞 : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) (τ : Fin r → Fin 4) (x : Fin r → A)
    (hx : ∀ D, x D ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.idealOfType 𝔞 (𝔡 D) d (τ D)) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator τ x ∈ ∏ D, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor 𝔞 (𝔡 D) d D :=
  _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.finset_prod_mem_prod_submodule _ fun D _ => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.algebraMap_mul_pow_mem_weightedFactor 𝔞 (𝔡 D) d D (τ D) (hx D)

end

section
set_option synthInstance.maxHeartbeats 400000
variable {A : Type u} [CommRing A] {r : ℕ}

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.integralOverPowers_of_mem {K : Type u} [CommRing K] [Algebra A K] {N : Submodule A K} {x : K} (hx : x ∈ N) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule N x := by
  refine ⟨0, fun i => if i = 1 then -x else 0, fun i => ?_, ?_⟩
  · by_cases h : i = 1
    · subst h; simpa using N.neg_mem hx
    · simp only [h, if_false]; exact Submodule.zero_mem _
  · simp

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ofIdeal_mul_eq {K : Type u} [CommRing K] [Algebra A K] (I J : Ideal A) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (K := K) (I * J) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal I * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal J :=
  Submodule.map_mul I J (Algebra.ofId A K)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.mem_degree_zero_of_mem_mul_pow {K : Type u} [CommRing K] [Algebra A K] {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {𝔈 : Submodule A K} {IS : Ideal A}
    (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) {j : ℕ} {x : K} (hx : x ∈ (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) ^ j) : x ∈ Q.piece (0, j) := by
  refine (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_iff hQ (0, j) x).2 (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.integralOverPowers_of_mem ?_)
  show x ∈ 𝔈 ^ (0 + j) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ j
  rw [zero_add, ← mul_pow]; exact hx

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.mem_degree_one_zero_of_mem {K : Type u} [CommRing K] [Algebra A K] {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {𝔈 : Submodule A K} {IS : Ideal A}
    (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) {x : K} (hx : x ∈ 𝔈) : x ∈ Q.piece (1, 0) := by
  refine (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_iff hQ (1, 0) x).2 (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.integralOverPowers_of_mem ?_)
  show x ∈ 𝔈 ^ (1 + 0) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ 0
  rw [add_zero, pow_one, pow_zero, mul_one]; exact hx

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.span_prod_generatorSet_le_prod_weightedFactor (𝔞 : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) :
    Submodule.span A (∏ D, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.generatorSet 𝔞 (𝔡 D) d D) ≤ ∏ D, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor 𝔞 (𝔡 D) d D := by
  classical
  refine Submodule.span_le.2 fun w hw => ?_
  obtain ⟨g, hg, rfl⟩ := (Set.mem_finsetProd _ _ _).1 hw
  refine _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.finset_prod_mem_prod_submodule _ fun D _ => ?_
  obtain ⟨i, a, ha, he⟩ := hg (Finset.mem_univ D)
  rw [he]; exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.algebraMap_mul_pow_mem_weightedFactor 𝔞 (𝔡 D) d D i ha

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.algebraMap_mul_monomialGenerator_mem (𝔟 𝔞 IS : Ideal A) (𝔡 : Fin r → Ideal A) (d α β : ℕ) {a : A}
    (ha : a ∈ 𝔟 ^ α * IS ^ (β + 1)) (τ : Fin r → Fin 4) (g : Fin r → A) (hg : ∀ D, g D ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.idealOfType 𝔞 (𝔡 D) d (τ D)) :
    algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator τ g ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule (𝔟 ^ α * IS ^ β) 𝔞 𝔡 d * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS := by
  have e : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule (𝔟 ^ α * IS ^ β) 𝔞 𝔡 d * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS =
      _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (𝔟 ^ α * IS ^ (β + 1)) * ∏ D, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor 𝔞 (𝔡 D) d D := by
    unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule
    rw [pow_succ, ← mul_assoc, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ofIdeal_mul_eq (𝔟 ^ α * IS ^ β) IS]
    ring
  rw [e]
  exact Submodule.mul_mem_mul (Submodule.mem_map_of_mem ha) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator_mem_prod_weightedFactor 𝔞 𝔡 d τ g hg)

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.span_chart_generators_eq_top (𝔟 𝔞 IS : Ideal A) (𝔡 : Fin r → Ideal A) (d α β : ℕ) (hα : 1 ≤ α)
    (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule (𝔟 ^ α * IS ^ β) 𝔞 𝔡 d) IS) {n n' : ℕ} {m₁ m₂ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r}
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    Ideal.span {x : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.ChartRing Q h₁ h₂ | ∃ f ∈ 𝔟, ∃ s ∈ IS, ∃ (τ : Fin r → Fin 4) (g : Fin r → A),
      (∀ D, g D ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.idealOfType 𝔞 (𝔡 D) d (τ D)) ∧ ∃ h : algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (f ^ α * s ^ β) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator τ g *
        algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) s ∈ Q.piece (0, 1), x = _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.toChartRing Q h₁ h₂ (Q.generator h)} = ⊤ := by
  classical
  by_contra hne
  obtain ⟨P, hPmax, hle⟩ := Ideal.exists_le_maximal _ hne
  have hP : P.IsPrime := hPmax.isPrime
  set φ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.toChartRing Q h₁ h₂ with hφ
  set 𝔈 := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule (𝔟 ^ α * IS ^ β) 𝔞 𝔡 d with h𝔈
  have hS : ∀ f ∈ 𝔟, ∀ s ∈ IS, ∀ (τ : Fin r → Fin 4) (g : Fin r → A), (∀ D, g D ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.idealOfType 𝔞 (𝔡 D) d (τ D)) →
      ∀ h : algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (f ^ α * s ^ β) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator τ g * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) s ∈ Q.piece (0, 1),
      φ (Q.generator h) ∈ P :=
    fun f hf s hs τ g hg h => hle (Ideal.subset_span ⟨f, hf, s, hs, τ, g, hg, h, rfl⟩)
  have hu : IsUnit (φ (Q.generator h₂)) := by
    have h1 : IsUnit (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂)) :=
      IsLocalization.Away.algebraMap_isUnit _
    rw [map_mul] at h1
    exact (isUnit_of_mul_isUnit_right h1).map (algebraMap (Q.Chart h₁ h₂) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.ChartRing Q h₁ h₂))
  have hnP : φ (Q.generator h₂) ∉ P := fun h => hPmax.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)
  obtain ⟨N, c, hc, heq⟩ := (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_iff hQ (0, n' + 1) m₂).1 h₂
  have hJ : 𝔈 ^ ((0, n' + 1).1 + (0, n' + 1).2) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ (0, n' + 1).2 = (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) ^ (n' + 1) := by
    show 𝔈 ^ (0 + (n' + 1)) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ (n' + 1) = _
    rw [zero_add, mul_pow]
  have hci : ∀ i, c (i + 1) ∈ (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) ^ ((n' + 1) * (i + 1)) := fun i => by
    rw [pow_mul, ← hJ]; exact hc (i + 1)
  have hmc : ∀ i, c (i + 1) ∈ Q.piece (0, (n' + 1) * (i + 1)) := fun i => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.mem_degree_zero_of_mem_mul_pow hQ (hci i)
  have hid : Q.generator h₂ ^ (N + 1) + ∑ i ∈ Finset.range (N + 1), Q.generator (hmc i) * Q.generator h₂ ^ (N - i) = 0 := by
    have hinj : Function.Injective (Q.bigradedAlgebra.val) := Subtype.val_injective
    apply hinj
    simp only [map_add, map_sum, map_mul, map_pow, map_zero, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.coe_bigradedGenerator, AddMonoidAlgebra.single_pow,
      AddMonoidAlgebra.single_mul_single]
    have hterm : ∀ i ∈ Finset.range (N + 1),
        AddMonoidAlgebra.single ((0, (n' + 1) * (i + 1)) + (N - i) • ((0 : ℕ), n' + 1))
          (c (i + 1) * m₂ ^ (N - i))
          = AddMonoidAlgebra.single ((N + 1) • ((0 : ℕ), n' + 1)) (c (i + 1) * m₂ ^ (N - i)) := by
      intro i hi
      obtain ⟨k, rfl⟩ : ∃ k, N = i + k := ⟨N - i, by have := Finset.mem_range.1 hi; omega⟩
      congr 1
      ext
      · simp
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        rw [show i + k - i = k by omega]; ring
    rw [Finset.sum_congr rfl hterm, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.sum_single_eq_single_sum, ← AddMonoidAlgebra.single_add, heq,
      AddMonoidAlgebra.single_zero]
  have hφid : φ (Q.generator h₂) ^ (N + 1) + ∑ i ∈ Finset.range (N + 1), φ (Q.generator (hmc i)) * φ (Q.generator h₂) ^ (N - i) = 0 := by
    have h0 := congrArg φ hid
    rw [φ.map_add, map_sum φ, φ.map_zero, φ.map_pow] at h0
    rw [← h0]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [φ.map_mul, φ.map_pow]
  have hex : ∃ i ∈ Finset.range (N + 1), φ (Q.generator (hmc i)) ∉ P := by
    by_contra hall
    push Not at hall
    have hsum : ∑ i ∈ Finset.range (N + 1), φ (Q.generator (hmc i)) * φ (Q.generator h₂) ^ (N - i) ∈ P :=
      Ideal.sum_mem _ (fun i hi => P.mul_mem_right _ (hall i hi))
    have : φ (Q.generator h₂) ^ (N + 1) ∈ P := by
      rw [eq_neg_of_add_eq_zero_left hφid]; exact P.neg_mem hsum
    exact hnP (hP.mem_of_pow_mem _ this)
  obtain ⟨i, -, hi⟩ := hex
  have hj : (n' + 1) * (i + 1) = ((n' + 1) * i + n') + 1 := by ring
  have hx : c (i + 1) ∈ (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) ^ (((n' + 1) * i + n') * 1 + 1) := by
    rw [mul_one, ← hj]; exact hci i
  have hne' : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval Q φ (((n' + 1) * i + n') + 1) (1 * c (i + 1)) ∉ P := by
    rw [one_mul, ← hj, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval_of_mem (hmc i)]; exact hi
  rw [mul_one, pow_succ] at hx
  have hB := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exists_mul_gradedEval_not_mem_of_mem_mul P (w := 1) (j := ((n' + 1) * i + n') + 1) (fun y hy => by
    rw [one_mul]; exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.mem_degree_zero_of_mem_mul_pow hQ (by rw [pow_succ]; exact hy)) hx hne'
  obtain ⟨a, ha, b, hb, hab⟩ := hB
  have haM : a ∈ Q.piece (0, (n' + 1) * i + n') := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.mem_degree_zero_of_mem_mul_pow hQ ha
  have hbM : b ∈ Q.piece (0, 1) := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.mem_degree_zero_of_mem_mul_pow hQ (by rw [pow_one]; exact hb)
  rw [one_mul, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval_mul haM hbM] at hab
  have hb1 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval Q φ 1 (1 * b) ∉ P := by
    rw [one_mul]; exact fun h => hab (P.mul_mem_left _ h)
  have hb' : b ∈ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (𝔟 ^ α * IS ^ β) * ∏ D, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor 𝔞 (𝔡 D) d D) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS := hb
  have hC := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exists_mul_gradedEval_not_mem_of_mem_mul P (w := 1) (j := 1) (fun y hy => by
    rw [one_mul]; exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.mem_degree_zero_of_mem_mul_pow hQ (by rw [pow_one]; exact hy)) hb' hb1
  obtain ⟨a₁, ha₁, t', ht', h1⟩ := hC
  obtain ⟨t₀, ht₀, rfl⟩ := Submodule.mem_map.1 ht'
  rw [one_mul, mul_comm a₁] at h1
  simp only [Algebra.linearMap_apply] at h1
  have hC2 := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exists_mul_gradedEval_not_mem_of_mem_mul P (j := 1) (w := algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) t₀) (fun y hy => by
    rw [mul_comm]; exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.mem_degree_zero_of_mem_mul_pow hQ (by rw [pow_one]; exact Submodule.mul_mem_mul hy ht')) ha₁ h1
  obtain ⟨c', hc', p, hp, h2⟩ := hC2
  obtain ⟨c₀, hc₀, rfl⟩ := Submodule.mem_map.1 hc'
  rw [← mul_assoc] at h2
  have hD := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exists_gradedEval_not_mem_of_mem_span P (j := 1) (w := algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) t₀ * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c₀) (fun y hy => by
    have hy' := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.span_prod_generatorSet_le_prod_weightedFactor 𝔞 𝔡 d hy
    have : algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) t₀ * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c₀ * y =
      (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c₀ * y) * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) t₀ := by ring
    rw [this]
    exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.mem_degree_zero_of_mem_mul_pow hQ (by rw [pow_one]; exact Submodule.mul_mem_mul (Submodule.mul_mem_mul hc' hy') ht'))
    (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.prod_weightedFactor_le_span_prod_generatorSet 𝔞 𝔡 d Finset.univ hp) h2
  obtain ⟨gq, hgq, h3⟩ := hD
  obtain ⟨τ, g, hg, rfl⟩ := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exists_monomialGenerator_of_mem_prod 𝔞 𝔡 d hgq
  have hct : c₀ * t₀ ∈ 𝔟 ^ α * IS ^ (β + 1) := by
    rw [pow_succ, ← mul_assoc]; exact Ideal.mul_mem_mul hc₀ ht₀
  have e3 : algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) t₀ * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c₀ * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator τ g =
      _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator τ g * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (c₀ * t₀) := by rw [map_mul]; ring
  rw [e3] at h3
  have hE := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exists_mul_gradedEval_not_mem_of_mem_mul P (j := 1) (w := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator τ g) (M₁ := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (𝔟 ^ α)) (M₂ := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (IS ^ (β + 1)))
    (fun y hy => by
      rw [← _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ofIdeal_mul_eq] at hy
      obtain ⟨a', ha', rfl⟩ := Submodule.mem_map.1 hy
      rw [mul_comm]
      exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.mem_degree_zero_of_mem_mul_pow hQ (by rw [pow_one]; exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.algebraMap_mul_monomialGenerator_mem 𝔟 𝔞 IS 𝔡 d α β ha' τ g hg))
    (by rw [← _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ofIdeal_mul_eq]; exact Submodule.mem_map_of_mem hct) h3
  obtain ⟨b', hb'', t'', ht'', h4⟩ := hE
  obtain ⟨b₀, hb₀, rfl⟩ := Submodule.mem_map.1 hb''
  obtain ⟨u₀, hu₀, rfl⟩ := Submodule.mem_map.1 ht''
  have h5 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval Q φ 1 (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) b₀ * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) u₀ * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator τ g)) ∉ P := by
    have : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator τ g * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) b₀ * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) u₀) =
      algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) b₀ * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) u₀ * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator τ g) := by ring
    simp only [Algebra.linearMap_apply] at h4
    rw [this] at h4; exact h4
  obtain ⟨f, hf, h6⟩ := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exists_pow_gradedEval_not_mem P 𝔟 α hα (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) u₀ * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator τ g) (fun y hy => by
    rw [← mul_assoc, ← map_mul]
    exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.mem_degree_zero_of_mem_mul_pow hQ (by rw [pow_one]; exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.algebraMap_mul_monomialGenerator_mem 𝔟 𝔞 IS 𝔡 d α β (Ideal.mul_mem_mul hy hu₀) τ g hg))
    hb₀ h5
  have h7 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval Q φ 1 (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) u₀ * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (f ^ α) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator τ g)) ∉ P := by
    have : algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (f ^ α) * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) u₀ * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator τ g) =
      algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) u₀ * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (f ^ α) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator τ g) := by ring
    rw [this] at h6; exact h6
  obtain ⟨s, hs, h8⟩ := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exists_pow_gradedEval_not_mem P IS (β + 1) (by omega) (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (f ^ α) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator τ g) (fun y hy => by
    have hyf : y * f ^ α ∈ 𝔟 ^ α * IS ^ (β + 1) := by
      rw [mul_comm y]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hf α) hy
    have hg' := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.algebraMap_mul_monomialGenerator_mem 𝔟 𝔞 IS 𝔡 d α β hyf τ g hg
    rw [← mul_assoc, ← map_mul]
    exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.mem_degree_zero_of_mem_mul_pow hQ (by rw [pow_one]; exact hg')) hu₀ h7
  have hmem : algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (f ^ α * s ^ β) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator τ g * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) s ∈ Q.piece (0, 1) := by
    have : algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (f ^ α * s ^ β) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator τ g * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) s =
        algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (f ^ α * s ^ (β + 1)) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator τ g := by simp only [map_mul, map_pow]; ring
    rw [this]
    have hfs : f ^ α * s ^ (β + 1) ∈ 𝔟 ^ α * IS ^ (β + 1) :=
      Ideal.mul_mem_mul (Ideal.pow_mem_pow hf α) (Ideal.pow_mem_pow hs _)
    have hg' := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.algebraMap_mul_monomialGenerator_mem 𝔟 𝔞 IS 𝔡 d α β hfs τ g hg
    exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.mem_degree_zero_of_mem_mul_pow hQ (by rw [pow_one]; exact hg')
  have e8 : algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (s ^ (β + 1)) * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (f ^ α) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator τ g) =
      algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (f ^ α * s ^ β) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator τ g * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) s := by
    simp only [map_mul, map_pow]; ring
  rw [e8, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval_of_mem hmem] at h8
  exact h8 (hS f hf s hs τ g hg hmem)

end

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.MonomialGenerators
