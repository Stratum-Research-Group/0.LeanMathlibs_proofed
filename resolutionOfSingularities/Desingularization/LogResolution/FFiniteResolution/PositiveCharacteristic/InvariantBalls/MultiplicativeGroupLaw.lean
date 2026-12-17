import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AlgHomExt
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.BasisTorus
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TorusCharacters
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K]

noncomputable abbrev sumFinsuppEquiv : ((Fin 1 ⊕ Fin 1) →₀ ℕ) ≃ (Fin 1 →₀ ℕ) × (Fin 1 →₀ ℕ) := Finsupp.sumFinsuppEquivProdFinsupp

lemma finsupp_fin_one_eq_iff (x y : Fin 1 →₀ ℕ) : x = y ↔ x 0 = y 0 := by
  constructor
  · rintro rfl; rfl
  · intro h; exact Finsupp.ext fun i => by fin_cases i; exact h

lemma finsupp_sum_fin_one_eq_iff (x y : (Fin 1 ⊕ Fin 1) →₀ ℕ) : x = y ↔ x (Sum.inl 0) = y (Sum.inl 0) ∧ x (Sum.inr 0) = y (Sum.inr 0) := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    refine Finsupp.ext fun i => ?_
    rcases i with i | i <;> fin_cases i
    · exact h1
    · exact h2

lemma X_mul_X_eq_monomial (l r : Fin 1 ⊕ Fin 1) : (X l * X r : MvPowerSeries (Fin 1 ⊕ Fin 1) K) =
    monomial (Finsupp.single l 1 + Finsupp.single r 1) 1 := by
  rw [X, X, monomial_mul_monomial, one_mul]

lemma coeff_one_add_multiplicativeGroupLaw (d : (Fin 1 ⊕ Fin 1) →₀ ℕ) :
    coeff d (1 + (X (Sum.inl 0) + X (Sum.inr 0) + C (1 : K) * X (Sum.inl 0) * X (Sum.inr 0)) :
      MvPowerSeries (Fin 1 ⊕ Fin 1) K) =
      (if d (Sum.inl 0) = 0 ∨ d (Sum.inl 0) = 1 then 1 else 0) * (if d (Sum.inr 0) = 0 ∨ d (Sum.inr 0) = 1 then 1 else 0) := by
  rw [map_one, one_mul, X_mul_X_eq_monomial, map_add, map_add, map_add, coeff_one, coeff_X, coeff_X, coeff_monomial]
  simp only [finsupp_sum_fin_one_eq_iff, Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_apply, Finsupp.add_apply, Finsupp.coe_add,
    Pi.add_apply, reduceCtorEq, if_true, if_false, Sum.inl.injEq, Sum.inr.injEq]
  generalize d (Sum.inl 0) = a
  generalize d (Sum.inr 0) = b
  by_cases ha0 : a = 0 <;> by_cases ha1 : a = 1 <;> by_cases hb0 : b = 0 <;> by_cases hb1 : b = 1 <;>
    simp_all <;> omega
end

section
variable {K : Type u} [Field K] [Algebra k K]

lemma compExpansion_eq_C (τ₁ : PowerSeriesHom k K (Fin 1)) (τ₂ : K → MvPowerSeries (Fin 1) K) (y : K) (h₁ : τ₁ y = C y) (h₂ : τ₂ y = C y) :
    compExpansion τ₁ τ₂ y = C y := by
  refine MvPowerSeries.ext fun d => ?_
  show coeff (sumFinsuppEquiv d).1 (τ₁ (coeff (sumFinsuppEquiv d).2 (τ₂ y))) = coeff d (C y)
  rw [h₂, coeff_C, coeff_C]
  by_cases h2 : (sumFinsuppEquiv d).2 = 0
  · rw [if_pos h2, h₁, coeff_C]
    congr 1
    simp only [finsupp_fin_one_eq_iff, finsupp_sum_fin_one_eq_iff, Finsupp.fst_sumFinsuppEquivProdFinsupp, Finsupp.snd_sumFinsuppEquivProdFinsupp,
      Finsupp.coe_zero, Pi.zero_apply] at h2 ⊢
    simp [h2]
  · rw [if_neg h2, map_zero, map_zero, if_neg]
    rintro rfl; exact h2 (by simp [sumFinsuppEquiv])

lemma compExpansion_eq_C_mul_multiplicativeGroupLaw (τ₁ : PowerSeriesHom k K (Fin 1)) (τ₂ : K → MvPowerSeries (Fin 1) K) (y : K) (h₁ : τ₁ y = C y * (1 + X 0))
    (h₂ : τ₂ y = C y * (1 + X 0)) :
    compExpansion τ₁ τ₂ y = C y * (1 + (X (Sum.inl 0) + X (Sum.inr 0) + C (1 : K) * X (Sum.inl 0) * X (Sum.inr 0))) := by
  refine MvPowerSeries.ext fun d => ?_
  show coeff (sumFinsuppEquiv d).1 (τ₁ (coeff (sumFinsuppEquiv d).2 (τ₂ y))) = _
  have e1 : ∀ x : Fin 1 →₀ ℕ, (x = 0 ↔ x 0 = 0) := fun x => by rw [finsupp_fin_one_eq_iff]; rfl
  have e2 : ∀ x : Fin 1 →₀ ℕ, (x = Finsupp.single 0 1 ↔ x 0 = 1) := fun x => by rw [finsupp_fin_one_eq_iff]; simp
  have cx : ∀ x : Fin 1 →₀ ℕ, coeff x (1 + X 0 : MvPowerSeries (Fin 1) K) = if x 0 = 0 ∨ x 0 = 1 then 1 else 0 := by
    intro x
    rw [map_add, coeff_one, coeff_X]
    simp only [e1, e2]
    by_cases h0 : x 0 = 0 <;> by_cases h1' : x 0 = 1 <;> simp_all
  have hs1 : (sumFinsuppEquiv d).1 0 = d (Sum.inl 0) := Finsupp.fst_sumFinsuppEquivProdFinsupp d 0
  have hs2 : (sumFinsuppEquiv d).2 0 = d (Sum.inr 0) := Finsupp.snd_sumFinsuppEquivProdFinsupp d 0
  rw [h₂, coeff_C_mul, coeff_C_mul, coeff_one_add_multiplicativeGroupLaw, cx, hs2]
  by_cases H : d (Sum.inr 0) = 0 ∨ d (Sum.inr 0) = 1
  · rw [if_pos H, mul_one, mul_one, h₁, coeff_C_mul, cx, hs1]
  · rw [if_neg H, mul_zero, mul_zero, map_zero, map_zero, mul_zero]

lemma isGroupLaw_basisTorusPres (hA : PowerSeriesMapProperties k) (hB : PowerSeriesHomExtensionLaws k) {j : ℕ} (G : TorusGrading k K j) (a : Fin (weightRank G)) : (basisTorusPres G hB a).IsGroupLaw := by
  intro f
  let gg : Fin 1 → MvPowerSeries (Fin 1 ⊕ Fin 1) K := fun i =>
    X (Sum.inl i) + X (Sum.inr i) + (if (basisTorusPres G hB a).ε i then C (basisTorusPres G hB a).T * X (Sum.inl i) * X (Sum.inr i) else 0)
  have hgg : ∀ i, constantCoeff (gg i) = 0 := by intro i; simp [gg, basisTorusPres]
  show compExpansion (basisTorus G hB a) (basisTorus G hB a) f = subst gg (basisTorus G hB a f)
  obtain ⟨τ2, hτ2⟩ := hA.exists_powerSeriesHom_compose (basisTorus G hB a) (basisTorus G hB a)
  haveI : IsDomain (MvPowerSeries (Fin 1 ⊕ Fin 1) K) := NoZeroDivisors.to_isDomain _
  have hgen : IntermediateField.adjoin k ((degreeZeroAdjoin G : Set K) ∪ Set.range (basisCharacter G)) = ⊤ := by
    have := (isPureTranscendentalBy_basisCharacter G).2
    have e : Set.range (degreeZeroAdjoin G).val = (degreeZeroAdjoin G : Set K) := by ext z; simp
    rwa [e] at this
  have ha := hasSubst_of_constantCoeff_zero hgg
  have := hB.algHom_ext_of_range_algebraMap_subset _ τ2 (LocalRingAtCenter.compSubst gg hgg (basisTorus G hB a)) hgen (by
    rintro y (hy | ⟨b, rfl⟩)
    · rw [hτ2, LocalRingAtCenter.compSubst_apply, basisTorus_apply_of_mem_degreeZeroAdjoin G hB a y hy, subst_C]
      exact compExpansion_eq_C _ _ y (basisTorus_apply_of_mem_degreeZeroAdjoin G hB a y hy) (basisTorus_apply_of_mem_degreeZeroAdjoin G hB a y hy)
    · rw [hτ2, LocalRingAtCenter.compSubst_apply]
      by_cases hba : b = a
      · subst hba
        have h1 : basisTorus G hB b (basisCharacter G b) = C (basisCharacter G b) * (1 + X 0) := by rw [basisTorus_basisCharacter, if_pos rfl]
        rw [compExpansion_eq_C_mul_multiplicativeGroupLaw _ _ _ h1 h1, h1, subst_mul ha, subst_C, subst_add ha, subst_X ha, LocalRingAtCenter.subst_one gg hgg]
        simp [gg, basisTorusPres]
      · have h1 : basisTorus G hB a (basisCharacter G b) = C (basisCharacter G b) := by rw [basisTorus_basisCharacter, if_neg hba]
        rw [compExpansion_eq_C _ _ _ h1 h1, h1, subst_C])
  rw [← hτ2, this, LocalRingAtCenter.compSubst_apply]
end

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TorusCharacters
