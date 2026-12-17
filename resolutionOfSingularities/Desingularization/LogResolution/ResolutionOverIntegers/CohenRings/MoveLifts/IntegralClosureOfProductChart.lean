import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.FractionWithUnitDenominator
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecPropertiesHold
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IntegralClosureIdealOperations
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IntegralClosureEqExtendedContraction

def IntegralClosureSpanBaseOfProductChart (k : Type u) [Field k] : Prop := ∀ (Kb K : Type u) [Field Kb] [Algebra k Kb] [Field K] [Algebra k K]
  {N : ℕ} (ι : Kb →ₐ[k] K) (β : Fin N → K) (A : Subalgebra k Kb) (h : K) (R' : Subalgebra k K) (T : Set K)
  (p : LocalPresentation k K) (e : Fin N → Fin p.N) (G : Matrix (Fin N) (Fin N) K),
  AlgebraicIndependent ι.fieldRange β → IntermediateField.adjoin k (Set.range ι ∪ Set.range β) = ⊤ →
  IsAffineChart A → h ∈ Algebra.adjoin k ((ι '' (A : Set Kb)) ∪ Set.range β) →
  R' ∈ spec (productChart ι β A h) → T ⊆ R' → T.Finite → (∃ g ∈ T, g ≠ 0) →
  Function.Injective e → (∀ x : Kb, p.τ (ι x) = MvPowerSeries.C (ι x)) →
  (∀ b, p.τ (β b) = MvPowerSeries.C (β b) + ∑ l, MvPowerSeries.C (G b l) * MvPowerSeries.X (e l)) →
  (∀ b l, G b l ∈ R' ∧ ∃ x : Kb, ι x = G b l) → IsUnitIn R' G.det → p.PreservesSubalgebra R' →
  (∀ f ∈ T, HasCoeffsIn (integralClosureIdeal R' T) (p.τ f)) →
  integralClosureIdeal R' T = integralClosureIdeal R' (spanIn R' (ι '' {x : Kb | ι x ∈ integralClosureIdeal R' T}))

theorem integralClosureSpanBaseOfProductChart (k : Type u) [Field k] : IntegralClosureSpanBaseOfProductChart k := by
  intro Kb K _ _ _ _ N ι β A h R' T p e G _ _ _ hh hR' hT _ _ he hι hβ hG hdet hEq hst
  have hB := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.subalgebraSpec_properties k
  obtain ⟨P, _, rfl⟩ := hR'
  have hβR : ∀ b, β b ∈ localizationAt (productChart ι β A h) P := fun b =>
    Algebra.subset_adjoin (Set.mem_union_left _
      (Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_union_right _ ⟨b, rfl⟩))))
  have hPA : ∀ y ∈ Algebra.adjoin k ((ι '' (A : Set Kb)) ∪ Set.range β), y ∈ localizationAt (productChart ι β A h) P :=
    fun y hy => Algebra.subset_adjoin (Set.mem_union_left _
      (Algebra.adjoin_mono Set.subset_union_left hy))
  obtain ⟨hGG, hGi⟩ := mul_inv_eq_one_and_inv_mem _ G (fun b l => (hG b l).1) hdet
  have hspan := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties.spanIn_integralClosureIdeal_eq_and_idem hB (R := localizationAt (productChart ι β A h) P) (I := T)).1
  have hM : ∀ x, x ∈ Submodule.span (localizationAt (productChart ι β A h) P) (integralClosureIdeal (localizationAt (productChart ι β A h) P) T) ↔
      x ∈ integralClosureIdeal (localizationAt (productChart ι β A h) P) T := by
    intro x
    rw [← SetLike.mem_coe]
    exact Iff.of_eq (congrArg (x ∈ ·) hspan)
  have hTs : T ⊆ spanIn (localizationAt (productChart ι β A h) P)
      (ι '' {x : Kb | ι x ∈ integralClosureIdeal (localizationAt (productChart ι β A h) P) T}) := by
    intro f hf
    obtain ⟨u, hu, hu0, hui, huf⟩ := isFractionWithUnitDenom_of_mem_localizationAt ι β A h hh P f (hT hf)
    obtain ⟨Q, hQ⟩ := exists_evalAt_eq_of_mem_adjoin ι β A _ huf
    have hcoef : ∀ d, MvPowerSeries.coeff d (p.τ (evalAt ι β Q)) ∈
        Submodule.span (localizationAt (productChart ι β A h) P) (integralClosureIdeal (localizationAt (productChart ι β A h) P) T) := by
      intro d
      rw [hQ, map_mul, MvPowerSeries.coeff_mul]
      refine Submodule.sum_mem _ fun x _ => ?_
      exact Submodule.smul_mem _ (⟨_, hEq u (hPA u hu) x.1⟩ : localizationAt (productChart ι β A h) P)
        ((hM _).2 (hst f hf x.2))
    have hc := coeff_mem_of_expansion_evalAt_coeff_mem _ _ ι β p he G G⁻¹ hι hβ hGG hGi hβR Q hcoef
    have hQs := evalAt_mem_spanIn _ ι β hβR _ Q fun d => (hM _).1 (hc d)
    rw [hQ] at hQs
    have e1 : f = u⁻¹ * (u * f) := by field_simp
    rw [e1]
    exact Submodule.smul_mem _ (⟨u⁻¹, hui⟩ : localizationAt (productChart ι β A h) P) hQs
  apply Set.Subset.antisymm
  · refine Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties.integralClosureIdeal_mono hB le_rfl fun f hf => ?_
    exact (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties.spanIn_integralClosureIdeal_eq_and_idem hB).2.2.1 (Submodule.subset_span (hTs hf))
  · refine Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties.integralClosureIdeal_mono hB le_rfl fun x hx => ?_
    rw [← hspan]
    refine Submodule.span_mono ?_ hx
    rintro _ ⟨y, hy, rfl⟩
    exact hy

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
