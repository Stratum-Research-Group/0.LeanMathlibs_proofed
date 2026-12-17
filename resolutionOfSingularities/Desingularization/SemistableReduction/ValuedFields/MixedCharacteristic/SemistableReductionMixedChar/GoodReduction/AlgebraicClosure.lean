import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.GoodReduction.GoodReduction
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.GoodReduction

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem isAlgClosed_algebraicClosure (L : IntermediateField k Ω) : AlgClosedReduction.IsAlgClosedValued (algClosure L) := by
  intro x hx
  rw [mem_closure] at hx ⊢
  have h : IsAlgebraic (algebraicClosure L Ω) x := hx
  exact h.restrictScalars L

theorem exists_pthRoot_of_isAlgClosed [IsAlgClosed Ω] {p : ℕ} (hp : 0 < p) (L : IntermediateField k Ω) :
    AlgClosedReduction.PthRoots p (algClosure L) := by
  intro x hx
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x hp
  exact ⟨y, mem_closure.2 (IsAlgebraic.of_pow hp (hy ▸ mem_closure.1 hx)), hy⟩

theorem isIntegral_algebraicClosure [IsAlgClosed Ω] {p : ℕ} (hp : 0 < p) : SemistableReductionCriterion (k := k) (Ω := Ω) p :=
  fun L => ⟨isAlgClosed_algebraicClosure L, exists_pthRoot_of_isAlgClosed hp L⟩

theorem isUnit_integers {K : IntermediateField k Ω} (x : IsAdmissibleExtension w K) : IsUnit x ↔ w ((x : K) : Ω) = 1 :=
  (Valuation.integer.integers (restrict w K)).isUnit_iff_valuation_eq_one

theorem isLocalHom_valuationRingMap {K K' : IntermediateField k Ω} (h : K ≤ K') : IsLocalHom (valuationRingHom w h) :=
  ⟨fun a ha => (isUnit_integers a).2 ((isUnit_integers (valuationRingHom w h a)).1 ha)⟩

theorem semistable_functionField (hFF : CohomologicalFlatness.CohomologicallyFlatOfFaithfullyFlat.{u}) : SemistableModelCondition (k := k) w := by
  intro K K' h hg
  letI := closureAlgebra w K; letI := closureAlgebra w K'; letI := valuationRingAlgebra w h
  have := isTower_closure w h
  have : IsLocalHom (algebraMap (IsAdmissibleExtension w K) (IsAdmissibleExtension w K')) := isLocalHom_valuationRingMap h
  exact hFF (valuationRingOfClosure (k := k) w) (IsAdmissibleExtension w K) (IsAdmissibleExtension w K') hg

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.GoodReduction
