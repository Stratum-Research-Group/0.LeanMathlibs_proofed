import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.CompletedBaseChangeChart
universe w u
open scoped TensorProduct BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricTensorChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricBaseChange Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts

section
variable {p r r' c : ℕ} [Fact p.Prime] {Q : AddSubmonoid (Fin r → ℤ)} {Q' : AddSubmonoid (Fin r' → ℤ)} {S : Type w}
  [CommRing S]

noncomputable def completedBaseChangeChart (hp : p.Prime) (hToricFPairFlat : ToricFPairFlatOverMonoidAlgebra.{w} p) (hCN : AdicCompletionNoetherian.{w})
    (hRP : FormallyEtaleOfRelativelyPerfect.{w, w} p) (hCR : AdicCompletionIsRelativelyPerfect.{w} p) (hFL : FormallyEtaleOfFormallyEtaleModNilpotent.{w, w, w})
    (T : ToricAdicChartPair p Q c S) (hQ' : IsToric Q') (f : Q →+ Q') (a : Q') :
    letI := algebraMonoidAlgebra T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f
    ToricAdicChartPair p Q' c (AdicCompletion (primeAndMonomialIdeal p T.toToricFPair f a) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S)) :=
  letI := algebraMonoidAlgebra T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f
  { completedBaseChangePair hp hToricFPairFlat hCN hRP hCR hFL T.toToricFPair hQ' f a with
    α := a
    g := baseChangeToCompletion T.toToricFPair f a (baseChangeIncludeRight T.toToricFPair f T.g)
    isAdicComplete := by
      have h := AdicCompletion.isAdicComplete_self (primeAndMonomialIdeal p T.toToricFPair f a)
        (Submodule.fg_span (Set.toFinite _))
      rw [primeAndMonomialIdeal, Ideal.map_span, Set.image_pair, map_natCast] at h
      exact h }

end

section
variable {p r r' c : ℕ} [Fact p.Prime] {Q : AddSubmonoid (Fin r → ℤ)} {Q' : AddSubmonoid (Fin r' → ℤ)} {S : Type w}
  [CommRing S]

theorem prime_eq_boundaryEquation_add_mul_cofactor (T : ToricAdicChartPair p Q c S) (f : Q →+ Q') :
    letI := algebraMonoidAlgebra T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f
    ((p : ℕ) : ToricCompletedBaseChange.BaseChange Q Q' S) = baseChangeIncludeRight T.toToricFPair f T.boundaryEquation + baseChangeIncludeRight T.toToricFPair f T.uniformizerCharacter * baseChangeIncludeRight T.toToricFPair f T.g := by
  letI := algebraMonoidAlgebra T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f
  rw [← map_mul, ← map_add, ToricAdicChartPair.boundaryEquation, sub_add_cancel, map_natCast]

theorem primeAndMonomialIdeal_baseChange_eq (T : ToricAdicChartPair p Q c S) (f : Q →+ Q') :
    letI := algebraMonoidAlgebra T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f
    primeAndMonomialIdeal p T.toToricFPair f (f T.α) = Ideal.span {((p : ℕ) : ToricCompletedBaseChange.CompletedBaseChange p Q Q' S),
      algebraMap (ToricCompletedBaseChange.BaseChange Q Q' S) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S) (baseChangeIncludeRight T.toToricFPair f T.uniformizerCharacter)} := by
  letI := algebraMonoidAlgebra T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f
  rw [primeAndMonomialIdeal, ToricCompletedBaseChange.baseChangeChart_apply, includeLeft_single_map_eq_includeRight_character]; rfl

theorem baseChangeToCompletion_quotient_injective (T : ToricAdicChartPair p Q c S) (f : Q →+ Q') (m : ℕ) :
    letI := algebraMonoidAlgebra T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f
    ∀ x : ToricCompletedBaseChange.BaseChange Q Q' S, baseChangeToCompletion T.toToricFPair f (f T.α) x ∈
      Ideal.span {baseChangeToCompletion T.toToricFPair f (f T.α) (baseChangeIncludeRight T.toToricFPair f T.boundaryEquation),
        (baseChangeToCompletion T.toToricFPair f (f T.α) (baseChangeIncludeRight T.toToricFPair f T.uniformizerCharacter)) ^ m} →
      x ∈ Ideal.span {baseChangeIncludeRight T.toToricFPair f T.boundaryEquation, (baseChangeIncludeRight T.toToricFPair f T.uniformizerCharacter) ^ m} := by
  letI := algebraMonoidAlgebra T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{w} f
  intro x hx
  have hR := prime_eq_boundaryEquation_add_mul_cofactor T f
  have hS : ((p : ℕ) : ToricCompletedBaseChange.CompletedBaseChange p Q Q' S) =
      algebraMap (ToricCompletedBaseChange.BaseChange Q Q' S) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S) (baseChangeIncludeRight T.toToricFPair f T.boundaryEquation) +
      algebraMap (ToricCompletedBaseChange.BaseChange Q Q' S) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S) (baseChangeIncludeRight T.toToricFPair f T.uniformizerCharacter) *
      algebraMap (ToricCompletedBaseChange.BaseChange Q Q' S) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S) (baseChangeIncludeRight T.toToricFPair f T.g) := by
    rw [← map_mul, ← map_add, ← hR, map_natCast]
  have hle2 := span_pair_pow_add_le_span_pair_pow _ _ _ _ hS m
  rw [← primeAndMonomialIdeal_baseChange_eq T f] at hle2
  have hle1 := span_singleton_pow_le_span_pair_pow _ _ _ _ hR m
  have h2 := mem_of_algebraMap_mem_map_of_pow_le _ (Submodule.fg_span (Set.toFinite _)) hle2
    (algebraMap (ToricCompletedBaseChange.BaseChange Q Q' S) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' S) x) (by rw [map_span_pair_pow]; exact hx)
  rw [← map_span_pair_pow] at h2
  exact mem_of_algebraMap_mem_map_of_pow_le _ (Submodule.fg_span_singleton _) hle1 x h2

end

section
variable {p r r' c : ℕ} [Fact p.Prime] {Q : AddSubmonoid (Fin r → ℤ)} {Q' : AddSubmonoid (Fin r' → ℤ)} {S : Type u}
  [CommRing S]

theorem monoidAlgebraLift_completedBaseChangeChart_character (hp : p.Prime) (hToricFPairFlat : ToricFPairFlatOverMonoidAlgebra.{u} p) (hCN : AdicCompletionNoetherian.{u})
    (hRP : FormallyEtaleOfRelativelyPerfect.{u, u} p) (hCR : AdicCompletionIsRelativelyPerfect.{u} p) (hFL : FormallyEtaleOfFormallyEtaleModNilpotent.{u, u, u})
    (T : ToricAdicChartPair p Q c S) (hQ' : IsToric Q') (f : Q →+ Q') (a : Q') :
    monoidAlgebraLift (completedBaseChangeChart hp hToricFPairFlat hCN hRP hCR hFL T hQ' f a).χ = (baseChangeToCompletion T.toToricFPair f a).comp (baseChangeIncludeLeft T.toToricFPair f) := by
  apply ToricCompletedBaseChange.addMonoidAlgebra_ringHom_ext
  intro q
  rw [monoidAlgebraLift_single]; rfl

theorem completedBaseChangeChart_uniformizerCharacter (hp : p.Prime) (hToricFPairFlat : ToricFPairFlatOverMonoidAlgebra.{u} p) (hCN : AdicCompletionNoetherian.{u})
    (hRP : FormallyEtaleOfRelativelyPerfect.{u, u} p) (hCR : AdicCompletionIsRelativelyPerfect.{u} p) (hFL : FormallyEtaleOfFormallyEtaleModNilpotent.{u, u, u})
    (T : ToricAdicChartPair p Q c S) (hQ' : IsToric Q') (f : Q →+ Q') :
    (completedBaseChangeChart hp hToricFPairFlat hCN hRP hCR hFL T hQ' f (f T.α)).uniformizerCharacter = baseChangeToCompletion T.toToricFPair f (f T.α) (baseChangeIncludeRight T.toToricFPair f T.uniformizerCharacter) := by
  letI := algebraMonoidAlgebra T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} f
  show baseChangeToCompletion T.toToricFPair f (f T.α)
    (AddMonoidAlgebra.single (f T.α) (1 : ULiftInt.{u}) ⊗ₜ[AddMonoidAlgebra ULiftInt.{u} Q] (1 : S)) = _
  rw [includeLeft_single_map_eq_includeRight_character]; rfl

theorem completedBaseChangeChart_boundaryEquation (hp : p.Prime) (hToricFPairFlat : ToricFPairFlatOverMonoidAlgebra.{u} p) (hCN : AdicCompletionNoetherian.{u})
    (hRP : FormallyEtaleOfRelativelyPerfect.{u, u} p) (hCR : AdicCompletionIsRelativelyPerfect.{u} p) (hFL : FormallyEtaleOfFormallyEtaleModNilpotent.{u, u, u})
    (T : ToricAdicChartPair p Q c S) (hQ' : IsToric Q') (f : Q →+ Q') :
    (completedBaseChangeChart hp hToricFPairFlat hCN hRP hCR hFL T hQ' f (f T.α)).boundaryEquation = baseChangeToCompletion T.toToricFPair f (f T.α) (baseChangeIncludeRight T.toToricFPair f T.boundaryEquation) := by
  rw [ToricAdicChartPair.boundaryEquation, completedBaseChangeChart_uniformizerCharacter, ToricAdicChartPair.boundaryEquation, map_sub, map_sub, map_mul, map_mul, map_natCast, map_natCast]; rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricTensorChart
