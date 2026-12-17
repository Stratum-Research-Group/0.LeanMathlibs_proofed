import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.BaseChangeChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.BaseChangeToAdjoinQuotient
universe u
open scoped TensorProduct BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
namespace MonomialBaseChange
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricBaseChange (monoidAlgebraLift monoidAlgebraLift_single baseChangeIncludeRight primeAndMonomialIdeal baseChangeToCompletion baseChangeIncludeLeft baseChangeLift baseChangeLift_baseChangeIncludeLeft baseChangeLift_baseChangeIncludeRight includeLeft_single_map_eq_includeRight_character baseChange_induction exists_baseChange_sub_eq_mk_pow_mul exists_sub_eq_mk_pow_mul_of_baseChange_approx
  exists_baseChange_lift_of_tensor mem_ideal_of_eq_mk_pow_mul)

section
variable {Λ : Type u} [CommRing Λ] {K K' : Type u} [Field K] [Algebra Λ K] [Field K'] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K'] {p : ℕ} {A : Subalgebra Λ K} {r l : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
  {e : Fin r → Kˣ} {α β : Fin r → ℤ} (T : ToricAdicChart p A Q e α β) {Q' : AddSubmonoid (Fin (r + l) → ℤ)}
  (hQ : ∀ q ∈ Q, Fin.append q 0 ∈ Q') (hα' : Fin.append α 0 ∈ Q') (tt : Fin l → K'ˣ) (m : ℕ)

noncomputable def uniformizerMonomial : adjoinMonomials A Q' (appendUnits e tt) :=
  ⟨unitMonomial (appendUnits e tt) (Fin.append α 0), Algebra.subset_adjoin (Or.inr ⟨_, hα', rfl⟩)⟩

noncomputable def inclusionAdjoin : A →+* adjoinMonomials A Q' (appendUnits e tt) := (toAdjoinMonomials T hQ tt).comp (includeSubalgebra T hQ)

theorem coe_inclusionAdjoin (a : A) : ((inclusionAdjoin T hQ tt a : adjoinMonomials A Q' (appendUnits e tt)) : K') = algebraMap K K' (a : K) := toExtensionField_includeSubalgebra T hQ tt a

theorem inclusionAdjoin_unitMonomial : inclusionAdjoin T hQ tt ⟨unitMonomial e α, T.emem α T.αmem⟩ = uniformizerMonomial hα' tt :=
  Subtype.ext (by
    rw [coe_inclusionAdjoin]
    show _ = unitMonomial (appendUnits e tt) (Fin.append α 0)
    rw [unitMonomial_appendUnits_append_zero])

noncomputable def alphaPowIdeal : Ideal (T.S ⧸ Ideal.span {T.T.boundaryEquation}) := Ideal.span {Ideal.Quotient.mk _ (T.T.uniformizerCharacter ^ m)}

noncomputable def toQuotientAlphaPow : A →+* (T.S ⧸ Ideal.span {T.T.boundaryEquation}) ⧸ alphaPowIdeal T m := (Ideal.Quotient.mk _).comp T.O.ι

theorem toQuotientAlphaPow_surjective : Function.Surjective (toQuotientAlphaPow T m) := by
  intro w
  obtain ⟨w0, rfl⟩ := Ideal.Quotient.mk_surjective w
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective w0
  obtain ⟨a, z, hz⟩ := (T.O.modπ m).1 s
  refine ⟨a, ?_⟩
  show Ideal.Quotient.mk _ (T.O.ι a) = _
  rw [Ideal.Quotient.eq, alphaPowIdeal, Ideal.mem_span_singleton']
  exact ⟨-Ideal.Quotient.mk _ z, by rw [neg_mul, ← map_mul, mul_comm z (T.T.uniformizerCharacter ^ m), ← hz]; ring⟩

theorem ker_toQuotientAlphaPow_le_comap_span_pow : RingHom.ker (toQuotientAlphaPow T m) ≤ (Ideal.span {uniformizerMonomial hα' tt} ^ m).comap (inclusionAdjoin T hQ tt) := by
  intro a ha
  rw [RingHom.mem_ker, toQuotientAlphaPow, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, alphaPowIdeal, Ideal.mem_span_singleton'] at ha
  obtain ⟨w, hw⟩ := ha
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective w
  have h1 := (T.O.modπ m).2 a ⟨z, by rw [← hw, ← map_mul, mul_comm]⟩
  rw [Ideal.mem_comap, ← inclusionAdjoin_unitMonomial T hQ hα' tt, ← Set.image_singleton, ← Ideal.map_span, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h1

noncomputable def chartRingToQuotientPow : T.S →+* adjoinMonomials A Q' (appendUnits e tt) ⧸ Ideal.span {uniformizerMonomial hα' tt} ^ m :=
  (Ideal.quotientMap _ (inclusionAdjoin T hQ tt) (ker_toQuotientAlphaPow_le_comap_span_pow T hQ hα' tt m)).comp
    ((RingHom.quotientKerEquivOfSurjective (toQuotientAlphaPow_surjective T m)).symm.toRingHom.comp
      ((Ideal.Quotient.mk (alphaPowIdeal T m)).comp (Ideal.Quotient.mk _)))

theorem chartRingToQuotientPow_eq_of_toQuotient_eq (s : T.S) (a : A) (h : T.O.ι a = Ideal.Quotient.mk _ s) :
    chartRingToQuotientPow T hQ hα' tt m s = Ideal.Quotient.mk _ (inclusionAdjoin T hQ tt a) := by
  have e1 : (RingHom.quotientKerEquivOfSurjective (toQuotientAlphaPow_surjective T m)).symm
      (Ideal.Quotient.mk (alphaPowIdeal T m) (Ideal.Quotient.mk _ s)) = Ideal.Quotient.mk _ a := by
    rw [RingEquiv.symm_apply_eq, RingHom.quotientKerEquivOfSurjective_apply_mk, toQuotientAlphaPow, RingHom.comp_apply, h]
  show Ideal.quotientMap _ (inclusionAdjoin T hQ tt) (ker_toQuotientAlphaPow_le_comap_span_pow T hQ hα' tt m)
    ((RingHom.quotientKerEquivOfSurjective (toQuotientAlphaPow_surjective T m)).symm
      (Ideal.Quotient.mk (alphaPowIdeal T m) (Ideal.Quotient.mk _ s))) = _
  rw [e1, Ideal.quotientMap_mk]

noncomputable def monoidAlgebraToQuotientPow : AddMonoidAlgebra ULiftInt.{u} Q' →+* adjoinMonomials A Q' (appendUnits e tt) ⧸ Ideal.span {uniformizerMonomial hα' tt} ^ m :=
  (Ideal.Quotient.mk _).comp ((toAdjoinMonomials T hQ tt).comp (includeMonoidAlgebra T hQ))

theorem monoidAlgebraToQuotientPow_single_eq_chartRingToQuotientPow (q : Q) : monoidAlgebraToQuotientPow T hQ hα' tt m (AddMonoidAlgebra.single (appendZeroSubmonoidHom hQ q) 1) =
    chartRingToQuotientPow T hQ hα' tt m (T.T.χ (Multiplicative.ofAdd q)) := by
  have h := T.echi q
  rw [chartRingToQuotientPow_eq_of_toQuotient_eq T hQ hα' tt m _ ⟨unitMonomial e q, T.emem q q.2⟩ h]
  show Ideal.Quotient.mk _ (toAdjoinMonomials T hQ tt (includeMonoidAlgebra T hQ (AddMonoidAlgebra.single (appendZeroSubmonoidHom hQ q) 1))) =
    Ideal.Quotient.mk _ (toAdjoinMonomials T hQ tt (includeSubalgebra T hQ ⟨unitMonomial e q, T.emem q q.2⟩))
  rw [includeMonoidAlgebra_single_appendZero]; rfl

noncomputable def baseChangeToQuotientPow :
    letI := algebraMonoidAlgebra T.T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ)
    ToricCompletedBaseChange.BaseChange Q Q' T.S →+* adjoinMonomials A Q' (appendUnits e tt) ⧸ Ideal.span {uniformizerMonomial hα' tt} ^ m :=
  baseChangeLift T.T.toToricFPair (appendZeroSubmonoidHom hQ) (monoidAlgebraToQuotientPow T hQ hα' tt m) (chartRingToQuotientPow T hQ hα' tt m) (monoidAlgebraToQuotientPow_single_eq_chartRingToQuotientPow T hQ hα' tt m)

theorem baseChangeToQuotientPow_includeLeft (a : AddMonoidAlgebra ULiftInt.{u} Q') :
    baseChangeToQuotientPow T hQ hα' tt m (baseChangeIncludeLeft T.T.toToricFPair (appendZeroSubmonoidHom hQ) a) = Ideal.Quotient.mk _ (toAdjoinMonomials T hQ tt (includeMonoidAlgebra T hQ a)) :=
  baseChangeLift_baseChangeIncludeLeft _ _ _ _ _ a

theorem baseChangeToQuotientPow_includeRight (s : T.S) (a : A) (h : T.O.ι a = Ideal.Quotient.mk _ s) :
    baseChangeToQuotientPow T hQ hα' tt m (baseChangeIncludeRight T.T.toToricFPair (appendZeroSubmonoidHom hQ) s) = Ideal.Quotient.mk _ (toAdjoinMonomials T hQ tt (includeSubalgebra T hQ a)) := by
  rw [baseChangeToQuotientPow, baseChangeLift_baseChangeIncludeRight, chartRingToQuotientPow_eq_of_toQuotient_eq T hQ hα' tt m s a h]; rfl

theorem toQuotient_zero : T.O.ι 0 = Ideal.Quotient.mk (Ideal.span {T.T.boundaryEquation}) T.T.boundaryEquation := by
  rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

theorem toQuotient_unitMonomial : T.O.ι ⟨unitMonomial e α, T.emem α T.αmem⟩ = Ideal.Quotient.mk (Ideal.span {T.T.boundaryEquation}) T.T.uniformizerCharacter := by
  rw [T.echi ⟨α, T.αmem⟩, ToricAdicChartPair.uniformizerCharacter]
  congr 3
  exact Subtype.ext T.hα.symm

theorem baseChangeToQuotientPow_boundaryEquation : baseChangeToQuotientPow T hQ hα' tt m (baseChangeIncludeRight T.T.toToricFPair (appendZeroSubmonoidHom hQ) T.T.boundaryEquation) = 0 := by
  rw [baseChangeToQuotientPow_includeRight T hQ hα' tt m T.T.boundaryEquation 0 (toQuotient_zero T), map_zero, map_zero, map_zero]

theorem baseChangeToQuotientPow_uniformizerCharacter_pow : baseChangeToQuotientPow T hQ hα' tt m (baseChangeIncludeRight T.T.toToricFPair (appendZeroSubmonoidHom hQ) T.T.uniformizerCharacter) ^ m = 0 := by
  rw [baseChangeToQuotientPow_includeRight T hQ hα' tt m _ _ (toQuotient_unitMonomial T), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  show (inclusionAdjoin T hQ tt ⟨unitMonomial e α, T.emem α T.αmem⟩) ^ m ∈ _
  rw [inclusionAdjoin_unitMonomial]
  exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) m

theorem span_le_ker_baseChangeToQuotientPow :
    letI := algebraMonoidAlgebra T.T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ)
    Ideal.span {baseChangeIncludeRight T.T.toToricFPair (appendZeroSubmonoidHom hQ) T.T.boundaryEquation, (baseChangeIncludeRight T.T.toToricFPair (appendZeroSubmonoidHom hQ) T.T.uniformizerCharacter) ^ m} ≤
      RingHom.ker (baseChangeToQuotientPow T hQ hα' tt m) := by
  rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  refine ⟨RingHom.mem_ker.mpr (baseChangeToQuotientPow_boundaryEquation T hQ hα' tt m), RingHom.mem_ker.mpr ?_⟩
  rw [map_pow]
  exact baseChangeToQuotientPow_uniformizerCharacter_pow T hQ hα' tt m

end

section
variable {Λ : Type u} [CommRing Λ] {K K' : Type u} [Field K] [Algebra Λ K] [Field K'] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K'] {p : ℕ} [Fact p.Prime] {A : Subalgebra Λ K} {r l : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
  {e : Fin r → Kˣ} {α β : Fin r → ℤ} (T : ToricAdicChart p A Q e α β) {Q' : AddSubmonoid (Fin (r + l) → ℤ)}
  (hQ : ∀ q ∈ Q, Fin.append q 0 ∈ Q') (hQ'T : IsToric Q') (hα' : Fin.append α 0 ∈ Q') (tt : Fin l → K'ˣ)
  (hToricFPairFlat : ToricFPairFlatOverMonoidAlgebra.{u} p) (hCN : AdicCompletionNoetherian.{u}) (hRP : FormallyEtaleOfRelativelyPerfect.{u, u} p) (hCR : AdicCompletionIsRelativelyPerfect.{u} p)
  (hFL : FormallyEtaleOfFormallyEtaleModNilpotent.{u, u, u})

theorem tensorToChartQuotient_includeMonoidAlgebra_eq_mk (m : AddMonoidAlgebra ULiftInt.{u} Q') : tensorToChartQuotient T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL (includeMonoidAlgebra T hQ m) =
    Ideal.Quotient.mk _ (baseChangeToCompletion T.T.toToricFPair (appendZeroSubmonoidHom hQ) (appendZeroSubmonoidHom hQ T.T.α) (baseChangeIncludeLeft T.T.toToricFPair (appendZeroSubmonoidHom hQ) m)) := by
  rw [tensorToChartQuotient_includeMonoidAlgebra]
  congr 1
  exact congrArg (fun F : AddMonoidAlgebra ULiftInt.{u} Q' →+* _ => F m)
    (monoidAlgebraLift_completedBaseChange_character (Fact.out) hToricFPairFlat hCN hRP hCR hFL T.T hQ'T (appendZeroSubmonoidHom hQ) (appendZeroSubmonoidHom hQ T.T.α))

end
end MonomialBaseChange
end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
