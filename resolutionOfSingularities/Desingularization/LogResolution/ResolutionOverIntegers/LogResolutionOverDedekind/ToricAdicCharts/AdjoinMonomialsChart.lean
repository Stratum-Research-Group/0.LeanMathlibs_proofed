import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.BaseChangeQuotientPow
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
  (hQ : ∀ q ∈ Q, Fin.append q 0 ∈ Q') (hα' : Fin.append α 0 ∈ Q') (tt : Fin l → K'ˣ)

theorem toAdjoinMonomials_alphaMonomial : toAdjoinMonomials T hQ tt (alphaMonomial T hQ hα') = uniformizerMonomial hα' tt :=
  Subtype.ext (by rw [coe_toAdjoinMonomials, alphaMonomial, toExtensionField_includeMonoidAlgebra T hQ tt, monoidAlgebraLift_single, extendedMonomialHom_apply]; rfl)

theorem toAdjoinMonomials_single_eq_unitMonomial (q : Q') : toAdjoinMonomials T hQ tt (includeMonoidAlgebra T hQ (AddMonoidAlgebra.single q 1)) =
    ⟨unitMonomial (appendUnits e tt) (q : Fin (r + l) → ℤ), Algebra.subset_adjoin (Or.inr ⟨_, q.2, rfl⟩)⟩ :=
  Subtype.ext (by rw [coe_toAdjoinMonomials, toExtensionField_includeMonoidAlgebra T hQ tt, monoidAlgebraLift_single, extendedMonomialHom_apply])

theorem toAdjoinMonomials_includeSubalgebra_parameters (i : Fin T.c) : toAdjoinMonomials T hQ tt (includeSubalgebra T hQ ⟨T.y i, T.ymem i⟩) =
    ⟨algebraMap K K' (T.y i), Algebra.subset_adjoin (Or.inl (algebraMap_mem_mapToExtensionField (T.ymem i)))⟩ :=
  Subtype.ext (by rw [coe_toAdjoinMonomials, toExtensionField_includeSubalgebra T hQ tt])

end

section
variable {Λ : Type u} [CommRing Λ] {K K' : Type u} [Field K] [Algebra Λ K] [Field K'] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K'] {p : ℕ} [Fact p.Prime] {A : Subalgebra Λ K} {r l : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
  {e : Fin r → Kˣ} {α β : Fin r → ℤ} (T : ToricAdicChart p A Q e α β) {Q' : AddSubmonoid (Fin (r + l) → ℤ)}
  (hQ : ∀ q ∈ Q, Fin.append q 0 ∈ Q') (hQ'T : IsToric Q') (hα' : Fin.append α 0 ∈ Q') (tt : Fin l → K'ˣ)
  (hToricFPairFlatOverMonoidAlgebra : ToricFPairFlatOverMonoidAlgebra.{u} p) (hCN : AdicCompletionNoetherian.{u}) (hRP : FormallyEtaleOfRelativelyPerfect.{u, u} p) (hCR : AdicCompletionIsRelativelyPerfect.{u} p)
  (hFL : FormallyEtaleOfFormallyEtaleModNilpotent.{u, u, u}) (hker : RingHom.ker (toAdjoinMonomials T hQ tt) ≤ RingHom.ker (tensorToChartQuotient T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL))

theorem uniformizerCharacter_pow_dvd_image_of_mem_span_pow (m : ℕ) :
    letI := algebraMonoidAlgebra T.T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ)
    ∀ s : AdicCompletion (primeAndMonomialIdeal p T.T.toToricFPair (appendZeroSubmonoidHom hQ) (appendZeroSubmonoidHom hQ T.T.α)) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' T.S),
      ∃ x : adjoinMonomials A Q' (appendUnits e tt), ∃ z : AdicCompletion (primeAndMonomialIdeal p T.T.toToricFPair (appendZeroSubmonoidHom hQ) (appendZeroSubmonoidHom hQ T.T.α)) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' T.S),
      Ideal.Quotient.mk (Ideal.span {(baseChangeChart T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).boundaryEquation}) s -
        adjoinMonomialsToChartQuotient T hQ hQ'T tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL hker x =
      Ideal.Quotient.mk (Ideal.span {(baseChangeChart T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).boundaryEquation})
        ((baseChangeChart T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).uniformizerCharacter ^ m * z) := by
  letI := algebraMonoidAlgebra T.T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ)
  exact exists_sub_eq_mk_pow_mul_of_baseChange_approx _ _ _ _ (completedBaseChange_boundaryEquation _ _ _ _ _ _ _ _ _).symm (completedBaseChange_uniformizerCharacter _ _ _ _ _ _ _ _ _).symm m
    (baseChangeToCompletion T.T.toToricFPair (appendZeroSubmonoidHom hQ) (appendZeroSubmonoidHom hQ T.T.α)) (adjoinMonomialsToChartQuotient T hQ hQ'T tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL hker)
    (exists_baseChange_sub_mem_span T.T (appendZeroSubmonoidHom hQ) m)
    (exists_baseChange_sub_eq_mk_pow_mul T.T.boundaryEquation T.T.uniformizerCharacter _ _ m (baseChangeToCompletion T.T.toToricFPair (appendZeroSubmonoidHom hQ) (appendZeroSubmonoidHom hQ T.T.α)) (baseChangeIncludeLeft T.T.toToricFPair (appendZeroSubmonoidHom hQ))
      (baseChangeIncludeRight T.T.toToricFPair (appendZeroSubmonoidHom hQ)) (toBaseChangeCompletion T hQ) (fun _ => rfl)
      (fun P h0 hm hadd => baseChange_induction T.T.toToricFPair (appendZeroSubmonoidHom hQ) (P := P) h0 hm hadd)
      (quotientToBaseChangeQuotient T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL) (quotientToBaseChangeQuotient_mk T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL)
      (baseChangeChart_uniformizerCharacter T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).symm T.O.ι (T.O.modπ m).1
      (adjoinMonomialsToChartQuotient T hQ hQ'T tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL hker) (toAdjoinMonomials T hQ tt) (includeMonoidAlgebra T hQ) (includeSubalgebra T hQ)
      (tensorToChartQuotient T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL) (adjoinMonomialsToChartQuotient_toAdjoinMonomials T hQ hQ'T tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL hker)
      (tensorToChartQuotient_includeMonoidAlgebra_eq_mk T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL) (tensorToChartQuotient_includeSubalgebra T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL))

theorem mem_span_pow_of_uniformizerCharacter_pow_dvd_image (m : ℕ) :
    ∀ x : adjoinMonomials A Q' (appendUnits e tt),
      (∃ z, adjoinMonomialsToChartQuotient T hQ hQ'T tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL hker x =
        Ideal.Quotient.mk (Ideal.span {(baseChangeChart T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).boundaryEquation})
          ((baseChangeChart T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).uniformizerCharacter ^ m * z)) →
      x ∈ Ideal.span {uniformizerMonomial hα' tt} ^ m := by
  letI := algebraMonoidAlgebra T.T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ)
  exact mem_ideal_of_eq_mk_pow_mul _ _ _ _ (completedBaseChange_boundaryEquation _ _ _ _ _ _ _ _ _).symm (completedBaseChange_uniformizerCharacter _ _ _ _ _ _ _ _ _).symm m
    (baseChangeToCompletion T.T.toToricFPair (appendZeroSubmonoidHom hQ) (appendZeroSubmonoidHom hQ T.T.α)) (adjoinMonomialsToChartQuotient T hQ hQ'T tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL hker)
    (toAdjoinMonomials T hQ tt) (toAdjoinMonomials_surjective T hQ tt) (tensorToChartQuotient T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL)
    (adjoinMonomialsToChartQuotient_toAdjoinMonomials T hQ hQ'T tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL hker) _ (baseChangeToQuotientPow T hQ hα' tt m)
    (exists_baseChange_lift_of_tensor T.T.boundaryEquation _ (baseChangeToCompletion T.T.toToricFPair (appendZeroSubmonoidHom hQ) (appendZeroSubmonoidHom hQ T.T.α)) (baseChangeIncludeLeft T.T.toToricFPair (appendZeroSubmonoidHom hQ))
      (baseChangeIncludeRight T.T.toToricFPair (appendZeroSubmonoidHom hQ)) (toBaseChangeCompletion T hQ) (fun _ => rfl) (includeMonoidAlgebra T hQ) (includeSubalgebra T hQ)
      (fun P h0 hm hadd => monoidAlgebraTensor_induction T hQ (P := P) h0 hm hadd) (toAdjoinMonomials T hQ tt) _ (baseChangeToQuotientPow T hQ hα' tt m)
      (quotientToBaseChangeQuotient T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL) (quotientToBaseChangeQuotient_mk T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL) T.O.ι
      (tensorToChartQuotient T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL) (tensorToChartQuotient_includeMonoidAlgebra_eq_mk T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL)
      (tensorToChartQuotient_includeSubalgebra T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL) (baseChangeToQuotientPow_includeLeft T hQ hα' tt m)
      (fun s a h => baseChangeToQuotientPow_includeRight T hQ hα' tt m s a h))
    (fun xr hxr => RingHom.mem_ker.mp (span_le_ker_baseChangeToQuotientPow T hQ hα' tt m (injective_quotient_baseChangeToCompletion T.T (appendZeroSubmonoidHom hQ) m xr hxr)))

theorem adjoinMonomialsToChartQuotient_unitMonomial (q : Q') : adjoinMonomialsToChartQuotient T hQ hQ'T tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL hker
    ⟨unitMonomial (appendUnits e tt) (q : Fin (r + l) → ℤ), Algebra.subset_adjoin (Or.inr ⟨_, q.2, rfl⟩)⟩ =
    Ideal.Quotient.mk _ ((baseChangeChart T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).χ (Multiplicative.ofAdd q)) := by
  rw [← toAdjoinMonomials_single_eq_unitMonomial T hQ tt q, adjoinMonomialsToChartQuotient_toAdjoinMonomials, tensorToChartQuotient_includeMonoidAlgebra, monoidAlgebraLift_single]

theorem adjoinMonomialsToChartQuotient_uniformizerMonomial : adjoinMonomialsToChartQuotient T hQ hQ'T tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL hker (uniformizerMonomial hα' tt) =
    Ideal.Quotient.mk _ (baseChangeChart T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).uniformizerCharacter := by
  rw [← toAdjoinMonomials_alphaMonomial T hQ hα' tt, adjoinMonomialsToChartQuotient_toAdjoinMonomials, tensorToChartQuotient_alphaMonomial]

theorem adjoinMonomialsToChartQuotient_parameters (i : Fin T.c) : adjoinMonomialsToChartQuotient T hQ hQ'T tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL hker
    ⟨algebraMap K K' (T.y i), Algebra.subset_adjoin (Or.inl (algebraMap_mem_mapToExtensionField (T.ymem i)))⟩ =
    Ideal.Quotient.mk _ ((baseChangeChart T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).y i) := by
  rw [← toAdjoinMonomials_includeSubalgebra_parameters T hQ tt i, adjoinMonomialsToChartQuotient_toAdjoinMonomials, tensorToChartQuotient_includeSubalgebra, T.ey i, quotientToBaseChangeQuotient_mk]; rfl

theorem baseChangeChart_uniformizerExponent_eq_append : ((baseChangeChart T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).α : Fin (r + l) → ℤ) = Fin.append α 0 := by
  show ((appendZeroSubmonoidHom hQ T.T.α : Q') : Fin (r + l) → ℤ) = _
  rw [coe_appendZeroSubmonoidHom_apply, T.hα]

noncomputable def adjoinMonomialsChart (hΛ : IsNoetherianRing Λ) (hAfg : A.FG) (hβ' : IsInterior Q' (Fin.append β 0)) :
    ToricAdicChart p (adjoinMonomials A Q' (appendUnits e tt)) Q' (appendUnits e tt) (Fin.append α 0) (Fin.append β 0) := by
  letI := algebraMonoidAlgebra T.T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ)
  haveI : Algebra.FiniteType Λ (adjoinMonomials A Q' (appendUnits e tt)) :=
    (Subalgebra.fg_iff_finiteType _).mp (adjoinMonomials_fg A hAfg Q' hQ'T.1 (appendUnits e tt))
  exact
  { toric := hQ'T
    αmem := hα'
    βint := hβ'
    noeth := Algebra.FiniteType.isNoetherianRing Λ _
    c := T.c
    y := fun i => algebraMap K K' (T.y i)
    ymem := fun i => Algebra.subset_adjoin (Or.inl (algebraMap_mem_mapToExtensionField (T.ymem i)))
    emem := fun q hq => Algebra.subset_adjoin (Or.inr ⟨q, hq, rfl⟩)
    S := AdicCompletion (primeAndMonomialIdeal p T.T.toToricFPair (appendZeroSubmonoidHom hQ) (appendZeroSubmonoidHom hQ T.T.α)) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' T.S)
    T := baseChangeChart T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL
    hα := baseChangeChart_uniformizerExponent_eq_append T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL
    O :=
      { ι := adjoinMonomialsToChartQuotient T hQ hQ'T tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL hker
        hπ := by
          rw [Ideal.map_span, Set.image_singleton]
          exact congrArg (fun z => Ideal.span {z}) (adjoinMonomialsToChartQuotient_uniformizerMonomial T hQ hQ'T hα' tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL hker)
        modπ := fun m => ⟨uniformizerCharacter_pow_dvd_image_of_mem_span_pow T hQ hQ'T tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL hker m,
          mem_span_pow_of_uniformizerCharacter_pow_dvd_image T hQ hQ'T hα' tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL hker m⟩
        ch0 := fun q => ⟨_, adjoinMonomialsToChartQuotient_unitMonomial T hQ hQ'T tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL hker q⟩ }
    echi := fun q => adjoinMonomialsToChartQuotient_unitMonomial T hQ hQ'T tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL hker q
    ey := fun i => adjoinMonomialsToChartQuotient_parameters T hQ hQ'T tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL hker i }

end
end MonomialBaseChange
end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
