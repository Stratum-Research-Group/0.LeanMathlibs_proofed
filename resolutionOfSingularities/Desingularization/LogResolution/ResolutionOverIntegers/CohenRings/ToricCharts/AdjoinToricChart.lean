import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.BaseChangeToAdjoinQuotient
universe u
open scoped TensorProduct BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricBaseChange
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization

section
variable {Λ : Type u} [CommRing Λ] {K K' : Type u} [Field K] [Algebra Λ K] [Field K'] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K'] {p : ℕ} {A : Subalgebra Λ K} {r l : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
  {e : Fin r → Kˣ} {α : Fin r → ℤ} (T : SubalgebraToricChart p A Q e α) {Q' : AddSubmonoid (Fin (r + l) → ℤ)}
  (hQ : ∀ q ∈ Q, Fin.append q 0 ∈ Q') (hα' : IsInterior Q' (Fin.append α 0)) (tt : Fin l → K'ˣ)

theorem tensorToAdjoin_tensorInteriorMonomial : tensorToAdjoin T hQ tt (tensorInteriorMonomial T hQ hα') = interiorUnitMonomial hα' tt :=
  Subtype.ext (by rw [coe_tensorToAdjoin, tensorInteriorMonomial, tensorToField_tensorIncludeLeft T hQ tt, monoidAlgebraLift_single, extendedFieldMonomial_ofAdd]; rfl)

theorem tensorToAdjoin_tensorIncludeLeft_single (q : Q') : tensorToAdjoin T hQ tt (tensorIncludeLeft T hQ (AddMonoidAlgebra.single q 1)) =
    ⟨unitMonomial (appendUnits e tt) (q : Fin (r + l) → ℤ), Algebra.subset_adjoin (Or.inr ⟨_, q.2, rfl⟩)⟩ :=
  Subtype.ext (by rw [coe_tensorToAdjoin, tensorToField_tensorIncludeLeft T hQ tt, monoidAlgebraLift_single, extendedFieldMonomial_ofAdd])

theorem tensorToAdjoin_tensorIncludeRight_parameters (i : Fin T.c) : tensorToAdjoin T hQ tt (tensorIncludeRight T hQ ⟨T.y i, T.ymem i⟩) =
    ⟨algebraMap K K' (T.y i), Algebra.subset_adjoin (Or.inl (algebraMap_mem_mapToExtensionField (T.ymem i)))⟩ :=
  Subtype.ext (by rw [coe_tensorToAdjoin, tensorToField_tensorIncludeRight T hQ tt])

end

section
variable {Λ : Type u} [CommRing Λ] {K K' : Type u} [Field K] [Algebra Λ K] [Field K'] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K'] {p : ℕ} [Fact p.Prime] {A : Subalgebra Λ K} {r l : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
  {e : Fin r → Kˣ} {α : Fin r → ℤ} (T : SubalgebraToricChart p A Q e α) {Q' : AddSubmonoid (Fin (r + l) → ℤ)}
  (hQ : ∀ q ∈ Q, Fin.append q 0 ∈ Q') (hQ'T : IsToric Q') (hα' : IsInterior Q' (Fin.append α 0)) (tt : Fin l → K'ˣ)
  (hToricFPairFlatOverMonoidAlgebra : ToricFPairFlatOverMonoidAlgebra.{u} p) (hCN : AdicCompletionNoetherian.{u}) (hRP : FormallyEtaleOfRelativelyPerfect.{u, u} p) (hCR : AdicCompletionIsRelativelyPerfect.{u} p)
  (hFL : FormallyEtaleOfFormallyEtaleModNilpotent.{u, u, u}) (ht : AlgebraicIndependent K (fun i => (tt i : K')))

theorem toQuotient_surjective_mod_interiorCharacter_pow (m : ℕ) :
    letI := algebraMonoidAlgebra T.T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ)
    ∀ s : AdicCompletion (primeAndMonomialIdeal p T.T.toToricFPair (appendZeroSubmonoidHom hQ) (appendZeroSubmonoidHom hQ T.T.α)) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' T.S),
      ∃ x : adjoinMonomials A Q' (appendUnits e tt), ∃ z : AdicCompletion (primeAndMonomialIdeal p T.T.toToricFPair (appendZeroSubmonoidHom hQ) (appendZeroSubmonoidHom hQ T.T.α)) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' T.S),
      Ideal.Quotient.mk (Ideal.span {(adjoinCompletedChart T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).definingElement}) s -
        adjoinToChartQuotient T hQ hQ'T hα' tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL ht x =
      Ideal.Quotient.mk (Ideal.span {(adjoinCompletedChart T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).definingElement})
        ((adjoinCompletedChart T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).interiorCharacter ^ m * z) := by
  letI := algebraMonoidAlgebra T.T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ)
  exact exists_sub_eq_mk_pow_mul_of_baseChange_approx _ _ _ _ (completedBaseChangeChart_definingElement _ _ _ _ _ _ _ _ _ _).symm (completedBaseChangeChart_interiorCharacter _ _ _ _ _ _ _ _ _ _).symm m
    (baseChangeToCompletion T.T.toToricFPair (appendZeroSubmonoidHom hQ) (appendZeroSubmonoidHom hQ T.T.α)) (adjoinToChartQuotient T hQ hQ'T hα' tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL ht)
    (baseChangeToCompletion_surjective_mod_span T.T (appendZeroSubmonoidHom hQ) m)
    (exists_baseChange_sub_eq_mk_pow_mul T.T.definingElement T.T.interiorCharacter _ _ m (baseChangeToCompletion T.T.toToricFPair (appendZeroSubmonoidHom hQ) (appendZeroSubmonoidHom hQ T.T.α)) (baseChangeIncludeLeft T.T.toToricFPair (appendZeroSubmonoidHom hQ))
      (baseChangeIncludeRight T.T.toToricFPair (appendZeroSubmonoidHom hQ)) (toCompletedBaseChange T hQ) (fun _ => rfl)
      (fun P h0 hm hadd => baseChange_induction T.T.toToricFPair (appendZeroSubmonoidHom hQ) (P := P) h0 hm hadd)
      (quotientToCompletedQuotient T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL) (quotientToCompletedQuotient_mk T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL)
      (adjoinCompletedChart_interiorCharacter T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).symm T.O.ι (T.O.modπ m).1
      (adjoinToChartQuotient T hQ hQ'T hα' tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL ht) (tensorToAdjoin T hQ tt) (tensorIncludeLeft T hQ) (tensorIncludeRight T hQ)
      (tensorToChartQuotient T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL) (adjoinToChartQuotient_tensorToAdjoin T hQ hQ'T hα' tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL ht)
      (tensorToChartQuotient_tensorIncludeLeft_eq_baseChange T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL) (tensorToChartQuotient_tensorIncludeRight T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL))

theorem mem_span_pow_of_adjoinToChartQuotient_eq_mul (m : ℕ) :
    ∀ x : adjoinMonomials A Q' (appendUnits e tt),
      (∃ z, adjoinToChartQuotient T hQ hQ'T hα' tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL ht x =
        Ideal.Quotient.mk (Ideal.span {(adjoinCompletedChart T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).definingElement})
          ((adjoinCompletedChart T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).interiorCharacter ^ m * z)) →
      x ∈ Ideal.span {interiorUnitMonomial hα' tt} ^ m := by
  letI := algebraMonoidAlgebra T.T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ)
  exact mem_ideal_of_eq_mk_pow_mul _ _ _ _ (completedBaseChangeChart_definingElement _ _ _ _ _ _ _ _ _ _).symm (completedBaseChangeChart_interiorCharacter _ _ _ _ _ _ _ _ _ _).symm m
    (baseChangeToCompletion T.T.toToricFPair (appendZeroSubmonoidHom hQ) (appendZeroSubmonoidHom hQ T.T.α)) (adjoinToChartQuotient T hQ hQ'T hα' tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL ht)
    (tensorToAdjoin T hQ tt) (tensorToAdjoin_surjective T hQ tt) (tensorToChartQuotient T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL)
    (adjoinToChartQuotient_tensorToAdjoin T hQ hQ'T hα' tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL ht) _ (baseChangeToAdjoinQuotient T hQ hα' tt m)
    (exists_baseChange_lift_of_tensor T.T.definingElement _ (baseChangeToCompletion T.T.toToricFPair (appendZeroSubmonoidHom hQ) (appendZeroSubmonoidHom hQ T.T.α)) (baseChangeIncludeLeft T.T.toToricFPair (appendZeroSubmonoidHom hQ))
      (baseChangeIncludeRight T.T.toToricFPair (appendZeroSubmonoidHom hQ)) (toCompletedBaseChange T hQ) (fun _ => rfl) (tensorIncludeLeft T hQ) (tensorIncludeRight T hQ)
      (fun P h0 hm hadd => tensorSubalgebra_induction T hQ (P := P) h0 hm hadd) (tensorToAdjoin T hQ tt) _ (baseChangeToAdjoinQuotient T hQ hα' tt m)
      (quotientToCompletedQuotient T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL) (quotientToCompletedQuotient_mk T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL) T.O.ι
      (tensorToChartQuotient T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL) (tensorToChartQuotient_tensorIncludeLeft_eq_baseChange T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL)
      (tensorToChartQuotient_tensorIncludeRight T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL) (baseChangeToAdjoinQuotient_baseChangeIncludeLeft T hQ hα' tt m)
      (fun s a h => baseChangeToAdjoinQuotient_baseChangeIncludeRight T hQ hα' tt m s a h))
    (fun xr hxr => RingHom.mem_ker.mp (baseChangeToAdjoinQuotient_eq_zero_of_mem_span T hQ hα' tt m (baseChangeToCompletion_quotient_injective T.T (appendZeroSubmonoidHom hQ) m xr hxr)))

theorem adjoinToChartQuotient_unitMonomial (q : Q') : adjoinToChartQuotient T hQ hQ'T hα' tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL ht
    ⟨unitMonomial (appendUnits e tt) (q : Fin (r + l) → ℤ), Algebra.subset_adjoin (Or.inr ⟨_, q.2, rfl⟩)⟩ =
    Ideal.Quotient.mk _ ((adjoinCompletedChart T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).χ (Multiplicative.ofAdd q)) := by
  rw [← tensorToAdjoin_tensorIncludeLeft_single T hQ tt q, adjoinToChartQuotient_tensorToAdjoin, tensorToChartQuotient_tensorIncludeLeft, monoidAlgebraLift_single]

theorem adjoinToChartQuotient_interiorUnitMonomial : adjoinToChartQuotient T hQ hQ'T hα' tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL ht (interiorUnitMonomial hα' tt) =
    Ideal.Quotient.mk _ (adjoinCompletedChart T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).interiorCharacter := by
  rw [← tensorToAdjoin_tensorInteriorMonomial T hQ hα' tt, adjoinToChartQuotient_tensorToAdjoin, tensorToChartQuotient_tensorInteriorMonomial]

theorem adjoinToChartQuotient_parameters (i : Fin T.c) : adjoinToChartQuotient T hQ hQ'T hα' tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL ht
    ⟨algebraMap K K' (T.y i), Algebra.subset_adjoin (Or.inl (algebraMap_mem_mapToExtensionField (T.ymem i)))⟩ =
    Ideal.Quotient.mk _ ((adjoinCompletedChart T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).y i) := by
  rw [← tensorToAdjoin_tensorIncludeRight_parameters T hQ tt i, adjoinToChartQuotient_tensorToAdjoin, tensorToChartQuotient_tensorIncludeRight, T.ey i, quotientToCompletedQuotient_mk]; rfl

theorem coe_adjoinCompletedChart_interiorPoint : ((adjoinCompletedChart T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).α : Fin (r + l) → ℤ) = Fin.append α 0 := by
  show ((appendZeroSubmonoidHom hQ T.T.α : Q') : Fin (r + l) → ℤ) = _
  rw [coe_appendZeroSubmonoidHom_apply, T.hα]

noncomputable def adjoinToricChart (hΛ : IsNoetherianRing Λ) (hAfg : A.FG) :
    SubalgebraToricChart p (adjoinMonomials A Q' (appendUnits e tt)) Q' (appendUnits e tt) (Fin.append α 0) := by
  letI := algebraMonoidAlgebra T.T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ)
  haveI : Algebra.FiniteType Λ (adjoinMonomials A Q' (appendUnits e tt)) :=
    (Subalgebra.fg_iff_finiteType _).mp (adjoinMonomials_fg A hAfg Q' hQ'T.1 (appendUnits e tt))
  exact
  { toric := hQ'T
    αint := hα'
    noeth := Algebra.FiniteType.isNoetherianRing Λ _
    c := T.c
    y := fun i => algebraMap K K' (T.y i)
    ymem := fun i => Algebra.subset_adjoin (Or.inl (algebraMap_mem_mapToExtensionField (T.ymem i)))
    emem := fun q hq => Algebra.subset_adjoin (Or.inr ⟨q, hq, rfl⟩)
    S := AdicCompletion (primeAndMonomialIdeal p T.T.toToricFPair (appendZeroSubmonoidHom hQ) (appendZeroSubmonoidHom hQ T.T.α)) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' T.S)
    T := adjoinCompletedChart T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL
    hα := coe_adjoinCompletedChart_interiorPoint T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL
    O :=
      { ι := adjoinToChartQuotient T hQ hQ'T hα' tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL ht
        hπ := by
          rw [Ideal.map_span, Set.image_singleton]
          exact congrArg (fun z => Ideal.span {z}) (adjoinToChartQuotient_interiorUnitMonomial T hQ hQ'T hα' tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL ht)
        modπ := fun m => ⟨toQuotient_surjective_mod_interiorCharacter_pow T hQ hQ'T hα' tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL ht m,
          mem_span_pow_of_adjoinToChartQuotient_eq_mul T hQ hQ'T hα' tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL ht m⟩
        ch0 := fun q => ⟨_, adjoinToChartQuotient_unitMonomial T hQ hQ'T hα' tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL ht q⟩ }
    echi := fun q => adjoinToChartQuotient_unitMonomial T hQ hQ'T hα' tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL ht q
    ey := fun i => adjoinToChartQuotient_parameters T hQ hQ'T hα' tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL ht i }

end
end ToricBaseChange
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
