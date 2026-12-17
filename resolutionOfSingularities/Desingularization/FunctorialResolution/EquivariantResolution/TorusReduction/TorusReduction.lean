import Desingularization.FunctorialResolution.EquivariantResolution.Defs
import Desingularization.FunctorialResolution.EquivariantResolution.ChartFamilies.ChartFamilies
import Desingularization.Functorial.TaylorExpansion.BigCellFactorization
import Desingularization.Functorial.TorusPresentation.TorusPresentation
import Desingularization.FunctorialResolution.AlgebraicityOfCharts.AlgebraicityOfCharts
import Desingularization.Functorial.StableCharts.StableCharts
import Desingularization.Functorial.CoefficientStability.CoefficientStability
import Desingularization.Functorial.RestrictedCoordinates.RestrictedCoordinates
import Desingularization.Statements
import Desingularization.CommutativeAlgebra.FarkasWeyl
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductionsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.ProductChartsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.RankTrdegHenselizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LocalDominatingModels.NormCalculus
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.OrthonormalFrames.FramedDatumSupplement
import Desingularization.SemistableReduction.PositiveCharacteristicResolution.LogChartsAndTaylorMapsSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.SemistableReduction.SeriesFamilies.GaussPointSeparationSupplement
import Desingularization.StatementDefinitionsSupplement
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.LocalizedFrames
import Desingularization.FunctorialResolution.BlockChains.PositiveCharacteristicResolution.LogBlowupsAndTaylorMaps
import Desingularization.FunctorialResolution.BlockChains.PositiveCharacteristicResolution.ResolutionInPositiveCharacteristic
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.StableSncModelDefs
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.StarredIdeal
open MvPowerSeries

universe u

namespace Desingularization.FunctorialResolution.EquivariantResolution.TorusReduction

open Desingularization.SemistableReduction.BallPresentations Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.Functorial.FormalGroupActions Desingularization.FunctorialResolution.BigCellCharts Desingularization.FunctorialResolution.VectorExtensionFormalGroup Desingularization.Functorial.TaylorExpansion Desingularization.SemistableReduction.BallFamilies.FlattenSeries
  Desingularization.Functorial.FractionEvaluation Desingularization.Functorial.BigCellPresentations Desingularization.Functorial.RestrictedCoordinates

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r L : ℕ} {ρ : LinearRepresentationData k r L} {α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K}

lemma diagonalPosition_injective : Function.Injective (_root_.Desingularization.Functorial.BigCellPresentations.diagonalPosition r) := by
  exact _root_.Desingularization.Functorial.BigCellPresentations.diagonalPosition_injective

lemma diagonalPositions_mem_cellLetters : diagonalPositions (r + 2) ∈ cellLetters r := by
  exact _root_.Desingularization.Functorial.BigCellPresentations.diagonalSet_mem_letters

lemma mem_diagonalPositions_iff : ∀ q : CellPosition r, q.1 ∈ diagonalPositions (r + 2) ↔ ∃ j, _root_.Desingularization.Functorial.BigCellPresentations.diagonalPosition r j = q := by
  exact _root_.Desingularization.Functorial.BigCellPresentations.mem_diagonalSet_iff

lemma inclusion_diagonalPosition_self (i : Fin (r + 2)) : _root_.Desingularization.Functorial.RestrictedCoordinates.inclusionVariable (k := k) (_root_.Desingularization.Functorial.BigCellPresentations.diagonalPosition r) (_root_.Desingularization.Functorial.BigCellPresentations.diagonalPosition r i) = MvPolynomial.X i := by
  have h : ∃ j, _root_.Desingularization.Functorial.BigCellPresentations.diagonalPosition r j =
      _root_.Desingularization.Functorial.BigCellPresentations.diagonalPosition r i := ⟨i, rfl⟩
  unfold _root_.Desingularization.Functorial.RestrictedCoordinates.inclusionVariable
  rw [dif_pos h]
  congr 1
  exact _root_.Desingularization.Functorial.BigCellPresentations.diagonalPosition_injective h.choose_spec

lemma chartMatrix_diagonalPosition (i j : Fin (r + 2)) :
    _root_.Desingularization.Functorial.RestrictedCoordinates.cellMatrix (k := k) (_root_.Desingularization.Functorial.BigCellPresentations.diagonalPosition r) i j = if i = j then MvPolynomial.X i else 0 := by
  unfold _root_.Desingularization.Functorial.RestrictedCoordinates.cellMatrix
  rw [Matrix.of_apply]
  split_ifs with hs hij hij
  · subst hij
    exact inclusion_diagonalPosition_self i
  · unfold _root_.Desingularization.Functorial.RestrictedCoordinates.inclusionVariable
    rw [dif_neg]
    rintro ⟨l, hl⟩
    have hv := congrArg Subtype.val hl
    simp only [_root_.Desingularization.Functorial.BigCellPresentations.diagonalPosition, Prod.mk.injEq] at hv
    exact hij (hv.1.symm.trans hv.2)
  · subst hij
    exact absurd (_root_.Desingularization.Functorial.BigCellPresentations.diagonalPosition r i).2 hs
  · rfl

lemma chartCoordinates_diagonalPosition : _root_.Desingularization.Functorial.RestrictedCoordinates.cellCoordinates (k := k) (L := L) (_root_.Desingularization.Functorial.BigCellPresentations.diagonalPosition r) = Desingularization.Functorial.TorusPresentation.torusCoordinates r L k := by
  funext x
  cases x with
  | linear a b =>
    show (1 + _root_.Desingularization.Functorial.RestrictedCoordinates.cellMatrix (k := k)
      (_root_.Desingularization.Functorial.BigCellPresentations.diagonalPosition r)) (Fin.castAdd 2 a) (Fin.castAdd 2 b) = _
    rw [Matrix.add_apply, chartMatrix_diagonalPosition, Matrix.one_apply]
    by_cases h : a = b
    · subst h
      simp [Desingularization.Functorial.TorusPresentation.torusCoordinates]
    · have h' : Fin.castAdd 2 a ≠ Fin.castAdd 2 b := fun e => h (Fin.castAdd_injective _ _ e)
      simp [Desingularization.Functorial.TorusPresentation.torusCoordinates, h, h']
  | firstTorus =>
    show (1 + _root_.Desingularization.Functorial.RestrictedCoordinates.cellMatrix (k := k)
      (_root_.Desingularization.Functorial.BigCellPresentations.diagonalPosition r)) (Fin.natAdd r 0) (Fin.natAdd r 0) = _
    rw [Matrix.add_apply, chartMatrix_diagonalPosition, Matrix.one_apply]
    simp [Desingularization.Functorial.TorusPresentation.torusCoordinates]
  | secondTorus =>
    show (1 + _root_.Desingularization.Functorial.RestrictedCoordinates.cellMatrix (k := k)
      (_root_.Desingularization.Functorial.BigCellPresentations.diagonalPosition r)) (Fin.natAdd r 1) (Fin.natAdd r 1) = _
    rw [Matrix.add_apply, chartMatrix_diagonalPosition, Matrix.one_apply]
    simp [Desingularization.Functorial.TorusPresentation.torusCoordinates]
  | translation l =>
    rfl

theorem isRestrictionOfAction_torusPresentation (hA : IsRationalAction ρ α) : Desingularization.FunctorialResolution.AlgebraicityOfCharts.IsRestrictionOfAction α (_root_.Desingularization.Functorial.BigCellPresentations.torusPart hA) (Desingularization.Functorial.TorusPresentation.torusCoordinates r L k) := by
  have hq : ∀ f, (_root_.Desingularization.Functorial.BigCellPresentations.torusPart hA).τ f =
      Desingularization.Functorial.FormalGroupActions.restrictCoaction
        (Desingularization.Functorial.TaylorExpansion.formalAction k K r L hA).coaction
        (Sum.inl ∘ _root_.Desingularization.Functorial.BigCellPresentations.diagonalPosition r) f :=
    _root_.Desingularization.Functorial.BigCellPresentations.torusPart_apply_expansion hA
  refine _root_.Desingularization.Functorial.RestrictedCoordinates.isRestriction_of hA
    (_root_.Desingularization.Functorial.BigCellPresentations.torusPart hA)
    (Sum.inl ∘ _root_.Desingularization.Functorial.BigCellPresentations.diagonalPosition r) hq
    (Desingularization.Functorial.TorusPresentation.torusCoordinates r L k)
    Desingularization.Functorial.TorusPresentation.constantCoeff_torusCoordinates ?_
  intro x
  rw [Desingularization.Functorial.TaylorExpansion.coordinateSeries_subst
      (fun s => Desingularization.Functorial.FormalGroupActions.constantCoeff_inclusionVar _ s) x]
  have h := _root_.Desingularization.Functorial.RestrictedCoordinates.subst_groundCoordinateSeries_entry (k := k) (L := L)
      (_root_.Desingularization.Functorial.BigCellPresentations.diagonalPosition r)
      _root_.Desingularization.Functorial.BigCellPresentations.diagonalPosition_injective
      (diagonalPositions (r + 2)) diagonalPositions_mem_cellLetters mem_diagonalPositions_iff x
  rw [chartCoordinates_diagonalPosition] at h
  exact congrArg (MvPowerSeries.map (algebraMap k K)) h

theorem torusPresentation_action_eq (hA : IsRationalAction ρ α) (f : K) : (_root_.Desingularization.Functorial.BigCellPresentations.torusPart hA).τ f = (Desingularization.Functorial.TorusPresentation.presentation hA).τ f := by
  obtain ⟨a, s, hs, has⟩ := Desingularization.Functorial.TorusPresentation.isEvaluable_action hA f
  have e1 := Desingularization.Functorial.TorusPresentation.evalSeries_torusCoordinates (k := k) (r := r) (L := L) s
  have hs' : IsUnit (Desingularization.FunctorialResolution.AlgebraicityOfCharts.evalPowerSeries (K := K)
      (Desingularization.Functorial.TorusPresentation.torusCoordinates r L k) s) := by
    rw [e1]; exact hs
  have h1 := (isRestrictionOfAction_torusPresentation hA).2 f a s has
  have h2 := (Desingularization.Functorial.TorusPresentation.presentation_isRestriction hA).2 f a s has
  exact hs'.mul_left_inj.mp (h1.trans h2.symm)

theorem isTorusPresentation_torusPresentation (hA : IsRationalAction ρ α) (G : _root_.Desingularization.LogRegularModels.TorusGrading k K (r + 2))
    (hG : ∀ l f, f ∈ G.pc l ↔ IsWeightVector α l f) : _root_.Desingularization.SemistableReduction.BallPresentations.IsTorusPresentation G (_root_.Desingularization.Functorial.BigCellPresentations.torusPart hA) := by
  obtain ⟨-, -, hN, hw⟩ :=
    Desingularization.Functorial.TorusPresentation.presentation_isTorusPresentation_of_iff hA G hG
  refine ⟨_root_.Desingularization.Functorial.BigCellPresentations.torusPart_T hA,
    _root_.Desingularization.Functorial.BigCellPresentations.torusPart_sign hA, hN, fun l f hf => ?_⟩
  rw [torusPresentation_action_eq hA f]
  exact hw l f hf

end

section

open Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions Desingularization.FunctorialResolution.EquivariantResolution.ChartFamilies in
theorem equivariant_resolution_of_presentations (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (K : Type u) [Field K] [Algebra k K] {j : ℕ} (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K j) {ι : Type} [Fintype ι]
    (A : ι → Subalgebra k K) (T : K)
    (hA : ∀ i, Desingularization.LogRegularModels.IsAffineChart (A i) ∧ _root_.Desingularization.LogRegularModels.spec (A i) ⊆ F.X) (hcov : ∀ R ∈ F.X, ∃ i, R ∈ _root_.Desingularization.LogRegularModels.spec (A i))
    (hπ : ∀ R, F.π R = _root_.Desingularization.LogRegularModels.spanIn R {T}) (tor : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K) (blk later : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K))
    (htor : _root_.Desingularization.SemistableReduction.BallPresentations.IsTorusPresentation F.G tor)
    (hq : ∀ q ∈ blk ++ later, q.T = 0 ∧ q.IsGroupLaw ∧ (∀ i, q.IsAlgebraicOn (A i)) ∧ q.τ T = C T ∧ _root_.Desingularization.SemistableReduction.BallPresentations.Commutes ⊥ tor q)
    (habs : ∀ q ∈ tor :: blk, _root_.Desingularization.SemistableReduction.BallPresentations.WordAbsorbs (tor :: blk) q)
    (hlat : later.Pairwise (_root_.Desingularization.SemistableReduction.BallPresentations.Commutes ⊥)) (hbl : ∀ q ∈ blk, ∀ q' ∈ later, _root_.Desingularization.SemistableReduction.BallPresentations.Commutes ⊥ q q') :
    ∃ J : _root_.Desingularization.LogRegularModels.IdealSheaf k K, F.IsAdmissibleIdeal F.X J ∧ (∀ R ∈ F.X, _root_.Desingularization.LogRegularModels.integralClosureIdeal R (J R) = J R) ∧
      (∀ R ∈ F.X, ∀ q ∈ tor :: (blk ++ later), ∀ f ∈ J R, _root_.Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (J R) (q.τ f)) ∧
      ∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup F.X J, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback F.X F.π) R := by
  have hE : ∀ n, Desingularization.SemistableReduction.HasMonomialChartUniformizationOfTrdegLE k n :=
    fun n => Desingularization.SemistableReduction.strong_embedded_local_uniformization k p n
  have hKp := Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.coeffPreservationProperties k p 0 (hE 0)
  have hIc := Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.integralClosure_properties k p 0 (hE 0)
  obtain ⟨c, hct, -, hcM⟩ := exists_presentationChain F A hA hcov T hπ tor htor blk later hKp hIc hq habs hlat hbl
  have pp : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsPrincipalUniformizer F :=
    fun R _ => ⟨T, hπ R⟩
  let B : Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k :=
    Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.mk K j F c pp
  have hSSP := Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.strictlyStableProperties
    k p 0 (hE 0)
  have hone : B.IsStable Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal :=
    Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableIdealSncNearClosure.isStable_oneIdeal
      (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p 0 (hE 0))
      (Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p 0 (hE 0))
      hSSP B
  have hprin : Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStablePrincipal B
      Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal := by
    refine ⟨hone, fun R _ => ⟨1, ?_⟩⟩
    ext x
    simp only [Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal,
      _root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe, Submodule.mem_span_singleton,
      Subalgebra.smul_def, smul_eq_mul, mul_one]
    constructor
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact y.2
  have hsee : B.ExistsIdealSeeingOnRegion :=
    Desingularization.FunctorialResolution.BlockChains.LocalRefinement.ResolutionTheorems.localRefinementUpToDim
      Desingularization.SemistableReduction.FormalFlows.exists_stableChart_adaptedToAxes_in_all_ambients
      k p B.effectiveDim B le_rfl
  obtain ⟨a, ha, hsnc, -⟩ :=
    Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.existsStableSncModel
      k p 0 (hE 0) B Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal
      Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal hsee hone hprin
      (fun R _ h => absurd R.one_mem h)
  obtain ⟨hJst, hJss, -⟩ := (hSSP B).2.1 a ha
  have hnb : _root_.Desingularization.LogRegularModels.normalizedBlowup F.X
      (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal a) =
        _root_.Desingularization.LogRegularModels.normalizedBlowup F.X a :=
    (Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall.isStable_integralClosureIdeal_and_normalizedBlowup_eq
      (Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.standingHypotheses k p 0 (hE 0))
      (Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.familyResults k p 0 (hE 0))
      B ha).2.2
  refine ⟨Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal a, hJst.1, ?_, ?_, ?_⟩
  · intro R _
    apply Set.ext
    intro f
    change f ∈ _root_.Desingularization.LogRegularModels.integralClosureIdeal R
        (_root_.Desingularization.LogRegularModels.integralClosureIdeal R (a R)) ↔
      f ∈ _root_.Desingularization.LogRegularModels.integralClosureIdeal R (a R)
    constructor
    · intro h
      refine hIc.val.mpr fun O hO hRO => ?_
      exact (Submodule.span_le.mpr fun g hg => hIc.val.mp hg O hO hRO) (hIc.val.mp h O hO hRO)
    · intro h
      exact hIc.val.mpr fun O _ _ => Submodule.subset_span h
  · intro R hR q hqm f hf
    refine hJss R hR q ?_ f hf
    rcases List.mem_cons.mp hqm with h | h
    · exact Or.inl (h.trans hct.symm)
    · exact Or.inr (hcM q h R hR)
  · intro R hR
    rw [hnb] at hR
    exact (hsnc R hR).1

lemma ideal_zero_add_smul_mem {j : ℕ} {k K : Type u} [Field k] [Field K] [Algebra k K] (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K j) {ι : Type}
    (A : ι → Subalgebra k K) (hA : ∀ i, Desingularization.LogRegularModels.IsAffineChart (A i) ∧ _root_.Desingularization.LogRegularModels.spec (A i) ⊆ F.X)
    (hcov : ∀ R ∈ F.X, ∃ i, R ∈ _root_.Desingularization.LogRegularModels.spec (A i)) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal F.X J) {R : Subalgebra k K}
    (hR : R ∈ F.X) :
    (0 : K) ∈ J R ∧ (∀ a b, a ∈ J R → b ∈ J R → a + b ∈ J R) ∧
      ∀ (c : k) a, a ∈ J R → algebraMap k K c * a ∈ J R := by
  obtain ⟨i, hi⟩ := hcov R hR
  obtain ⟨S, -, -, -, hS⟩ := hJ (A i) (hA i).1 (hA i).2
  rw [hS R hi]
  refine ⟨(Submodule.span R S).zero_mem, fun a b ha hb => (Submodule.span R S).add_mem ha hb, fun c a ha => ?_⟩
  have hm := (Submodule.span R S).smul_mem (algebraMap k R c) ha
  rw [Subalgebra.smul_def] at hm
  exact hm

end

end Desingularization.FunctorialResolution.EquivariantResolution.TorusReduction

namespace Desingularization.FunctorialResolution.EquivariantResolution

open Desingularization.SemistableReduction.BallPresentations Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.Functorial.BigCellPresentations

theorem equivariant_resolution : ExistsEquivariantResolution.{u} := by
  unfold ExistsEquivariantResolution
  intro k _ _ p _ _ K _ _ r L ρ α F ι _ A Λ _ ci cj h T hA hcover hchart hAff hcov hG hπ _ _ hT
  obtain ⟨-, hq0, hlat, hbl, habs, -⟩ := Desingularization.Functorial.TaylorExpansion.big_cell_factorization hA T hT
  have hA' : ∀ i, Desingularization.LogRegularModels.IsAffineChart (A i) ∧
      _root_.Desingularization.LogRegularModels.spec (A i) ⊆ F.X := fun i => ⟨(hAff i).1, (hAff i).2.2⟩
  have hq : ∀ q ∈ blockParts hA ++ laterParts hA, q.T = 0 ∧ q.IsGroupLaw ∧ (∀ i, q.IsAlgebraicOn (A i)) ∧
      q.τ T = C T ∧ Commutes ⊥ (torusPart hA) q := by
    intro q hqm
    obtain ⟨h0, hgl, hτ, hc⟩ := hq0 q hqm
    obtain ⟨cc, hR⟩ := Desingularization.Functorial.RestrictedCoordinates.isRestriction_blocks_translation hA q hqm
    exact ⟨h0, hgl, Desingularization.FunctorialResolution.AlgebraicityOfCharts.algebraic_of_isChartCover α A ci cj h
      hcover hchart q cc hR h0 hgl, hτ, hc⟩
  obtain ⟨J, hJ, hic, hcoef, hsnc⟩ := TorusReduction.equivariant_resolution_of_presentations k p K F A T hA' hcov hπ
    (torusPart hA) (blockParts hA) (laterParts hA)
    (TorusReduction.isTorusPresentation_torusPresentation hA F.G hG) hq habs hlat hbl
  obtain ⟨Φ, hΦ⟩ := Desingularization.Functorial.StableCharts.exists_taylor_expansion hA
  refine ⟨J, hJ, hic, ?_, hsnc⟩
  refine Desingularization.Functorial.StableCharts.stable_chart_of_frame F α A ci cj h hcover hchart hA' J hJ Φ hΦ ?_
  intro R hR g hg m
  obtain ⟨h0, hadd, hsmul⟩ := TorusReduction.ideal_zero_add_smul_mem F A hA' hcov J hJ.1 hR
  exact Desingularization.Functorial.CoefficientStability.coefficients_transfer_set hA (J R) h0 hadd hsmul
    (fun q hqm f hf => hcoef R hR q hqm f hf) Φ hΦ g hg m

end Desingularization.FunctorialResolution.EquivariantResolution
