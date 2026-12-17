import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.OrthonormalFrames
universe u

namespace Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps

theorem triangularFrameInvariance (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AdditivePolynomials.TriangularFrameInvariance.{u} p :=
  @Desingularization.SemistableReduction.AdditivePolynomials.triangularFrameInvariance_of_amalgamationProperty.{u} p iP (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.ambient_algebraically_closed.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.amalgamationProperty_of_perfectBaseField.{u} k iF iA p iP iC)

theorem tensorNormFromSeparable (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames.TensorNormFromSeparable.{u} p :=
  @Desingularization.SemistableReduction.AdditivePolynomials.tensorNormFromSeparable_of_existsTaylorMap.{u} p iP (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.exists_weightedGaussCompletion.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.exists_taylorMap.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.triangularFrameInvariance.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.orthonormalPBasis_properties.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.clopen_contains_separable_locus.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.ambient_algebraically_closed.{u} k iF iA p iP iC)

theorem amalgamation_preservesOrthoPBasis (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames.AmalgamationPreservesOrthoPBasis.{u} p :=
  @Desingularization.SemistableReduction.AdditivePolynomials.amalgamationPreservesOrthoPBasis.{u} p iP

theorem unipotentTower_basic_properties (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AdditivePolynomials.UnitriangularTowersAndMonicTriangularBases.{u} :=
  Desingularization.SemistableReduction.AdditivePolynomials.unitriangularTowersAndMonicTriangularBases.{u}

theorem exists_characterVanishingOnStabilizer (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AdditivePolynomials.ExistsCharacterVanishingOnStabilizer.{u} :=
  Desingularization.SemistableReduction.AdditivePolynomials.exists_character_vanishing_on_stabilizer.{u}

theorem exists_characterSplitting (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AdditivePolynomials.ExistsCharacterSplitting.{u} p :=
  @Desingularization.SemistableReduction.AdditivePolynomials.existsCharacterSplitting.{u} p iP

theorem approxOfEmbeddingPairInvariance (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AdditivePolynomials.ApproxOfEmbeddingPairInvariance.{u} p :=
  @Desingularization.SemistableReduction.AdditivePolynomials.TriangularFrameApproximation.approxOfEmbeddingPairInvariance_of_amalgamationProperty.{u} p iP (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.ambient_algebraically_closed.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.amalgamationProperty_of_perfectBaseField.{u} k iF iA p iP iC)

theorem frameDescendsFromImmediateExtension (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames.FrameDescendsFromImmediateExtension.{u} p :=
  @Desingularization.SemistableReduction.AdditivePolynomials.frameDescendsFromImmediateExtension_of_pairInvariance.{u} p iP (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.unipotentTower_basic_properties.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.exists_characterVanishingOnStabilizer.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.exists_characterSplitting.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.approxOfEmbeddingPairInvariance.{u} k iF iA p iP iC)

theorem separableSubextension_unramified (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AdditivePolynomials.SeparableSubextensionUnramified.{u} p :=
  @Desingularization.SemistableReduction.AdditivePolynomials.separableSubextensionUnramified.{u} p iP

theorem exists_limitFrame_of_sphComplete (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AdditivePolynomials.ExistsLimitFrameOfSphComplete.{u} :=
  Desingularization.SemistableReduction.AdditivePolynomials.existsLimitFrameOfSphComplete.{u}

theorem woundInvariance (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames.WoundInvariance.{u} p :=
  @Desingularization.SemistableReduction.AdditivePolynomials.woundInvariance.{u} p iP

theorem isWoundInvariance (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AdditivePolynomials.IsWoundInvariance.{u} p :=
  @Desingularization.SemistableReduction.AdditivePolynomials.isWoundInvariance_of_woundInvariance.{u} p iP (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.woundInvariance.{u} k iF iA p iP iC)

theorem exists_denseOrthonormalFamily_of_simpleRoot (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AlgClosedValuedFields.ExistsDenseOrthonormalFamilyOfSimpleRoot.{u} :=
  Desingularization.SemistableReduction.AlgClosedValuedFields.existsDenseOrthonormalFamilyOfSimpleRoot.{u}

theorem polynomialSolutionLattice_fg (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AlgClosedValuedFields.PolynomialSolutionLatticeFG.{u} p :=
  @Desingularization.SemistableReduction.AlgClosedValuedFields.polynomialSolutionLatticeFG.{u} p iP

theorem exists_bestApproximation (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AlgClosedValuedFields.ExistsBestApproximation.{u} :=
  Desingularization.SemistableReduction.AlgClosedValuedFields.existsBestApproximation.{u}

theorem additivePolynomialDistReduction_of_orthonormal (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AlgClosedValuedFields.AdditivePolynomialDistReductionOfOrthonormal.{u} p :=
  @Desingularization.SemistableReduction.AlgClosedValuedFields.additivePolynomialDistReductionOfOrthonormal_of_bestApprox.{u} p iP (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.polynomialSolutionLattice_fg.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.exists_bestApproximation.{u} k iF iA p iP iC)

theorem additivePolynomialDistReduction_equalDegree (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AlgClosedValuedFields.AdditivePolynomialDistReductionEqualDegree.{u} p :=
  Desingularization.SemistableReduction.AlgClosedValuedFields.additivePolynomialDistReductionEqualDegree_of_orthonormal.{u} p (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.exists_denseOrthonormalFamily_of_simpleRoot.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.additivePolynomialDistReduction_of_orthonormal.{u} k iF iA p iP iC)

theorem additivePolynomialDistReduction (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AlgClosedValuedFields.AdditivePolynomialDistReduction.{u} p :=
  @Desingularization.SemistableReduction.AlgClosedValuedFields.additivePolynomialDistReduction_of_equalDegree.{u} p iP (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.additivePolynomialDistReduction_equalDegree.{u} k iF iA p iP iC)

theorem exists_frameOverEtaleExtension (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames.ExistsFrameOverEtaleExtension.{u} p :=
  @Desingularization.SemistableReduction.AdditivePolynomials.existsFrameOverEtaleExtension_of_distanceBoundOfWound.{u} p iP (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.distance_bound_of_wound.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.tensorNormFromSeparable.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.amalgamation_preservesOrthoPBasis.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.frameDescendsFromImmediateExtension.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.separableSubextension_unramified.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.orthonormalPBasis_properties.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.exists_limitFrame_of_sphComplete.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.isWoundInvariance.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.additivePolynomialDistReduction.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.exists_maximalImmediateExtension.{u} k iF iA p iP iC)

theorem woundDatumDichotomy (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.WoundDatumDichotomy.{u} k iF p :=
  @Desingularization.SemistableReduction.ArtinSchreierDiscs.FiberSystemCriteria.woundDatumDichotomy.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.overconvergent_of_gaussPointFiber.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.exists_frameOverEtaleExtension.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.exists_hull_over.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.exists_orthonormal_frame_extending.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.residue_constant.{u} k iF iA p iP iC)

theorem unitriangularNormLeOne_of_wound (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames.UnitriangularNormLeOneOfWound.{u} p :=
  @Desingularization.SemistableReduction.AdditivePolynomials.unitriangularNormLeOneOfWound_of_exists_characters.{u} p iP (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.unipotentTower_basic_properties.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.exists_characterVanishingOnStabilizer.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.exists_characterSplitting.{u} k iF iA p iP iC)

theorem finiteOrbits_of_woundStabilizer (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AdditivePolynomials.FiniteOrbitsOfWoundStabilizer.{u} p :=
  @Desingularization.SemistableReduction.AdditivePolynomials.finiteOrbitsOfWoundStabilizer_of_unitriangularNormLeOne.{u} p iP (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.unitriangularNormLeOne_of_wound.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.ambient_algebraically_closed.{u} k iF iA p iP iC)

theorem finiteOrbits_onResidueClasses (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AdditivePolynomials.FiniteOrbitsOnResidueClasses.{u} p :=
  @Desingularization.SemistableReduction.AdditivePolynomials.finiteOrbitsOnResidueClasses_of_existsFrameOverEtaleExtension.{u} p iP (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.exists_frameOverEtaleExtension.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.finiteOrbits_of_woundStabilizer.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.isWoundInvariance.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.orthonormalPBasis_properties.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.exists_bestApproximation.{u} k iF iA p iP iC)

theorem notWoundAtEnd (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.NotWoundAtEnd.{u} k iF p :=
  @Desingularization.SemistableReduction.AdditivePolynomials.notWoundAtEnd_of_finiteOrbitsOnResidueClasses.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.exists_frameOverEtaleExtension.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.finiteOrbits_onResidueClasses.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.exists_gauss_frame.{u} k iF iA p iP iC)

theorem hasPolynomialFamily_of_notAbhyankar (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AlgClosedValuedFields.HasPolynomialFamilyOfNotAbhyankar.{u} k iF :=
  @Desingularization.SemistableReduction.AffinoidFrames.hasPolynomialFamilyOfNotAbhyankar_of_towerProperties.{u} k iF p (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.exists_initial_frame.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.has_terminal_tower_level.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.exists_isometricTowerLevel.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.exists_orthonormal_frame_extending.{u} k iF iA p iP iC)
    (fun (x0 : Desingularization.SemistableReduction.AffinoidFrames.DiscQuotientKind) =>
      @Desingularization.SemistableReduction.AffinoidFrames.datumExists_of_restrictionIsometric.{u} k iF iA p iP iC
        (@Desingularization.SemistableReduction.AffinoidFrames.restrictionIsometric_of_existsUniqueTaylorMap.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.UniversalPolydiscs.existsUniqueTaylorMap.{u} p iP)) x0)
    (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.finite_zero_pairs_of_wound.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.has_invariant_level_of_deck_finite.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.has_flat_level_of_finite_pairs.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.poly_act_of_not_wound.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.forall_level_deck_properties.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.polyAct_of_infiniteDecks.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.woundDatumDichotomy.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps.notWoundAtEnd.{u} k iF iA p iP iC)

end Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps
