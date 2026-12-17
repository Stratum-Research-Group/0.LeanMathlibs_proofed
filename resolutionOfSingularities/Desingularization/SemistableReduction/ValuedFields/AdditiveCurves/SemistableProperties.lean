import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SemistableCases
universe u

namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition

theorem specialFiber_isReduced (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.IsFrameInvariant.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.frame_invariance.{u} p iP (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.exists_semistable_model_of_charP.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.rootChart_comp.{u} k iF iA p iP iC)

theorem isStrictNormalCrossings_specialFiber (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.TensorThreeThree.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.tensorProduct_isBounded.{u} p iP (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.isLinearlyCompact_inter.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.isLinearlyCompact_sup.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.specialFiber_isReduced.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.clopenOfFinite_union.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.rootChart_valuation_eq.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.exists_semistable_model_of_charP.{u} k iF iA p iP iC)

theorem flat_of_isSemistable (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.ExistsUpperTriangularFrame.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.exists_upperTriangularFrame.{u} p iP

theorem genericFiber_smooth (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.basicTower.{u} :=
  Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.exists_upperTriangular_basis.{u}

theorem isSemistable_baseChange (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.characterExtension.{u} :=
  Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.characteristicExpansion_exists.{u}

theorem isSemistable_of_etale (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.splitCharacter.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.isClosed_of_splits.{u} p iP

theorem isSemistable_comp_blowup (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.IsPairInvariant.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.PairInvariantFrame.pairInvariance_of.{u} p iP (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.exists_semistable_model_of_charP.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.rootChart_comp.{u} k iF iA p iP iC)

theorem exists_blowup_isSemistable (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.descent.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.descent_of_basicTower_of_isPairInvariant.{u} p iP (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.genericFiber_smooth.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.isSemistable_baseChange.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.isSemistable_of_etale.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.isSemistable_comp_blowup.{u} k iF iA p iP iC)

theorem exists_finite_extension_isSemistable (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.IsUnramified.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.isUnramified.{u} p iP

theorem isSemistable_iff_forall_local (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.IsFrameMaximal.{u} :=
  Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.frame_maximality.{u}

theorem isSemistable_localization (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.IsSeparablyWound.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.isClosed_of_isWound_of_separable.{u} p iP

theorem isNormal_of_isSemistable (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.traceOfWound.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.isWound_of_transcendence.{u} p iP (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.isSemistable_localization.{u} k iF iA p iP iC)

theorem specialFiber_components_smooth (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.windowBasis.{u} :=
  Desingularization.SemistableReduction.RegularModels.AdditiveCurves.integralBasis_exists.{u}

theorem multiplicity_specialFiber_eq_one (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.LatticeFiniteGeneration.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.AdditiveCurves.lattice_fg.{u} p iP

theorem isProper_of_isSemistable (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.BestApproximation.{u} :=
  Desingularization.SemistableReduction.RegularModels.AdditiveCurves.bestApproximation.{u}

theorem isSemistable_of_isOpenImmersion (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.WindowRestriction.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.AdditiveCurves.newton_lift_exists.{u} p iP (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.multiplicity_specialFiber_eq_one.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.isProper_of_isSemistable.{u} k iF iA p iP iC)

theorem genericFiber_eq_of_isSemistable (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.WindowHom.{u} p :=
  Desingularization.SemistableReduction.RegularModels.AdditiveCurves.exists_ringHom_of.{u} p (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.specialFiber_components_smooth.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.isSemistable_of_isOpenImmersion.{u} k iF iA p iP iC)

theorem isCohenMacaulay_of_isSemistable (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.WindowCondition.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.AdditiveCurves.windowCondition_of_windowHom.{u} p iP (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.genericFiber_eq_of_isSemistable.{u} k iF iA p iP iC)

theorem isSemistable_pullback (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.SemistableReductionDimThree.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.exists_orthogonal_basis_of_sphericallyComplete.{u} p iP (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.rootChart_isInvertibleChart.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.isStrictNormalCrossings_specialFiber.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.flat_of_isSemistable.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.exists_blowup_isSemistable.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.exists_finite_extension_isSemistable.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.clopenOfFinite_union.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.isSemistable_iff_forall_local.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.isNormal_of_isSemistable.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.isCohenMacaulay_of_isSemistable.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.isLinearlyCompact_taylorExpansion.{u} k iF iA p iP iC)

theorem exists_chart_isSemistable (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.CoordinateLineDomain.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.UniversalSplitting.SemistableModelExistence.coordinateLineDomain.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.isLinearlyCompact_of_maximalImmediate.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.isSemistable_pullback.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.convexHullProperty_of_charP.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.semistable_reduction_additive_charP.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.amalgamation_residueField.{u} k iF iA p iP iC)

theorem isSemistable_of_forall_stalk (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.ExistsFrame.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.isWound_criterion.{u} p iP (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.genericFiber_smooth.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.isSemistable_baseChange.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.isSemistable_of_etale.{u} k iF iA p iP iC)

theorem krullDim_specialFiber_eq (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.endomorphismAlgebra.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.endomorphismAlgebra_of_existsFrame.{u} p iP (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.isSemistable_of_forall_stalk.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.exists_semistable_model_of_charP.{u} k iF iA p iP iC)

theorem isSemistable_prod (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.IsFiniteEndomorphism.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.endomorphism_finite.{u} p iP (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.isSemistable_pullback.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.krullDim_specialFiber_eq.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.isNormal_of_isSemistable.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.clopenOfFinite_union.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.isProper_of_isSemistable.{u} k iF iA p iP iC)

theorem exists_ramified_extension_isSemistable (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TerminalDomain.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.isDivisionRing_end_of_finite.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.isSemistable_pullback.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.isSemistable_prod.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.thickSubset_of_le.{u} k iF iA p iP iC)

theorem isSemistable_normalization (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AdditiveCurves.Block.{u} k iF :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.block_of_derivation.{u} k iF p (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.semistable_of_additive_reduction_charP.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.additive_curve_semistable_of_charP.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.isRegular_of_isSemistable.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.semistable_reduction_additive_charP.{u} k iF iA p iP iC)
    (fun (x0 : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ExtensionKind) =>
      @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.exists_approximationData.{u} k iF iA p iP iC
        (@Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.residueField_extension_finite.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.HullDynamics.exists_taylorExpansion.{u} p iP)) x0)
    (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.amalgamation_comm.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.amalgamation_map.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.amalgamation_valuation_eq.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.amalgamation_isLocalRing.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.thickSubset_univ.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.isLinearlyCompact_of_le.{u} k iF iA p iP iC)
    (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.exists_chart_isSemistable.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.exists_ramified_extension_isSemistable.{u} k iF iA p iP iC)

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition
