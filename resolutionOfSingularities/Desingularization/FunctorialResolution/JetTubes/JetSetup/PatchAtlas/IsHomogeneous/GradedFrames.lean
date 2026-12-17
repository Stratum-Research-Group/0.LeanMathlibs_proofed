import Desingularization.FunctorialResolution.JetTubes.JetSetup.ParameterChart.RegularityOfParameterCharts
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.IsAdmissible.AdmissibleAtlases
import Desingularization.FunctorialResolution.JetTubes.CharacterGradings.DiagonalRepresentations
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

def parameterIdeal (S : JetSetup k A K Q q m) : _root_.Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField := fun R => _root_.Desingularization.LogRegularModels.spanIn R {S.tCoordinate}

namespace ParameterChart

variable {j : ℕ} {G : _root_.Desingularization.LogRegularModels.TorusGrading k S.AmbientFunctionField j}

theorem homogeneous_mul {f g : S.AmbientFunctionField} (hf : Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G f) (hg : Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G g) : Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G (f * g) := by
  obtain ⟨l, hl⟩ := hf
  obtain ⟨l', hl'⟩ := hg
  exact ⟨l + l', G.mul l l' f g hl hl'⟩

theorem homogeneous_pow {f : S.AmbientFunctionField} (hf : Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G f) (n : ℕ) : Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G (f ^ n) := by
  induction n with
  | zero => exact ⟨0, by rw [pow_zero]; exact G.one⟩
  | succ n ih => rw [pow_succ]; exact homogeneous_mul ih hf

end ParameterChart

namespace PatchAtlas

variable (D : S.PatchAtlas)

structure IsHomogeneous {j : ℕ} (G : _root_.Desingularization.LogRegularModels.TorusGrading k S.AmbientFunctionField j) : Prop where
  ambient_invariant : G.IsInvariant S.baseAlgebra
  parameter_homogeneous : Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G S.tCoordinate
  outer_denominator_homogeneous : ∀ a, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G (D.firstDenominator a)
  inner_denominator_homogeneous : ∀ a, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G (D.secondDenominator a)
  center_generators_homogeneous : ∀ a i, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G (D.centerGenerator a i)
  left_generators_homogeneous : ∀ a j, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G (D.fittingGenerator a j)
  right_generators_homogeneous : ∀ a e, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G (D.weightedFittingGenerator a e)

variable {D} {j : ℕ} {G : _root_.Desingularization.LogRegularModels.TorusGrading k S.AmbientFunctionField j} (hH : D.IsHomogeneous G)
include hH

namespace IsHomogeneous

theorem selected_homogeneous (a : Fin D.numPatches) (e) : Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G (D.mixedGenerator a e) := by
  rcases e with e | e
  · exact hH.right_generators_homogeneous a e
  · exact ParameterChart.homogeneous_mul (ParameterChart.homogeneous_pow hH.parameter_homogeneous _)
      (hH.left_generators_homogeneous a e)

theorem center_homogeneous (a : Fin D.numPatches) : ∀ f ∈ D.centerSet a, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G f := by
  intro f hf
  simp only [JetSetup.PatchAtlas.centerSet, Set.mem_insert_iff, Set.mem_range] at hf
  rcases hf with rfl | ⟨i, rfl⟩
  · exact ParameterChart.homogeneous_pow hH.parameter_homogeneous _
  · exact hH.center_generators_homogeneous a i

theorem right_factor_homogeneous (a : Fin D.numPatches) : ∀ f ∈ D.mixedSet a, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G f := by
  intro f hf
  rcases hf with ⟨e, rfl⟩ | hf
  · exact hH.right_generators_homogeneous a e
  · obtain ⟨x, hx, y, ⟨i, rfl⟩, rfl⟩ := Set.mem_mul.1 hf
    rw [Set.mem_singleton_iff.1 hx]
    exact ParameterChart.homogeneous_mul (ParameterChart.homogeneous_pow hH.parameter_homogeneous _)
      (hH.left_generators_homogeneous a i)

theorem product_center_homogeneous (a : Fin D.numPatches) : ∀ f ∈ D.productSet a, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G f := by
  intro f hf
  obtain ⟨x, ⟨i, rfl⟩, y, hy, rfl⟩ := Set.mem_mul.1 hf
  exact ParameterChart.homogeneous_mul (hH.left_generators_homogeneous a i) (hH.right_factor_homogeneous a y hy)

theorem unit_homogeneous (i : D.ChartIndex) : Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G (D.chartRatio i) := by
  obtain ⟨l, hl⟩ := hH.selected_homogeneous i.1 i.2.2
  show Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G (S.tCoordinate ^ S.M * D.fittingGenerator i.1 i.2.1 / D.mixedGenerator i.1 i.2.2)
  rw [div_eq_mul_inv]
  exact ParameterChart.homogeneous_mul
    (ParameterChart.homogeneous_mul (ParameterChart.homogeneous_pow hH.parameter_homogeneous _)
      (hH.left_generators_homogeneous _ _)) ⟨-l, G.inv l _ hl⟩

variable [Desingularization.PerfectBaseField k]

theorem base_invariant : G.IsInvariant S.normalizedBaseAlgebra := by
  have hfg : S.baseAlgebra.FG := by
    refine ⟨((Set.finite_range S.ambientCoordinate).union
      (S.baseIdealGenerators.finite_toSet.image
        (fun p => S.baseEmbedding p / S.tCoordinate ^ S.M))).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset]
    rfl
  exact ChartProperties.normalizationInvariant k hH.ambient_invariant hfg (JetSetup.fraction_field_ambient S)

theorem baseChart_invariant (a : Fin D.numPatches) : G.IsInvariant (D.patchRing a) := by
  exact GradingProperties.inv_away_of_isHomogeneous G
    (GradingProperties.inv_away_of_isHomogeneous G hH.base_invariant (hH.outer_denominator_homogeneous a))
    (hH.inner_denominator_homogeneous a)

variable (hG : D.IsAdmissible)
include hG

theorem blowupChart_invariant (a : Fin D.numPatches) : G.IsInvariant (D.blowupChart a) := by
  have hfin : (D.centerSet a).Finite := by
    unfold JetSetup.PatchAtlas.centerSet
    exact (Set.finite_range _).insert _
  exact ((ChartProperties.normalizedBlowupChartDescription k).blc_chart (hG.isChart_baseChart a).1 hfin).2 G
    (hH.baseChart_invariant a) (hH.center_homogeneous a) (ParameterChart.homogeneous_pow hH.parameter_homogeneous _)

theorem chartRing_invariant (i : D.ChartIndex) : G.IsInvariant (D.secondBlowupChart i) := by
  have hD := ChartProperties.normalizedBlowupChartDescription k
  have hcen : (D.centerSet i.1).Finite := by
    unfold JetSetup.PatchAtlas.centerSet
    exact (Set.finite_range _).insert _
  have hprod : (D.productSet i.1).Finite :=
    (Set.finite_range _).mul ((Set.finite_range _).union ((Set.finite_singleton _).mul (Set.finite_range _)))
  have hA : _root_.Desingularization.LogRegularModels.IsAffineChart (D.blowupChart i.1) :=
    (hD.blc_chart (hG.isChart_baseChart i.1).1 hcen).1
  exact (hD.blc_chart hA hprod).2 G (hH.blowupChart_invariant hG i.1) (hH.product_center_homogeneous i.1)
    (ParameterChart.homogeneous_mul (hH.left_generators_homogeneous _ _) (hH.selected_homogeneous _ _))

theorem affineChart_invariant (i : D.ChartIndex) : G.IsInvariant (D.affineChart i) := by
  exact GradingProperties.inv_away_of_isHomogeneous G (hH.chartRing_invariant hG i) (hH.unit_homogeneous i)

end IsHomogeneous

variable [Desingularization.PerfectBaseField k]

omit hH in
theorem parameter_mem_of_spec_subset {C : Subalgebra k S.AmbientFunctionField} (hC : _root_.Desingularization.LogRegularModels.spec C ⊆ D.resolvedSpace) : S.tCoordinate ∈ C := by
  refine Localizations.mem_iff_forall_mem_spec.2 fun R hR => ?_
  exact JetSetup.PatchAtlas.coordinate_mem_of_mem_totalSpace D (hC hR) (Sum.inr (Sum.inl ()))

variable (hG : D.IsAdmissible)
include hG

omit hH in
theorem mem_spec_torusChart_of_inv_mem (hall : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec S.torusChart, R ∈ D.resolvedSpace) {R : Subalgebra k S.AmbientFunctionField} (hR : R ∈ D.resolvedSpace)
    (hT : S.tCoordinate⁻¹ ∈ R) : R ∈ _root_.Desingularization.LogRegularModels.spec S.torusChart := by
  refine NormalVarietyProperties.mem_spec_of_le_of_mem_variety (ChartProperties.subalgebraSpectrumProperties k)
    hG.isVariety_totalSpace.1 hall hR ?_
  refine Algebra.adjoin_le ?_
  rintro x (⟨v, rfl⟩ | hx)
  · exact JetSetup.PatchAtlas.coordinate_mem_of_mem_totalSpace D hR v
  · rw [Set.mem_singleton_iff.1 hx]
    exact hT

def gradedFrame (hall : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec S.torusChart, R ∈ D.resolvedSpace) : _root_.Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField j where
  X := D.resolvedSpace
  G := G
  π := S.parameterIdeal
  var := hG.isVariety_totalSpace.1
  inv := fun R hR => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hR
    exact ⟨_, (hG.isChart_affineChart i).1, hH.affineChart_invariant hG i, hi, Set.subset_iUnion (fun i => _root_.Desingularization.LogRegularModels.spec (D.affineChart i)) i⟩
  idl := fun _ _ hC => ⟨{S.tCoordinate}, Set.finite_singleton _, Set.singleton_subset_iff.2 (parameter_mem_of_spec_subset hC),
    ⟨_, Set.mem_singleton _, ParameterChart.parameter_ne_zero S⟩, fun _ _ => rfl⟩
  πinv := fun _ _ _ hC => ⟨{S.tCoordinate}, Set.singleton_subset_iff.2 (parameter_mem_of_spec_subset hC),
    fun f hf => by rw [Set.mem_singleton_iff.1 hf]; exact hH.parameter_homogeneous, fun _ _ => rfl⟩
  reg := fun R hR h1 => Desingularization.SemistableReduction.SchemeModels.goodOfRegularUnitIdeal_of_sncIffRegularParameters k (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.sncIffRegularParameters k) S.AmbientFunctionField D.resolvedSpace S.parameterIdeal hG.isVariety_totalSpace.1 R hR
    (D.isRegularLocalRing_of_span_parameter hG.isVariety_totalSpace.1 hall hR h1) h1

theorem gradedFrame_spec (hall : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec S.torusChart, R ∈ D.resolvedSpace) :
    (gradedFrame hH hG hall).X = D.resolvedSpace ∧ (gradedFrame hH hG hall).G = G ∧
    (∀ i, Desingularization.LogRegularModels.IsAffineChart (D.affineChart i) ∧ G.IsInvariant (D.affineChart i) ∧ _root_.Desingularization.LogRegularModels.spec (D.affineChart i) ⊆ (gradedFrame hH hG hall).X) ∧
    (∀ R ∈ (gradedFrame hH hG hall).X, ∃ i, R ∈ _root_.Desingularization.LogRegularModels.spec (D.affineChart i)) ∧
    (∀ R, (gradedFrame hH hG hall).π R = _root_.Desingularization.LogRegularModels.spanIn R {S.ambientCoordinate (Sum.inr (Sum.inl ()))}) ∧
    S.ambientCoordinate (Sum.inr (Sum.inl ())) ≠ 0 ∧
    (∀ R ∈ (gradedFrame hH hG hall).X, S.ambientCoordinate (Sum.inr (Sum.inl ())) ∈ R) ∧
    (∀ i v, S.ambientCoordinate v ∈ D.affineChart i) ∧
    (∀ R ∈ (gradedFrame hH hG hall).X, (S.ambientCoordinate (Sum.inr (Sum.inl ())))⁻¹ ∈ R → ∃ B : Subalgebra k S.AmbientFunctionField,
      B = Algebra.adjoin k (Set.range S.ambientCoordinate ∪ {(S.ambientCoordinate (Sum.inr (Sum.inl ())))⁻¹}) ∧ R ∈ _root_.Desingularization.LogRegularModels.spec B) := by
  refine ⟨rfl, rfl, fun i => ⟨(hG.isChart_affineChart i).1, hH.affineChart_invariant hG i,
    Set.subset_iUnion (fun i => _root_.Desingularization.LogRegularModels.spec (D.affineChart i)) i⟩,
    fun R hR => Set.mem_iUnion.1 hR, fun R => rfl, ParameterChart.parameter_ne_zero S,
    fun R hR => JetSetup.PatchAtlas.coordinate_mem_of_mem_totalSpace D hR _,
    fun i v => JetSetup.PatchAtlas.coordinate_mem_affineChart D i v,
    fun R hR hT => ⟨S.torusChart, rfl, mem_spec_torusChart_of_inv_mem hG hall hR hT⟩⟩

end PatchAtlas

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
