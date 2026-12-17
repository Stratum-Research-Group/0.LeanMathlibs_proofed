import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.CoactionOnBlowupCharts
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
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.Functorial.StableCharts Desingularization.FunctorialResolution.JetTubes.CoefficientExtension MvPolynomial

noncomputable section

namespace GroupCoordinateRings

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r L : ℕ}

theorem fg_adjoin_union_finite {A : Subalgebra k K} (hA : A.FG) {s : Set K} (hs : s.Finite) :
    (Algebra.adjoin k ((A : Set K) ∪ s)).FG := by
  classical
  obtain ⟨t, rfl⟩ := hA
  refine ⟨t ∪ hs.toFinset, ?_⟩
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    intro x hx
    rw [Finset.coe_union, Set.Finite.coe_toFinset] at hx
    rcases hx with hx | hx
    · exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin hx))
    · exact Algebra.subset_adjoin (Or.inr hx)
  · refine Algebra.adjoin_le ?_
    rintro x (hx | hx)
    · exact (Algebra.adjoin_mono (by rw [Finset.coe_union]; exact Set.subset_union_left)) hx
    · exact Algebra.subset_adjoin (by rw [Finset.coe_union, Set.Finite.coe_toFinset]; exact Or.inr hx)

theorem fg_away {A : Subalgebra k K} (hA : A.FG) (f : K) : (Desingularization.SemistableReduction.BirationalAlgebra.away A f).FG :=
  fg_adjoin_union_finite hA (Set.finite_singleton _)

theorem fg_normalize (hNF : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k) {A : Subalgebra k K} (hA : A.FG) (hF : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField A) :
    (Desingularization.LogRegularModels.normalization A).FG :=
  (hNF hA hF).1.1

theorem fg_localizedGroupRing {B : Subalgebra k K} (hB : B.FG) (h : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) : (localizedCoordinateRing r L B h).FG := by
  obtain ⟨t, rfl⟩ := hB
  let φ : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K := IsScalarTower.toAlgHom k K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)
  set U : Set (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) := (φ '' (t : Set K)) ∪
    Set.range (fun x => algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (X x)) ∪
    {(algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (determinant r L K))⁻¹} with hU
  have hOG : coordinateRing r L (Algebra.adjoin k (t : Set K)) = Algebra.adjoin k U := by
    apply le_antisymm
    · refine Algebra.adjoin_le ?_
      rintro x ((⟨b, hb, rfl⟩ | hx) | hx)
      · have : φ b ∈ (Algebra.adjoin k (t : Set K)).map φ := ⟨b, hb, rfl⟩
        rw [AlgHom.map_adjoin] at this
        exact Algebra.adjoin_mono (fun y hy => Or.inl (Or.inl hy)) this
      · exact Algebra.subset_adjoin (Or.inl (Or.inr hx))
      · exact Algebra.subset_adjoin (Or.inr hx)
    · refine Algebra.adjoin_le ?_
      rintro x ((⟨b, hb, rfl⟩ | hx) | hx)
      · exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨b, Algebra.subset_adjoin hb, rfl⟩))
      · exact Algebra.subset_adjoin (Or.inl (Or.inr hx))
      · exact Algebra.subset_adjoin (Or.inr hx)
  have hUf : U.Finite :=
    ((t.finite_toSet.image _).union (Set.finite_range _)).union (Set.finite_singleton _)
  have hOGfg : (coordinateRing r L (Algebra.adjoin k (t : Set K))).FG := by
    rw [hOG, Subalgebra.fg_def]; exact ⟨U, hUf, rfl⟩
  exact fg_adjoin_union_finite hOGfg (Set.finite_singleton _)

theorem isFrac_localizedGroupRing {B : Subalgebra k K} (hB : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField B) (h : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField (localizedCoordinateRing r L B h) := by
  letI := (Desingularization.Functorial.StableCharts.toFunctionField r L B).toAlgebra
  haveI := isFractionRing_extension (r := r) (L := L) B hB
  intro z
  obtain ⟨⟨x, y⟩, hxy⟩ := IsLocalization.surj (nonZeroDivisors (MvPolynomial (Coordinate r L) B)) z
  have hxy' : z * Desingularization.Functorial.StableCharts.toFunctionField r L B y = Desingularization.Functorial.StableCharts.toFunctionField r L B x := hxy
  have hy0 : Desingularization.Functorial.StableCharts.toFunctionField r L B y ≠ 0 := by
    intro h0
    have : (y : MvPolynomial (Coordinate r L) B) = 0 := Desingularization.Functorial.StableCharts.toFunctionField_injective B (by rw [h0, map_zero])
    exact nonZeroDivisors.coe_ne_zero y this
  exact ⟨Desingularization.Functorial.StableCharts.toFunctionField r L B x, Desingularization.Functorial.StableCharts.mem_away_of_mem _ _ (Desingularization.Functorial.StableCharts.toFunctionField_mem _ _), Desingularization.Functorial.StableCharts.toFunctionField r L B y, Desingularization.Functorial.StableCharts.mem_away_of_mem _ _ (Desingularization.Functorial.StableCharts.toFunctionField_mem _ _), hy0,
    (eq_div_of_mul_eq hy0 hxy')⟩

theorem isIntegrallyClosed_localizedGroupRing {B : Subalgebra k K} (hN : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal B) (hB : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField B) {h : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hh : h ∈ coordinateRing r L B) :
    IsIntegrallyClosed (localizedCoordinateRing r L B h) :=
  isIntegrallyClosed_of_normal _ (fun _ hz => mem_localizedExtension_of_isIntegral B hN hB hh hz) (isFrac_localizedGroupRing hB h)

end GroupCoordinateRings

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

theorem fg_baseAlgebra : S.baseAlgebra.FG := by
  rw [Subalgebra.fg_def]
  exact ⟨_, (Set.finite_range _).union (S.baseIdealGenerators.finite_toSet.image _), rfl⟩

theorem fg_normalizedBaseAlgebra (hNF : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k) : S.normalizedBaseAlgebra.FG := GroupCoordinateRings.fg_normalize hNF fg_baseAlgebra isFrac_ambient

namespace PatchAtlas

variable {D : S.PatchAtlas}

theorem fg_patchRing (hNF : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k) (a : Fin D.numPatches) : (D.patchRing a).FG :=
  GroupCoordinateRings.fg_away (GroupCoordinateRings.fg_away (fg_normalizedBaseAlgebra hNF) _) _

theorem centerSet_finite (a : Fin D.numPatches) : (D.centerSet a).Finite := (Set.finite_range _).insert _

theorem fg_blowupChart (hNF : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k) (a : Fin D.numPatches) : (D.blowupChart a).FG :=
  GroupCoordinateRings.fg_normalize hNF (GroupCoordinateRings.fg_adjoin_union_finite (fg_patchRing hNF a) ((centerSet_finite a).image _))
    (fraction_subalgebra_mono (fun _ hx => Algebra.subset_adjoin (Or.inl hx)) (isFrac_baseChart a))

theorem localizedGroupRing_noetherian_integrallyClosed_finiteType (hNF : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k) (hρ : IsRepresentation S.ρ) (hA0 : S.CoactionPreservesBaseAlgebra hρ) (hD : D.IsAdmissible) (hF : D.AllPatchesStandardOrTrivial)
    (a a' : Fin D.numPatches) :
    IsNoetherianRing (localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a'))) ∧
      IsIntegrallyClosed (localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a'))) ∧
      Algebra.FiniteType k (localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a'))) := by
  have hft : Algebra.FiniteType k (localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a'))) :=
    (Subalgebra.fg_iff_finiteType _).1 (GroupCoordinateRings.fg_localizedGroupRing (fg_blowupChart hNF a) _)
  exact ⟨Algebra.FiniteType.isNoetherianRing k _,
    GroupCoordinateRings.isIntegrallyClosed_localizedGroupRing (normal_blowupChart a) (isFrac_blowupChart a) (coaction_normalizedBaseAlgebra_mem_groupRing_blowupChart hρ hA0 hD hF a _ (patchDenominator_mem_base hD a')), hft⟩

end PatchAtlas

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
