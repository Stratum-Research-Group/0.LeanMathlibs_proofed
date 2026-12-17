import Desingularization.FunctorialResolution.JetTubes.JetSetup.HomogeneousCoordinates
import Desingularization.FunctorialResolution.JetTubes.JetSetup.CoactionOnInitialAlgebras
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchDataExistenceProperty
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.CoactionStablePatches
import Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartPoints.CenterVanishingInvariance
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PointLifting
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.CoveringByNormalizedPatches
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchDataHomogeneity
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BaseRingHomogeneity
import Desingularization.FunctorialResolution.JetTubes.JetSetup.ExistenceOfPatchData
import Desingularization.FunctorialResolution.JetTubes.ChartNormalization.Denominators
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

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.JetTubes.CoefficientExtension

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m) (hρ : IsRepresentation S.ρ)

theorem isHomogeneous_one : Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous (S.coactionGrading hρ) 1 := by
  exact ⟨0, (S.coactionGrading hρ).one⟩

theorem isHomogeneous_T_pow (n : ℕ) : Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous (S.coactionGrading hρ) (S.tCoordinate ^ n) := by
  induction n with
  | zero => simpa using isHomogeneous_one S hρ
  | succ n ih =>
    obtain ⟨l, hl⟩ := ih
    obtain ⟨l', hl'⟩ := homogeneous_parameter S hρ
    exact ⟨l + l', by rw [pow_succ]; exact (S.coactionGrading hρ).mul _ _ _ _ hl hl'⟩

private theorem mem_coactionGrading_pc_iff (l : Fin (S.jetData.rank + 2) → ℤ) (f : S.AmbientFunctionField) :
    f ∈ (S.coactionGrading hρ).pc l ↔ IsWeightVector (S.coaction hρ) l f := by
  unfold coactionGrading
  exact Classical.choose_spec
    (p := fun G : LogRegularModels.TorusGrading k S.AmbientFunctionField (S.jetData.rank + 2) =>
      ∀ (l : Fin (S.jetData.rank + 2) → ℤ) (f : S.AmbientFunctionField), f ∈ G.pc l ↔ IsWeightVector (S.coaction hρ) l f)
    _ l f

private theorem baseEmbedding_X_mem_pc (i : Fin S.L) :
    S.baseEmbedding (MvPolynomial.X i) ∈ (S.coactionGrading hρ).pc (TorusCoaction.coordWeight S hρ i) := by
  rw [mem_coactionGrading_pc_iff]
  have h := TorusCoaction.isWeight_embed_X_inl (S := S) (hρ := hρ) i
  convert h using 1
  simp [polynomialEmbed, baseEmbedding]

private theorem baseEmbedding_X_pow_mem_pc (i : Fin S.L) (n : ℕ) :
    S.baseEmbedding (MvPolynomial.X i ^ n) ∈ (S.coactionGrading hρ).pc (n • TorusCoaction.coordWeight S hρ i) := by
  induction n with
  | zero => simpa using (S.coactionGrading hρ).one
  | succ n ih =>
    rw [pow_succ, map_mul, succ_nsmul]
    exact (S.coactionGrading hρ).mul _ _ _ _ ih (baseEmbedding_X_mem_pc S hρ i)

private theorem baseEmbedding_monomial_one_mem_pc (a : Fin S.L →₀ ℕ) :
    S.baseEmbedding (MvPolynomial.monomial a (1 : k)) ∈
      (S.coactionGrading hρ).pc (WeightComponents.monomialWeight (TorusCoaction.coordWeight S hρ) a) := by
  refine Finsupp.induction a ?_ ?_
  · have h0 : WeightComponents.monomialWeight (TorusCoaction.coordWeight S hρ) 0 = 0 := by
      simp [WeightComponents.monomialWeight]
    rw [h0, ← MvPolynomial.C_apply, map_one, map_one]
    exact (S.coactionGrading hρ).one
  · intro i n f _ _ ih
    rw [← one_mul (1 : k), ← MvPolynomial.monomial_mul, map_mul, WeightComponents.monomialWeight_add,
      WeightComponents.monomialWeight_single, ← MvPolynomial.X_pow_eq_monomial]
    exact (S.coactionGrading hρ).mul _ _ _ _ (baseEmbedding_X_pow_mem_pc S hρ i n) ih

private theorem baseEmbedding_monomial_mem_pc (a : Fin S.L →₀ ℕ) (c : k) :
    S.baseEmbedding (MvPolynomial.monomial a c) ∈
      (S.coactionGrading hρ).pc (WeightComponents.monomialWeight (TorusCoaction.coordWeight S hρ) a) := by
  have hc : MvPolynomial.monomial a c = c • MvPolynomial.monomial a (1 : k) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hc, map_smul]
  exact Submodule.smul_mem _ _ (baseEmbedding_monomial_one_mem_pc S hρ a)

private theorem baseEmbedding_weightComponent_mem_pc (l : CharacterGradings.CharacterLattice S.jetData.rank)
    (p : MvPolynomial (Fin S.L) k) :
    S.baseEmbedding (WeightComponents.weightComponent (TorusCoaction.coordWeight S hρ) l p) ∈
      (S.coactionGrading hρ).pc l := by
  rw [MvPolynomial.as_sum (WeightComponents.weightComponent _ l p), map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hw : WeightComponents.monomialWeight (TorusCoaction.coordWeight S hρ) a = l := by
    by_contra hne
    rw [MvPolynomial.mem_support_iff, WeightComponents.coeff_weightComponent, if_neg hne] at ha
    exact ha rfl
  rw [← hw]
  exact baseEmbedding_monomial_mem_pc S hρ a _

private theorem weightComponent_mem_quotientIdealA {p : MvPolynomial (Fin S.L) k} (hp : p ∈ S.quotientIdealA)
    (l : CharacterGradings.CharacterLattice S.jetData.rank) :
    WeightComponents.weightComponent (TorusCoaction.coordWeight S hρ) l p ∈ S.quotientIdealA := by
  apply WeightComponents.weightComponent_mem
  have hst := S.quotientStable (WeightComponents.CharacterAlgebra k S.jetData.rank)
    (CharacterGradings.diagonalUnits CharacterGradings.latticeGenerator)
    (CharacterGradings.latticeGenerator (Fin.natAdd S.jetData.rank 0))
    (CharacterGradings.latticeGenerator (Fin.natAdd S.jetData.rank 1))
  dsimp only at hst
  have hdiag := (hρ (WeightComponents.CharacterAlgebra k S.jetData.rank)).2.2
    (CharacterGradings.diagonalUnits CharacterGradings.latticeGenerator)
    (CharacterGradings.latticeGenerator (Fin.natAdd S.jetData.rank 0))
    (CharacterGradings.latticeGenerator (Fin.natAdd S.jetData.rank 1))
    (by rw [CharacterGradings.diagonalUnits_val]; exact Matrix.isDiag_diagonal _)
  convert hst.2 p hp using 3
  funext i
  rw [Finset.sum_eq_single i (fun j _ hji => by rw [hdiag (Ne.symm hji), map_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ i) h)]
  have hw := TorusCoaction.coordWeight_spec S hρ i
  unfold CharacterGradings.diagonalEntry at hw
  rw [hw]
  rfl

private theorem exists_homogeneous_span_quotientIdealA :
    ∃ Hs : Finset (MvPolynomial (Fin S.L) k),
      (∀ h ∈ Hs, h ∈ S.quotientIdealA ∧ Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous (S.coactionGrading hρ) (S.baseEmbedding h)) ∧
        S.quotientIdealA ≤ (Ideal.span ↑Hs ⊔ S.quotientIdealI).radical := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian S.quotientIdealA : S.quotientIdealA.FG)
  refine ⟨s.biUnion fun p => (p.support.image (WeightComponents.monomialWeight (TorusCoaction.coordWeight S hρ))).image
    fun l => WeightComponents.weightComponent (TorusCoaction.coordWeight S hρ) l p, ?_, ?_⟩
  · intro h hh
    simp only [Finset.mem_biUnion, Finset.mem_image] at hh
    obtain ⟨p, hp, l, -, rfl⟩ := hh
    have hpA : p ∈ S.quotientIdealA := hs ▸ Submodule.subset_span hp
    exact ⟨weightComponent_mem_quotientIdealA S hρ hpA l, l, baseEmbedding_weightComponent_mem_pc S hρ l p⟩
  · refine le_trans ?_ (le_trans le_sup_left Ideal.le_radical)
    rw [← hs]
    refine Submodule.span_le.2 fun p hp => ?_
    rw [← WeightComponents.sum_weightComponent (TorusCoaction.coordWeight S hρ) p]
    refine Ideal.sum_mem _ fun l hl => Ideal.subset_span ?_
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_image.2 ⟨l, hl, rfl⟩⟩)

theorem exists_groupStable_patchData (hBuild : S.PatchDataExists (Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous (S.coactionGrading hρ))) (T6 : S.TubeCover) (h62 : S.SmoothChartsExist) (hJJ : S.NormalizedIdealsExist)
    (hGA : S.CenterSpansAgree) (hGJ : S.FactorSpansAgree) (hTK : S.ToFieldInjective) (hHB : S.ExistsHomogeneousPatchData hρ) (hSA : S.CenterIdealCoactionStable hρ)
    (hCV : S.TranslatedDenominatorsGenerateUnitIdeal hρ) (hSJ : S.FittingIdealCoactionStable hρ) (hSN : S.WeightedFittingIdealCoactionStable hρ) (hHM : S.ExistsHomogeneousAtlas hρ) :
    ∃ D : S.PatchAtlas, D.IsAdmissible ∧ D.AllPatchesStandardOrTrivial ∧ D.IsCovering ∧ D.IsHomogeneous (S.coactionGrading hρ) ∧ D.IsActionStable (S.coaction hρ) := by
  obtain ⟨D, hDA, hDS, hDC, hDH⟩ := hBuild T6 h62 hJJ hGA hGJ hTK (isHomogeneous_one S hρ) (isHomogeneous_T_pow S hρ)
    (exists_homogeneous_span_quotientIdealA S hρ) hHB
  have hAS : D.IsActionStable (S.coaction hρ) :=
    { ambient_stable := S.coaction_mem_regularFunctions_of_mem_initialAlgebra hρ
      partition_of_unity := hCV D hDA hDS hDC
      center_stable := hSA D hDA hDS
      left_factor_stable := (hSJ D hDA hDS).1
      left_generators_cover := (hSJ D hDA hDS).2
      right_factor_stable := (hSN D hDA hDS).1
      right_generators_cover := (hSN D hDA hDS).2 }
  exact hHM D hDA hDS hDC hDH hAS

theorem exists_groupStable_patchData_of_cover (hBuild : S.PatchDataExists (Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous (S.coactionGrading hρ))) (T6 : S.TubeCover) (h62 : S.SmoothChartsExist) (h63a : S.FormalFiberInvariance)
    (hJJ : S.NormalizedIdealsExist) (hGA : S.CenterSpansAgree) (hGJ : S.FactorSpansAgree) (hTK : S.ToFieldInjective) (hHB : S.ExistsHomogeneousPatchData hρ)
    (hCV : S.TranslatedDenominatorsGenerateUnitIdeal hρ) (hSJ : S.FittingIdealCoactionStable hρ) (hSN : S.WeightedFittingIdealCoactionStable hρ) (hHM : S.ExistsHomogeneousAtlas hρ) :
    ∃ D : S.PatchAtlas, D.IsAdmissible ∧ D.AllPatchesStandardOrTrivial ∧ D.IsCovering ∧ D.IsHomogeneous (S.coactionGrading hρ) ∧ D.IsActionStable (S.coaction hρ) := by
  have hA0 := S.initialAlgebra_invariant hρ
  exact exists_groupStable_patchData S hρ hBuild T6 h62 hJJ hGA hGJ hTK hHB
    (centerIdeal_coaction_stable hρ (centerVanishing_coaction_invariant hρ h62 h63a S.point_lifting hA0) hA0)
    hCV hSJ hSN hHM

theorem covers_patch_rings_of_covers {D : S.PatchAtlas} (h : D.IsCovering) : D.CoversByNormalizedPatches := by
  obtain ⟨ht, Hs, 𝔞f, 𝔟f, hA, hH⟩ := h
  refine ⟨ht, Hs, 𝔞f, 𝔟f, hA, fun h' hh' => ?_⟩
  obtain ⟨h1, h2, hh, h3⟩ := hH h' hh'
  exact ⟨hh, h3, h1, h2⟩

theorem cover_patch_rings (h62 : S.SmoothChartsExist) (h63a : S.FormalFiberInvariance) : S.TranslatedDenominatorsGenerateUnitIdeal hρ := by
  have hA0 := S.initialAlgebra_invariant hρ
  exact covered_by_normalizedPatches hρ h62 h63a S.point_lifting hA0
    (centerVanishing_coaction_invariant hρ h62 h63a S.point_lifting hA0)
    (fun _ _ _ hC => covers_patch_rings_of_covers S hC)

theorem exists_groupStable_patchData_of_charts (hBuild : S.PatchDataExists (Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous (S.coactionGrading hρ))) (T6 : S.TubeCover) (h62 : S.SmoothChartsExist) (h63a : S.FormalFiberInvariance)
    (hJJ : S.NormalizedIdealsExist) (hGA : S.CenterSpansAgree) (hGJ : S.FactorSpansAgree) (hTK : S.ToFieldInjective) (hHB : S.ExistsHomogeneousPatchData hρ)
    (hSJ : S.FittingIdealCoactionStable hρ) (hSN : S.WeightedFittingIdealCoactionStable hρ) (hHM : S.ExistsHomogeneousAtlas hρ) :
    ∃ D : S.PatchAtlas, D.IsAdmissible ∧ D.AllPatchesStandardOrTrivial ∧ D.IsCovering ∧ D.IsHomogeneous (S.coactionGrading hρ) ∧ D.IsActionStable (S.coaction hρ) := by
  exact exists_groupStable_patchData_of_cover S hρ hBuild T6 h62 h63a hJJ hGA hGJ hTK hHB
    (cover_patch_rings S hρ h62 h63a) hSJ hSN hHM

theorem exists_groupStable_patchData_of_perfect [Desingularization.PerfectBaseField k] (hBuild : S.PatchDataExists (Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous (S.coactionGrading hρ))) (T6 : S.TubeCover) (h62 : S.SmoothChartsExist)
    (h63a : S.FormalFiberInvariance) (hJJ : S.NormalizedIdealsExist) (hGA : S.CenterSpansAgree) (hGJ : S.FactorSpansAgree) (hTK : S.ToFieldInjective) (hHB : S.ExistsHomogeneousPatchData hρ)
    (hSJ : S.FittingIdealCoactionStable hρ) (hSN : S.WeightedFittingIdealCoactionStable hρ) :
    ∃ D : S.PatchAtlas, D.IsAdmissible ∧ D.AllPatchesStandardOrTrivial ∧ D.IsCovering ∧ D.IsHomogeneous (S.coactionGrading hρ) ∧ D.IsActionStable (S.coaction hρ) := by
  exact exists_groupStable_patchData_of_charts S hρ hBuild T6 h62 h63a hJJ hGA hGJ hTK hHB hSJ hSN
    (patch_data_homogeneity S hρ)

theorem exists_groupStable_patchData_of_perfect_of_boundary [Desingularization.PerfectBaseField k] (hBuild : S.PatchDataExists (Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous (S.coactionGrading hρ))) (T6 : S.TubeCover) (h62 : S.SmoothChartsExist)
    (h63a : S.FormalFiberInvariance) (hD0 : S.FormalFiberIdealDescription) (hJJ : S.NormalizedIdealsExist) (hGA : S.CenterSpansAgree) (hGJ : S.FactorSpansAgree) (hTK : S.ToFieldInjective)
    (hSJ : S.FittingIdealCoactionStable hρ) (hSN : S.WeightedFittingIdealCoactionStable hρ) :
    ∃ D : S.PatchAtlas, D.IsAdmissible ∧ D.AllPatchesStandardOrTrivial ∧ D.IsCovering ∧ D.IsHomogeneous (S.coactionGrading hρ) ∧ D.IsActionStable (S.coaction hρ) := by
  exact exists_groupStable_patchData_of_perfect S hρ hBuild T6 h62 h63a hJJ hGA hGJ hTK
    (base_ring_homogeneity S hρ h62 hD0 h63a S.point_lifting) hSJ hSN

theorem exists_groupStable_patchData_of_tube [Desingularization.PerfectBaseField k] (T6 : S.TubeCover) (h62 : S.SmoothChartsExist) (h63a : S.FormalFiberInvariance) (hD0 : S.FormalFiberIdealDescription)
    (hJJ : S.NormalizedIdealsExist) (hGA : S.CenterSpansAgree) (hGJ : S.FactorSpansAgree) (hSJ : S.FittingIdealCoactionStable hρ) (hSN : S.WeightedFittingIdealCoactionStable hρ) :
    ∃ D : S.PatchAtlas, D.IsAdmissible ∧ D.AllPatchesStandardOrTrivial ∧ D.IsCovering ∧ D.IsHomogeneous (S.coactionGrading hρ) ∧ D.IsActionStable (S.coaction hρ) := by
  exact exists_groupStable_patchData_of_perfect_of_boundary S hρ (patch_data_exists _) T6 h62 h63a hD0 hJJ hGA hGJ
    (fun _ hh => ChartNormalization.toFunctionField_injective hh) hSJ hSN

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
