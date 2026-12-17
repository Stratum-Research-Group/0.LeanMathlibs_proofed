import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.ParameterCoaction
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

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

private theorem jt_toD0_Tnu {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h)
    (hb : toField hh b ≠ 0) : blowupRingToField hh 𝔞 b hb (S.normalizedChartParameter h 𝔞 b) = S.tCoordinate := by
  show localizedRingToField hh b hb (algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) (S.chartParameter h)) = S.tCoordinate
  rw [localizedRingToField_algebraMap, toField_parameter]

namespace PatchAtlas

variable {D : S.PatchAtlas}

private theorem jt_X0Y_le_D0Y (a : Fin D.numPatches) : D.patchRing a ≤ D.blowupChart a :=
  Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupComp.le_normalizedBlowupChart _ _ _

theorem exists_T_pow_mem_span_j_generators (hF : D.AllPatchesStandardOrTrivial) (a : Fin D.numPatches) : ∃ n : ℕ, S.tCoordinate ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn (D.blowupChart a) (D.fittingSet a) := by
  rcases hF a with hT | ⟨h, hh, φ, 𝔞, 𝔟, b, hb, n, jj, nf, hP⟩
  · refine ⟨0, ?_⟩
    rw [pow_zero, hT.2.2.2.1]
    exact Submodule.subset_span (Set.mem_singleton 1)
  · obtain ⟨-, -, -, -, -, hJJ, -, -, -, -, -, hJ, -⟩ := hP
    refine ⟨n, ?_⟩
    rw [hJ]
    refine Submodule.subset_span ⟨_, hJJ.1, ?_⟩
    rw [map_pow, jt_toD0_Tnu]

variable (hρ : IsRepresentation S.ρ)

theorem stable_j_generators_of_isTPatch_right (hF : D.AllPatchesStandardOrTrivial) {a a' : Fin D.numPatches} (hT : D.IsTrivialPatch a') :
    ∀ s ∈ D.fittingSet a', IsCombinationOf (localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a'))) (D.fittingSet a) (S.coaction hρ s) := by
  intro s hs
  rw [hT.2.2.2.1, Set.mem_singleton_iff] at hs
  subst hs
  obtain ⟨n, hn⟩ := exists_T_pow_mem_span_j_generators hF a
  have e : S.coaction hρ 1 = ((algebraMap S.AmbientFunctionField S.GroupFunctionField S.tCoordinate)⁻¹) ^ n * algebraMap S.AmbientFunctionField S.GroupFunctionField (S.tCoordinate ^ n) := by
    rw [map_one, map_pow, ← mul_pow, inv_mul_cancel₀ S.algebraMap_T_ne_zero, one_pow]
  rw [e]
  exact NormComparison.comb_mul_of_mem_spanIn (fun x hx => algebraMap_mem_of_mem_patchRing a _ hx) hn (pow_mem (inv_T_mem_localizedRing hρ hT) _)

theorem cover_j_generators_of_isTPatch_right (hD : D.IsAdmissible) {a a' : Fin D.numPatches} (hT : D.IsTrivialPatch a') (e : Fin (D.numFittingGenerators a)) :
    ∃ d : Fin (D.numFittingGenerators a') → S.GroupFunctionField,
      (∀ e', d e' ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a'))) ∧
      algebraMap S.AmbientFunctionField S.GroupFunctionField (D.fittingGenerator a e) = ∑ e', d e' * S.coaction hρ (D.fittingGenerator a' e') := by
  classical
  have h1 : ∀ e', D.fittingGenerator a' e' = 1 := fun e' => by
    have : D.fittingGenerator a' e' ∈ D.fittingSet a' := ⟨e', rfl⟩
    rwa [hT.2.2.2.1, Set.mem_singleton_iff] at this
  have h0 : (1 : S.AmbientFunctionField) ∈ Set.range (D.fittingGenerator a') := by
    have : (1 : S.AmbientFunctionField) ∈ D.fittingSet a' := by rw [hT.2.2.2.1]; exact Set.mem_singleton 1
    exact this
  obtain ⟨e0, -⟩ := h0
  refine ⟨fun e' => if e' = e0 then algebraMap S.AmbientFunctionField S.GroupFunctionField (D.fittingGenerator a e) else 0, fun e' => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact algebraMap_mem_of_mem_patchRing a _ (hD.fittingGenerator_mem a e)
    · exact zero_mem _
  · simp only [h1, map_one, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem stable_j_generators_of_isTPatch_left (hD : D.IsAdmissible) {a a' : Fin D.numPatches} (hT : D.IsTrivialPatch a)
    (hα : ∀ z ∈ D.blowupChart a', S.coaction hρ z ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a'))) :
    ∀ s ∈ D.fittingSet a', IsCombinationOf (localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a'))) (D.fittingSet a) (S.coaction hρ s) := by
  rintro s ⟨e, rfl⟩
  refine ⟨Unit, inferInstance, fun _ => 1, fun _ => S.coaction hρ (D.fittingGenerator a' e), fun _ => ?_,
    fun _ => hα _ (hD.fittingGenerator_mem a' e), ?_⟩
  · rw [hT.2.2.2.1]; exact Set.mem_singleton 1
  · simp

theorem cover_j_generators_of_isTPatch_left (hF : D.AllPatchesStandardOrTrivial) {a a' : Fin D.numPatches} (hT : D.IsTrivialPatch a)
    (hα : ∀ z ∈ D.blowupChart a', S.coaction hρ z ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a'))) (e : Fin (D.numFittingGenerators a)) :
    ∃ d : Fin (D.numFittingGenerators a') → S.GroupFunctionField,
      (∀ e', d e' ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a'))) ∧
      algebraMap S.AmbientFunctionField S.GroupFunctionField (D.fittingGenerator a e) = ∑ e', d e' * S.coaction hρ (D.fittingGenerator a' e') := by
  have h1 : D.fittingGenerator a e = 1 := by
    have : D.fittingGenerator a e ∈ D.fittingSet a := ⟨e, rfl⟩
    rwa [hT.2.2.2.1, Set.mem_singleton_iff] at this
  obtain ⟨n, hn⟩ := exists_T_pow_mem_span_j_generators hF a'
  obtain ⟨N, f, g, hfg⟩ := Submodule.mem_span_set'.1 hn
  set c : S.GroupFunctionField := ((algebraMap S.AmbientFunctionField S.GroupFunctionField S.tCoordinate)⁻¹ * (Desingularization.Functorial.StableCharts.ofPolynomial S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField (X Coordinate.firstTorus))⁻¹) ^ n with hcdef
  have hc : c ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a')) := by
    refine pow_mem (mul_mem ?_ (u_inv_mem_localizedRing a _)) _
    rw [← map_inv₀]; exact algebraMap_mem_of_mem_patchRing a _ (jt_X0Y_le_D0Y a (inv_T_mem_chartRing hT))
  have e2 : (1 : S.GroupFunctionField) = c * S.coaction hρ (S.tCoordinate ^ n) := by
    rw [map_pow, S.coaction_T hρ, hcdef, ← mul_pow]
    have h1 := S.algebraMap_T_ne_zero
    have h2 := u_ne_zero S
    field_simp
    rw [one_pow]
  have e1 : algebraMap S.AmbientFunctionField S.GroupFunctionField (D.fittingGenerator a e) = ∑ i, (c * S.coaction hρ (f i : S.AmbientFunctionField)) * S.coaction hρ (g i : S.AmbientFunctionField) := by
    rw [h1, map_one, e2, ← hfg, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]; ring
  obtain ⟨d', hd', he⟩ := NormComparison.exists_reindex_sum (localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a'))) (D.fittingGenerator a')
    (S.coaction hρ) (fun i => (g i : S.AmbientFunctionField)) (fun i => c * S.coaction hρ (f i : S.AmbientFunctionField)) (fun i => (g i).2)
    (fun i => mul_mem hc (hα _ (f i).2))
  exact ⟨d', hd', e1.trans he⟩

end PatchAtlas

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
