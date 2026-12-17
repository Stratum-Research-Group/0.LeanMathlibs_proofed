import Desingularization.FunctorialResolution.JetTubes.JetSetup.CoactionProperties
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

namespace NormComparison

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r L : ℕ}

theorem comb_mul_of_mem_spanIn {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)} {B : Subalgebra k K}
    (hB : ∀ b ∈ B, algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) b ∈ R) {G : Set K} {x : K} (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn B G) {c : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K}
    (hc : c ∈ R) : IsCombinationOf R G (c * algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) x) := by
  have hx' : x ∈ Submodule.span B G := hx
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp hx'
  refine ⟨Fin n, inferInstance, fun i => (g i : K), fun i => c * algebraMap K _ (f i : K), fun i => (g i).2,
    fun i => R.mul_mem hc (hB _ (f i).2), ?_⟩
  rw [← hfg, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Subalgebra.smul_def, smul_eq_mul, map_mul, mul_assoc]

theorem exists_reindex_sum {ι E : Type} [Fintype ι] [Fintype E] (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)) (g : ι → K)
    (f : K → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (y : E → K) (d : E → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (hy : ∀ e, y e ∈ Set.range g) (hd : ∀ e, d e ∈ R) :
    ∃ d' : ι → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K, (∀ i, d' i ∈ R) ∧ ∑ e, d e * f (y e) = ∑ i, d' i * f (g i) := by
  classical
  choose σ hσ using hy
  refine ⟨fun i => ∑ e ∈ Finset.univ.filter (fun e => σ e = i), d e, fun i => R.sum_mem fun e _ => hd e, ?_⟩
  rw [← Finset.sum_fiberwise Finset.univ σ (fun e => d e * f (y e))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← hσ e, (Finset.mem_filter.mp he).2]

end NormComparison

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

theorem coaction_T (hρ : IsRepresentation S.ρ) : S.coaction hρ S.tCoordinate =
    algebraMap S.AmbientFunctionField S.GroupFunctionField S.tCoordinate * Desingularization.Functorial.StableCharts.ofPolynomial S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField (X Coordinate.firstTorus) := by
  exact extendedCoaction_tVar _ _ _

theorem u_ne_zero : Desingularization.Functorial.StableCharts.ofPolynomial S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField (X Coordinate.firstTorus) ≠ 0 := by
  exact (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Coordinate S.jetData.rank (S.L + S.jetData.rank)) S.AmbientFunctionField)
    (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField))).mpr (X_ne_zero _)

theorem algebraMap_T_ne_zero : algebraMap S.AmbientFunctionField S.GroupFunctionField S.tCoordinate ≠ 0 := by
  exact (map_ne_zero _).mpr (ParameterChart.parameter_ne_zero S)

theorem mem_baseRing_T : S.tCoordinate ∈ S.normalizedBaseAlgebra := by
  have hT : S.tCoordinate ∈ S.baseAlgebra := algebraMap_mem_ambient S (X (Sum.inr (Sum.inl ())))
  exact Algebra.subset_adjoin (show IsIntegral S.baseAlgebra S.tCoordinate from
    isIntegral_algebraMap (R := S.baseAlgebra) (x := ⟨S.tCoordinate, hT⟩))

variable {S}

namespace PatchAtlas

variable {D : S.PatchAtlas}

theorem mem_patchRing_T (a : Fin D.numPatches) : S.tCoordinate ∈ D.blowupChart a := by
  exact le_blowupChart (D.patchRing a) (D.centerSet a) _ (base_le_baseChart a (mem_baseRing_T S))

private theorem coordinateRing_le_localized {F : Type u} [Field F] [Algebra k F] (r L : ℕ) (R : Subalgebra k F)
    (h : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L F) :
    coordinateRing r L R ≤ localizedCoordinateRing r L R h := by
  intro z hz
  unfold localizedCoordinateRing
  exact Algebra.subset_adjoin (Or.inl hz)

private theorem inv_mem_localizedCoordinateRing {F : Type u} [Field F] [Algebra k F] (r L : ℕ) (R : Subalgebra k F)
    (h : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L F) :
    h⁻¹ ∈ localizedCoordinateRing r L R h := by
  unfold localizedCoordinateRing
  exact Algebra.subset_adjoin (Or.inr rfl)

private theorem algebraMap_mem_coordinateRing {F : Type u} [Field F] [Algebra k F] (r L : ℕ) {R : Subalgebra k F} {x : F}
    (hx : x ∈ R) : algebraMap F (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L F) x ∈ coordinateRing r L R := by
  unfold coordinateRing
  exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨x, hx, rfl⟩))

private theorem X_mem_coordinateRing {F : Type u} [Field F] [Algebra k F] (r L : ℕ) (R : Subalgebra k F) (c : Coordinate r L) :
    algebraMap (MvPolynomial (Coordinate r L) F) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L F) (X c) ∈ coordinateRing r L R := by
  unfold coordinateRing
  exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨c, rfl⟩))

theorem algebraMap_mem_of_mem_patchRing (a : Fin D.numPatches) (h' : S.GroupFunctionField) {x : S.AmbientFunctionField} (hx : x ∈ D.blowupChart a) :
    algebraMap S.AmbientFunctionField S.GroupFunctionField x ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) h' := by
  exact coordinateRing_le_localized _ _ _ _ (algebraMap_mem_coordinateRing _ _ hx)

theorem u_mem_localizedRing (a : Fin D.numPatches) (h' : S.GroupFunctionField) :
    Desingularization.Functorial.StableCharts.ofPolynomial S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField (X Coordinate.firstTorus) ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) h' := by
  exact coordinateRing_le_localized _ _ _ _ (X_mem_coordinateRing _ _ _ _)

theorem u_inv_mem_localizedRing (a : Fin D.numPatches) (h' : S.GroupFunctionField) :
    (Desingularization.Functorial.StableCharts.ofPolynomial S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField (X Coordinate.firstTorus))⁻¹ ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) h' := by
  exact coordinateRing_le_localized _ _ _ _ (inv_unit_variable_mem _)

private theorem blowupRingToField_chartParameter {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0)
    (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) (hb : toField hh b ≠ 0) :
    blowupRingToField hh 𝔞 b hb (S.normalizedChartParameter h 𝔞 b) = S.tCoordinate := by
  show localizedRingToField hh b hb (algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) (S.chartParameter h)) = _
  rw [localizedRingToField_algebraMap, toField_parameter]

theorem exists_T_pow_mem_span_n_generators (hF : D.AllPatchesStandardOrTrivial) (a : Fin D.numPatches) : ∃ n : ℕ, S.tCoordinate ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn (D.blowupChart a) (D.weightedFittingSet a) := by
  rcases hF a with hT | ⟨h, hh, φ, 𝔞, 𝔟, b, hb, n, jj, nf, hS⟩
  · obtain ⟨-, -, -, -, hW⟩ := hT
    refine ⟨0, ?_⟩
    rw [pow_zero, hW]
    exact Submodule.subset_span (Set.mem_singleton 1)
  · obtain ⟨-, -, -, -, -, hfit, -, -, -, -, -, -, hW⟩ := hS
    obtain ⟨-, hnf, -⟩ := hfit
    refine ⟨n, ?_⟩
    show S.tCoordinate ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn (D.blowupChart a) (D.weightedFittingSet a)
    rw [hW]
    refine Submodule.subset_span ⟨_, hnf, ?_⟩
    rw [map_pow, blowupRingToField_chartParameter]

theorem inv_T_mem_chartRing {a : Fin D.numPatches} (hT : D.IsTrivialPatch a) : S.tCoordinate⁻¹ ∈ D.patchRing a := by
  obtain ⟨h1, -⟩ := hT
  unfold PatchAtlas.patchRing
  rw [h1]
  exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inr rfl)))

variable (hρ : IsRepresentation S.ρ)

theorem inv_T_mem_localizedRing {a a' : Fin D.numPatches} (hT : D.IsTrivialPatch a') :
    (algebraMap S.AmbientFunctionField S.GroupFunctionField S.tCoordinate)⁻¹ ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a')) := by
  obtain ⟨h1, h2, -⟩ := hT
  have hp : S.coaction hρ (D.patchDenominator a') =
      (algebraMap S.AmbientFunctionField S.GroupFunctionField S.tCoordinate * Desingularization.Functorial.StableCharts.ofPolynomial S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField (X Coordinate.firstTorus)) ^ (D.denominatorExponent a' + 1) := by
    unfold PatchAtlas.patchDenominator
    rw [h1, h2, mul_one, map_pow, coaction_T]
  have hinv := inv_mem_localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a'))
  have ht := algebraMap_T_ne_zero S
  have hu := u_ne_zero S
  have he : (algebraMap S.AmbientFunctionField S.GroupFunctionField S.tCoordinate)⁻¹ =
      ((algebraMap S.AmbientFunctionField S.GroupFunctionField S.tCoordinate * Desingularization.Functorial.StableCharts.ofPolynomial S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField (X Coordinate.firstTorus)) ^ (D.denominatorExponent a' + 1))⁻¹ *
      ((algebraMap S.AmbientFunctionField S.GroupFunctionField S.tCoordinate) ^ D.denominatorExponent a' * (Desingularization.Functorial.StableCharts.ofPolynomial S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField (X Coordinate.firstTorus)) ^ (D.denominatorExponent a' + 1)) := by
    rw [mul_pow, pow_succ (algebraMap S.AmbientFunctionField S.GroupFunctionField S.tCoordinate)]
    field_simp
  rw [he, ← hp]
  exact mul_mem hinv (mul_mem (pow_mem (algebraMap_mem_of_mem_patchRing a _ (mem_patchRing_T a)) _) (pow_mem (u_mem_localizedRing a _) _))

theorem stable_n_generators_of_isTPatch_right (hF : D.AllPatchesStandardOrTrivial) {a a' : Fin D.numPatches} (hT : D.IsTrivialPatch a') :
    ∀ s ∈ D.weightedFittingSet a', IsCombinationOf (localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a'))) (D.weightedFittingSet a) (S.coaction hρ s) := by
  intro s hs
  have hT' := hT
  obtain ⟨-, -, -, -, hW⟩ := hT
  rw [hW] at hs
  rw [Set.mem_singleton_iff.mp hs, map_one]
  obtain ⟨n, hn⟩ := exists_T_pow_mem_span_n_generators hF a
  have hc := NormComparison.comb_mul_of_mem_spanIn
    (R := localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a')))
    (fun b hb => algebraMap_mem_of_mem_patchRing a _ hb) hn
    (pow_mem (inv_T_mem_localizedRing hρ (a := a) hT') n)
  rwa [map_pow, ← mul_pow, inv_mul_cancel₀ (algebraMap_T_ne_zero S), one_pow] at hc

theorem cover_n_generators_of_isTPatch_right (hD : D.IsAdmissible) {a a' : Fin D.numPatches} (hT : D.IsTrivialPatch a') (e : Fin (D.numWeightedFittingGenerators a)) :
    ∃ d : Fin (D.numWeightedFittingGenerators a') → S.GroupFunctionField,
      (∀ e', d e' ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a'))) ∧
      algebraMap S.AmbientFunctionField S.GroupFunctionField (D.weightedFittingGenerator a e) = ∑ e', d e' * S.coaction hρ (D.weightedFittingGenerator a' e') := by
  classical
  obtain ⟨-, -, -, -, hW⟩ := hT
  have hall : ∀ e', D.weightedFittingGenerator a' e' = 1 := fun e' => by
    have h := Set.mem_range_self (f := D.weightedFittingGenerator a') e'
    change _ ∈ D.weightedFittingSet a' at h
    rw [hW] at h
    exact Set.mem_singleton_iff.mp h
  obtain ⟨e₀, -⟩ : (1 : S.AmbientFunctionField) ∈ Set.range (D.weightedFittingGenerator a') := by
    change _ ∈ D.weightedFittingSet a'
    rw [hW]; exact Set.mem_singleton 1
  refine ⟨fun e' => if e' = e₀ then algebraMap S.AmbientFunctionField S.GroupFunctionField (D.weightedFittingGenerator a e) else 0,
    fun e' => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact algebraMap_mem_of_mem_patchRing a _ (hD.weightedFittingGenerator_mem a e)
    · exact zero_mem _
  · simp [hall]

theorem stable_n_generators_of_isTPatch_left (hD : D.IsAdmissible) {a a' : Fin D.numPatches} (hT : D.IsTrivialPatch a)
    (hα : ∀ z ∈ D.blowupChart a', S.coaction hρ z ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a'))) :
    ∀ s ∈ D.weightedFittingSet a', IsCombinationOf (localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a'))) (D.weightedFittingSet a) (S.coaction hρ s) := by
  intro s hs
  obtain ⟨-, -, -, -, hW⟩ := hT
  refine ⟨Unit, inferInstance, fun _ => 1, fun _ => S.coaction hρ s, fun _ => ?_, fun _ => ?_, ?_⟩
  · rw [hW]; exact Set.mem_singleton 1
  · obtain ⟨e', rfl⟩ := hs
    exact hα _ (hD.weightedFittingGenerator_mem a' e')
  · simp

theorem cover_n_generators_of_isTPatch_left (hF : D.AllPatchesStandardOrTrivial) {a a' : Fin D.numPatches} (hT : D.IsTrivialPatch a)
    (hα : ∀ z ∈ D.blowupChart a', S.coaction hρ z ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a'))) (e : Fin (D.numWeightedFittingGenerators a)) :
    ∃ d : Fin (D.numWeightedFittingGenerators a') → S.GroupFunctionField,
      (∀ e', d e' ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a'))) ∧
      algebraMap S.AmbientFunctionField S.GroupFunctionField (D.weightedFittingGenerator a e) = ∑ e', d e' * S.coaction hρ (D.weightedFittingGenerator a' e') := by
  have hT0 := hT
  obtain ⟨-, -, -, -, hW⟩ := hT
  have hone : D.weightedFittingGenerator a e = 1 := by
    have h := Set.mem_range_self (f := D.weightedFittingGenerator a) e
    change _ ∈ D.weightedFittingSet a at h
    rw [hW] at h
    exact Set.mem_singleton_iff.mp h
  obtain ⟨n, hn⟩ := exists_T_pow_mem_span_n_generators hF a'
  have hn' : S.tCoordinate ^ n ∈ Submodule.span (D.blowupChart a') (D.weightedFittingSet a') := hn
  obtain ⟨N, f, g, hfg⟩ := Submodule.mem_span_set'.mp hn'
  have htinv : (algebraMap S.AmbientFunctionField S.GroupFunctionField S.tCoordinate)⁻¹ ∈ (localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a'))) := by
    rw [← map_inv₀]
    exact algebraMap_mem_of_mem_patchRing a _ (le_blowupChart (D.patchRing a) (D.centerSet a) _ (inv_T_mem_chartRing hT0))
  have hwinv : (Desingularization.Functorial.StableCharts.ofPolynomial S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField (X Coordinate.firstTorus))⁻¹ ∈ (localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a'))) := u_inv_mem_localizedRing a _
  obtain ⟨d', hd', hsum⟩ := NormComparison.exists_reindex_sum (localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a'))) (D.weightedFittingGenerator a') (S.coaction hρ)
    (fun i => (g i : S.AmbientFunctionField)) (fun i => ((algebraMap S.AmbientFunctionField S.GroupFunctionField S.tCoordinate)⁻¹ * (Desingularization.Functorial.StableCharts.ofPolynomial S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField (X Coordinate.firstTorus))⁻¹) ^ n * S.coaction hρ (f i)) (fun i => (g i).2)
    (fun i => mul_mem (pow_mem (mul_mem htinv hwinv) n) (hα _ (f i).2))
  refine ⟨d', hd', ?_⟩
  rw [hone, map_one, ← hsum]
  have key : S.coaction hρ (S.tCoordinate ^ n) = ∑ i, S.coaction hρ (f i) * S.coaction hρ (g i) := by
    rw [← hfg, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
  rw [map_pow, coaction_T] at key
  simp_rw [mul_assoc, ← Finset.mul_sum, ← key, ← mul_pow]
  rw [show (algebraMap S.AmbientFunctionField S.GroupFunctionField S.tCoordinate)⁻¹ * (Desingularization.Functorial.StableCharts.ofPolynomial S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField (X Coordinate.firstTorus))⁻¹ * ((algebraMap S.AmbientFunctionField S.GroupFunctionField S.tCoordinate) * (Desingularization.Functorial.StableCharts.ofPolynomial S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField (X Coordinate.firstTorus))) = 1 by field_simp [algebraMap_T_ne_zero S, u_ne_zero S], one_pow]

end PatchAtlas

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
