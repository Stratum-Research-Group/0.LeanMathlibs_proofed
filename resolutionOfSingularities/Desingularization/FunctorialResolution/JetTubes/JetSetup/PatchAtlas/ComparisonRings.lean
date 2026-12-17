import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.IntegrallyClosedFittingSpans
import Desingularization.FunctorialResolution.JetTubes.SmoothCovers.ValuativeBounds
import Desingularization.FunctorialResolution.JetTubes.WeightComponents.MembershipTests
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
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

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.Functorial.StableCharts Desingularization.FunctorialResolution.JetTubes.CoefficientExtension MvPolynomial

noncomputable section

namespace NormComparison

variable {k P : Type u} [Field k] [CommRing P] [Algebra k P] {κ : Type u} [Field κ] [Algebra k κ]

theorem normSup_mono (y : P →ₐ[k] HahnRing κ) {G : Set P} {I : Ideal P} (hG : G ⊆ I) :
    setNorm y G ≤ setNorm y (I : Set P) := by
  have hbdd : BddAbove ((fun a => hahnNorm (y a)) '' (I : Set P)) :=
    ⟨1, by rintro _ ⟨a, -, rfl⟩; exact HahnNorm.hahnNorm_le_one _⟩
  rcases G.eq_empty_or_nonempty with h0 | hne
  · subst h0
    show sSup ((fun a => hahnNorm (y a)) '' (∅ : Set P)) ≤ _
    rw [Set.image_empty, Real.sSup_empty]
    exact Real.sSup_nonneg (by rintro _ ⟨a, -, rfl⟩; exact HahnNorm.hahnNorm_nonneg _)
  · exact csSup_le_csSup hbdd (hne.image _) (Set.image_mono hG)

end NormComparison

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

namespace PatchAtlas

variable (hρ : IsRepresentation S.ρ) (D : S.PatchAtlas)

abbrev comparisonRing (a a' : Fin D.numPatches) : Subalgebra k S.GroupFunctionField := localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a'))

def comparisonT (a a' : Fin D.numPatches) : comparisonRing hρ D a a' := ⟨algebraMap S.AmbientFunctionField S.GroupFunctionField S.tCoordinate, algebraMap_mem_of_mem_patchRing a _ (mem_patchRing_T a)⟩

def NGeneratorsNormCompatible (a a' : Fin D.numPatches) : Prop :=
  ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ y : comparisonRing hρ D a a' →ₐ[k] HahnRing κ,
    0 < hahnNorm (y (comparisonT hρ D a a')) → hahnNorm (y (comparisonT hρ D a a')) < 1 →
    (∀ s ∈ D.weightedFittingSet a', ∀ hs : S.coaction hρ s ∈ comparisonRing hρ D a a',
      hahnNorm (y ⟨_, hs⟩) ≤ setNorm y {x : comparisonRing hρ D a a' | ∃ s ∈ D.weightedFittingSet a, (x : S.GroupFunctionField) = algebraMap S.AmbientFunctionField S.GroupFunctionField s}) ∧
    (∀ s ∈ D.weightedFittingSet a, ∀ hs : algebraMap S.AmbientFunctionField S.GroupFunctionField s ∈ comparisonRing hρ D a a',
      hahnNorm (y ⟨_, hs⟩) ≤ setNorm y {x : comparisonRing hρ D a a' | ∃ s ∈ D.weightedFittingSet a', (x : S.GroupFunctionField) = S.coaction hρ s})

variable {hρ D}

theorem comparisonT_mem_nonZeroDivisors (a a' : Fin D.numPatches) : comparisonT hρ D a a' ∈ nonZeroDivisors (comparisonRing hρ D a a') :=
  mem_nonZeroDivisors_of_ne_zero (fun h0 => S.algebraMap_T_ne_zero (congrArg Subtype.val h0))

theorem stable_n_generators_of_compat (hNF : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k) (hIS : Desingularization.FunctorialResolution.Ingredients.IntegralClosureIdealSmoothBaseChange.{u}) (hDI : S.BlowupRingEmbeds) (hA0 : S.CoactionPreservesBaseAlgebra hρ)
    (hSA : S.CenterIdealCoactionStable hρ) (hD : D.IsAdmissible) (hF : D.AllPatchesStandardOrTrivial) {a a' : Fin D.numPatches} (hC : NGeneratorsNormCompatible hρ D a a') :
    ∀ s ∈ D.weightedFittingSet a', IsCombinationOf (comparisonRing hρ D a a') (D.weightedFittingSet a) (S.coaction hρ s) := by
  obtain ⟨h1, h2, h3⟩ := localizedGroupRing_noetherian_integrallyClosed_finiteType hNF hρ hA0 hD hF a a'
  haveI := h1; haveI := h2; haveI := h3
  have hT : ∀ y ∈ D.weightedFittingSet a, algebraMap S.AmbientFunctionField S.GroupFunctionField y ∈ comparisonRing hρ D a a' := by
    rintro _ ⟨e, rfl⟩; exact algebraMap_mem_of_mem_patchRing a _ (hD.weightedFittingGenerator_mem a e)
  set I : Ideal (comparisonRing hρ D a a') := Ideal.span {x : comparisonRing hρ D a a' | ∃ s ∈ D.weightedFittingSet a, (x : S.GroupFunctionField) = algebraMap S.AmbientFunctionField S.GroupFunctionField s}
  obtain ⟨n, hn⟩ := exists_T_pow_mem_span_n_generators hF a
  have hTn : comparisonT hρ D a a' ^ n ∈ I := by
    have hc := NormComparison.comb_mul_of_mem_spanIn (R := comparisonRing hρ D a a') (fun x hx => algebraMap_mem_of_mem_patchRing a _ hx) hn (one_mem _)
    rw [one_mul] at hc
    have hmem : algebraMap S.AmbientFunctionField S.GroupFunctionField (S.tCoordinate ^ n) ∈ comparisonRing hρ D a a' := algebraMap_mem_of_mem_patchRing a _ (pow_mem (mem_patchRing_T a) n)
    have e : comparisonT hρ D a a' ^ n = ⟨_, hmem⟩ := Subtype.ext (by simp [comparisonT, map_pow])
    rw [e]; exact (WeightComponents.comb_iff_mem_span hT hmem).1 hc
  have hicl : Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal I ≤ I := by
    intro x hx
    have hx' : x ∈ Desingularization.FunctorialResolution.Ingredients.integralClosureSet I := by rw [← Desingularization.FunctorialResolution.IntegralClosurePowers.coe_integralClosureIdeal]; exact hx
    rw [weightedFittingSpan_integrallyClosed_localizedGroupRing hIS hNF hDI hD hF a (coaction_normalizedBaseAlgebra_mem_groupRing_blowupChart hρ hA0 hD hF a _ (patchDenominator_mem_base hD a'))] at hx'
    exact hx'
  intro s hs
  have hsR := coaction_blowupChart_mem_localized_blowupChart hρ hA0 hSA hD hF a a' s (by obtain ⟨e, rfl⟩ := hs; exact hD.weightedFittingGenerator_mem a' e)
  refine (WeightComponents.comb_iff_mem_span hT hsR).2 ?_
  refine SmoothCovers.mem_of_valuative_bound (k := k) (comparisonT hρ D a a') I (comparisonT_mem_nonZeroDivisors a a') hTn hicl _ (fun κ _ _ hκ y h0 h1' => ?_)
  exact ((hC κ hκ y h0 h1').1 s hs hsR).trans (NormComparison.normSup_mono y Ideal.subset_span)

theorem cover_n_generators_of_compat (hNF : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k) (hDI : S.BlowupRingEmbeds) (hA0 : S.CoactionPreservesBaseAlgebra hρ) (hSA : S.CenterIdealCoactionStable hρ)
    (hSh : S.CoactionPreservesIntegrallyClosedSpans hρ) (hD : D.IsAdmissible) (hF : D.AllPatchesStandardOrTrivial) {a a' : Fin D.numPatches} (hC : NGeneratorsNormCompatible hρ D a a')
    (e : Fin (D.numWeightedFittingGenerators a)) :
    ∃ d : Fin (D.numWeightedFittingGenerators a') → S.GroupFunctionField, (∀ e', d e' ∈ comparisonRing hρ D a a') ∧
      algebraMap S.AmbientFunctionField S.GroupFunctionField (D.weightedFittingGenerator a e) = ∑ e', d e' * S.coaction hρ (D.weightedFittingGenerator a' e') := by
  obtain ⟨h1, h2, h3⟩ := localizedGroupRing_noetherian_integrallyClosed_finiteType hNF hρ hA0 hD hF a a'
  haveI := h1; haveI := h2; haveI := h3
  have hG : D.weightedFittingSet a' ⊆ D.blowupChart a' := by rintro _ ⟨e, rfl⟩; exact hD.weightedFittingGenerator_mem a' e
  have hα := coaction_blowupChart_mem_localized_blowupChart hρ hA0 hSA hD hF a a'
  set J : Ideal (comparisonRing hρ D a a') := Ideal.span {x : comparisonRing hρ D a a' | ∃ s ∈ D.weightedFittingSet a', (x : S.GroupFunctionField) = S.coaction hρ s}
  have hicl : Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal J ≤ J := by
    intro x hx
    have hx' : x ∈ Desingularization.FunctorialResolution.Ingredients.integralClosureSet J := by rw [← Desingularization.FunctorialResolution.IntegralClosurePowers.coe_integralClosureIdeal]; exact hx
    rw [hSh D hD hF a a' (D.weightedFittingSet a') hG (Set.finite_range _) (weightedFittingSpan_integrallyClosed_blowupChart hDI hD hF a')] at hx'
    exact hx'
  have key : ∀ x ∈ _root_.Desingularization.LogRegularModels.spanIn (D.blowupChart a') (D.weightedFittingSet a'), ∀ hx : S.coaction hρ x ∈ comparisonRing hρ D a a',
      (⟨S.coaction hρ x, hx⟩ : comparisonRing hρ D a a') ∈ J := by
    intro x hx hxR
    obtain ⟨N, f, g, hfg⟩ := Submodule.mem_span_set'.1 hx
    have e1 : (⟨S.coaction hρ x, hxR⟩ : comparisonRing hρ D a a') =
        ∑ i, (⟨S.coaction hρ (f i : S.AmbientFunctionField), hα _ (f i).2⟩ : comparisonRing hρ D a a') * ⟨S.coaction hρ (g i : S.AmbientFunctionField), hα _ (hG (g i).2)⟩ := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul]
      rw [← hfg, map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    rw [e1]
    exact sum_mem (fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨g i, (g i).2, rfl⟩))
  obtain ⟨n, hn⟩ := exists_T_pow_mem_span_n_generators hF a'
  have hTn : comparisonT hρ D a a' ^ n ∈ J := by
    have hαT := hα _ (pow_mem (mem_patchRing_T a') n)
    have e2 : comparisonT hρ D a a' ^ n = ⟨(Desingularization.Functorial.StableCharts.ofPolynomial S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField (X Coordinate.firstTorus))⁻¹ ^ n, pow_mem (u_inv_mem_localizedRing a _) n⟩ *
        ⟨S.coaction hρ (S.tCoordinate ^ n), hαT⟩ := by
      apply Subtype.ext
      simp only [comparisonT, SubmonoidClass.coe_pow, MulMemClass.coe_mul]
      rw [map_pow, S.coaction_T hρ, mul_pow, ← mul_assoc, ← mul_pow, ← mul_pow]
      have h2 := u_ne_zero S
      field_simp
    rw [e2]
    exact Ideal.mul_mem_left _ _ (key _ hn hαT)
  have hx : (⟨algebraMap S.AmbientFunctionField S.GroupFunctionField (D.weightedFittingGenerator a e), algebraMap_mem_of_mem_patchRing a _ (hD.weightedFittingGenerator_mem a e)⟩ : comparisonRing hρ D a a') ∈ J :=
    SmoothCovers.mem_of_valuative_bound (k := k) (comparisonT hρ D a a') J (comparisonT_mem_nonZeroDivisors a a') hTn hicl _ (fun κ _ _ hκ y h0 h1' =>
      ((hC κ hκ y h0 h1').2 _ ⟨e, rfl⟩ _).trans (NormComparison.normSup_mono y Ideal.subset_span))
  obtain ⟨N, c, g, hcg⟩ := Submodule.mem_span_set'.1 hx
  choose s hs hsg using fun i => (g i).2
  obtain ⟨d', hd', he⟩ := NormComparison.exists_reindex_sum (comparisonRing hρ D a a') (D.weightedFittingGenerator a') (S.coaction hρ) s (fun i => (c i : S.GroupFunctionField)) hs
    (fun i => (c i).2)
  refine ⟨d', hd', ?_⟩
  rw [← he]
  have e3 := congrArg Subtype.val hcg
  simp only [AddSubmonoidClass.coe_finsetSum, smul_eq_mul, MulMemClass.coe_mul] at e3
  rw [← e3]
  exact Finset.sum_congr rfl (fun i _ => by rw [hsg i])

end PatchAtlas

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
