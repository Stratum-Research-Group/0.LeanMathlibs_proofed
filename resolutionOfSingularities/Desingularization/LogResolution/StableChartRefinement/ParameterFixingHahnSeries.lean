import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.ParameterFixingAutomorphism
import Desingularization.LogResolution.StableChartRefinement.AlgEquivSymmMap
import Desingularization.LogResolution.StableChartRefinement.EmbeddingMapOfAlgEquiv
import Desingularization.LogResolution.StableChartRefinement.BaseFieldImage
import Desingularization.LogResolution.StableChartRefinement.HenselianRestrictedPowerSeries
import Desingularization.LogResolution.HahnFieldEmbeddings.LargeHahnField
import Desingularization.LogResolution.HahnFieldEmbeddings.LetterOfFamily
import Desingularization.LogResolution.StableChartRefinement.HenselizationInProductCharts
import Desingularization.LogResolution.StableChartRefinement.HenselizationSubalgebra
import Desingularization.LogResolution.ValuationCharts.Monomials
import Desingularization.LogResolution.ValuationCharts.NewtonIteration
import Desingularization.LogResolution.ValuationCharts.LocalUniformizationDescent
import Desingularization.LogResolution.ValuationCharts.TrivialValuationGauss
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

section
variable {k : Type u} {Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem range_append {N M : ℕ} (x : Fin N → Ω) (y : Fin M → Ω) : range (Fin.append x y) = range x ∪ range y := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · exact Or.inl ⟨i, by simp⟩
    · exact Or.inr ⟨j, by simp⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Fin.castAdd M i, by simp⟩
    · exact ⟨Fin.natAdd N i, by simp⟩

theorem adjoinTuple_adjoinTuple_eq_append (K₀ : IntermediateField k Ω) {j m : ℕ} (T : Fin j → Ω) (u : Fin m → Ω) :
    adjoinTuple (adjoinTuple K₀ T) u = adjoinTuple K₀ (Fin.append T u) := by
  simp only [adjoinTuple]
  rw [sup_assoc, ← IntermediateField.adjoin_union, range_append]
end

section
variable {k κ : Type u} [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] [Field κ] [Algebra k κ] [IsAlgClosed κ] {p : ℕ} [Fact p.Prime]
  [CharP k p] {κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)}
variable {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {j : ℕ} {T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ} {N n nA : ℕ}
  {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {FF : Fin n → AutomorphismFamily κg (adjoinTuple K₀ T) a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1} {X : ChartTower p (adjoinTuple K₀ T) a FF ℓA}

theorem exists_fixesParameterAndMatchesPoints_realHahnSeries (hLH : PointsExtendToHenselization k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hP1 : ExistsProductChart k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Y : PushedValuation X)
    (H : StandingHypotheses K₀ T a FF ℓA X Y) (hIso : AutomorphismPreservesGaussNorm Y) :
    ∀ t, ∃ Φ₁, FixesParameterAndMatchesPoints Y t Φ₁ := by
  have hLargeComplete := Desingularization.LogResolution.AdditiveWords.hahnFieldIsLargeComplete k κ p H.inf
  have : CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ) := hLargeComplete.2
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hw : Henselization.IsTrivialOn k (Desingularization.AbsorbingWords.RealHahnSeries κ) (normValuation _) := Desingularization.LogResolution.AdditiveWords.GaussExtension.isTrivialOn_of_isLargeHahnField hLargeComplete.1
  have hg1 := isGaussTuple_append_familyParams_fieldRange IsPresentedFunction.exists_tateExpansion Y H.ga
  have hKfin : IsSmall (adjoinTuple K₀ T) := X.isSmall
  have hPt := existsUniquePoint_of_isGaussTuple hP1 hLH Y H.preserves_center_lowers_corank hg1 H.ga
  have hSex : ∃ S : Subalgebra k (Desingularization.AbsorbingWords.RealHahnSeries κ), (S : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) = localHenselization κg (normValuation _) (centerSubalgebraSupAdjoin X.C₂ a) ∧
      ∀ f ∈ S, normValuation _ f = 1 → f⁻¹ ∈ S := by
    obtain ⟨C', hC'R, -, hG', -⟩ := hP1 (adjoinTuple K₀ T) X.C₂ N a H.ga
    obtain ⟨⟨S, hS, -, -, hinv⟩, -⟩ := HahnFieldRefinements.chartHenselizationClosed hw κg (adjoinTuple (adjoinTuple K₀ T) a) C' (hG' _ X.secondChart_isCenterOfFiniteType)
    exact ⟨S, by rw [hS, hC'R], hinv⟩
  have hCU : ∀ Qa : adjoinTuple (adjoinTuple K₀ T) a →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ,
      (∀ f : adjoinTuple K₀ T, Qa (IntermediateField.inclusion le_sup_left f) = imageOnBase Y f) →
      (∀ i, Qa ⟨a i, apply_mem_adjoinTuple i⟩ = a i) →
      IsGaussTuple (normValuation _) Qa.fieldRange.val (Fin.append Y.c ![Y.u]) (Fin.append 1 ![Y.ru]) := by
    intro Qa hQK hQa_a
    have hKQ : ThetaPush.baseFieldImage Y ≤ Y.Q.fieldRange := by
      rintro _ ⟨x, rfl⟩
      exact ⟨_, rfl⟩
    have h1 : IsGaussTuple (normValuation _) (ThetaPush.baseFieldImage Y).val (Fin.append a Y.c) (Fin.append 1 1) := by
      rw [append_one_one]
      exact isGaussTuple_mono hKQ hg1
    have hc : IsGaussTuple (normValuation _) (adjoinTuple (ThetaPush.baseFieldImage Y) a).val Y.c 1 := isGaussTuple_of_append h1
    have hu : IsGaussTuple (normValuation _) (adjoinTuple (adjoinTuple (ThetaPush.baseFieldImage Y) a) Y.c).val ![Y.u] ![Y.ru] := by
      rw [adjoinTuple_adjoinTuple_eq_append]
      exact ThetaPush.isGaussTuple_gaussVariable IsPresentedFunction.exists_tateExpansion Y
    have hcu := isGaussTuple_append hc hu
    refine isGaussTuple_mono ?_ hcu
    rintro _ ⟨x, rfl⟩
    refine forall_map_mem_of_mem_sup_adjoin (L₀ := adjoinTuple K₀ T) (s := range a) Qa (adjoinTuple (ThetaPush.baseFieldImage Y) a)
      (fun x hx => ?_) (fun x hx => ?_) x
    · rw [show (⟨x, _⟩ : adjoinTuple (adjoinTuple K₀ T) a) = IntermediateField.inclusion le_sup_left ⟨x, hx⟩ from rfl,
        hQK]
      exact (le_sup_left : ThetaPush.baseFieldImage Y ≤ adjoinTuple (ThetaPush.baseFieldImage Y) a) ⟨⟨x, hx⟩, rfl⟩
    · obtain ⟨i, rfl⟩ := hx
      rw [show (⟨a i, _⟩ : adjoinTuple (adjoinTuple K₀ T) a) = ⟨a i, apply_mem_adjoinTuple i⟩ from rfl, hQa_a]
      exact (le_sup_right : adjoin k _ ≤ adjoinTuple (ThetaPush.baseFieldImage Y) a) (subset_adjoin k _ ⟨i, rfl⟩)
  exact exists_fixesParameterAndMatchesPoints hLargeComplete.1 hLH hP1 Y H.preserves_center_lowers_corank hg1 H.ga hKfin hIso hPt hSex hCU
    (fun t S hS hSinv π hπ g₁ hg₁n hg₁a hg₁R => map_symm_toAlgEquiv_of_map_toAlgEquiv Y t S hS hSinv π hπ g₁ hg₁n hg₁a hg₁R)
    (fun t S hS hSinv π hπ Qa hQK hQa_a hQa σ₁ hσR g₁ hg₁ =>
      map_embedding_eq_of_toAlgEquiv_apply Y H.preserves_center_lowers_corank hg1 H.ga t S hS hSinv π hπ Qa hQK hQa_a hQa σ₁ hσR g₁ hg₁)

end
end Desingularization.LogResolution.PushedBall.PushedFamilies
