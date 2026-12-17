import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.CompatibleFamilyLargeField
import Desingularization.SemistableReduction.StableCharts.SymmetricPointApplication
import Desingularization.SemistableReduction.StableCharts.EmbeddingAlgEquivAgreement
import Desingularization.SemistableReduction.StableCharts.ImageOfBase
import Desingularization.SemistableReduction.StableCharts.HenselianRestrictedPowerSeries
import Desingularization.SemistableReduction.EquivariantFamilies.LargeCompleteField
import Desingularization.SemistableReduction.EquivariantFamilies.AutomorphismAction
import Desingularization.SemistableReduction.StableCharts.ChartHenselizationClosed
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBaseAtlas
import Desingularization.SemistableReduction.AbhyankarInequality.HenselianValuationTheorems
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions.ShiftAction Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend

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

theorem adjoinTuple_adjoinTuple (K₀ : IntermediateField k Ω) {j m : ℕ} (T : Fin j → Ω) (u : Fin m → Ω) :
    adjoinTuple (adjoinTuple K₀ T) u = adjoinTuple K₀ (Fin.append T u) := by
  simp only [adjoinTuple]
  rw [sup_assoc, ← IntermediateField.adjoin_union, range_append]
end

section
variable {k κ : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field κ] [Algebra k κ] [IsAlgClosed κ] {p : ℕ} [Fact p.Prime]
  [CharP k p]
variable {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {j : ℕ} {T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ} {N n nA : ℕ}
  {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {FF : Fin n → IsometricFamily (adjoinTuple K₀ T) a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1} {X : ChartTowerData p (adjoinTuple K₀ T) a FF ℓA}

theorem exists_isCompatibleFamily_realHahnSeries (hLH : PointsExtendToHenselization k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hP1 : ExistsProductChart k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Y : PushedEmbedding X)
    (H : StandingHypotheses K₀ T a FF ℓA X Y) (hIso : IsIsometricOnAdjoin Y) :
    ∀ t, ∃ Φ₁, IsCompatibleFamily Y t Φ₁ := by
  have hLargeComplete := Desingularization.SemistableReduction.EquivariantActions.largeAndComplete k κ p H.inf
  have : CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ) := hLargeComplete.2
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hw : ImmediateExtensions.IsTrivialOnBase k (Desingularization.AbsorbingWords.RealHahnSeries κ) (normValuation _) := Desingularization.SemistableReduction.EquivariantActions.ActionExtension.isTrivialOnBase_of_largeField hLargeComplete.1
  have hHenselImmediateIdempotent : ImmediateExtensions.HenselizationIsImmediateIdempotent k (Desingularization.AbsorbingWords.RealHahnSeries κ) (normValuation _) := ImmediateExtensions.HenselizationPropositions.henselizationIsImmediateIdempotent hw
  have hg1 := isGaussTuple_append_extraVariables_fieldRange henselianFunctionsAreRestrictedPowerSeries Y H.ga
  have hKfin : Algebra.trdeg k (adjoinTuple K₀ T) < Cardinal.aleph0 := by
    have := H.ess
    exact trdeg_sup_adjoin_range_finite K₀ (trdeg_lt_aleph0 k K₀) T
  have hPt := existsUniquePoint_of_isGaussTuple hP1 hLH Y H.preserves_center_lowers_corank hg1 H.ga
  have hSex : ∃ S : Subalgebra k (Desingularization.AbsorbingWords.RealHahnSeries κ), (S : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) = localHenselization (normValuation _) (productChartRing X.C₂ a) ∧
      ∀ f ∈ S, normValuation _ f = 1 → f⁻¹ ∈ S := by
    obtain ⟨C', hC'R, -⟩ := hP1 (adjoinTuple K₀ T) X.C₂ N a H.ga
    obtain ⟨⟨S, hS, -, -, hinv⟩, -⟩ :=
      chartHenselizationClosed_of_chartsIntegrallyClosed hw (Charts.TrivialOnBase.chartsIntegrallyClosed_of_perfectField (normValuation _) hw) (adjoinTuple (adjoinTuple K₀ T) a) C'
    exact ⟨S, by rw [hS, hC'R], hinv⟩
  have hCU : ∀ Qa : adjoinTuple (adjoinTuple K₀ T) a →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ,
      (∀ f : adjoinTuple K₀ T, Qa (IntermediateField.inclusion le_sup_left f) = restrictQ Y f) →
      (∀ i, Qa ⟨a i, mem_adjoinTuple i⟩ = a i) →
      IsGaussTuple (normValuation _) Qa.fieldRange.val (Fin.append Y.c ![Y.u]) (Fin.append 1 ![Y.ru]) := by
    intro Qa hQK hQa_a
    have hKQ : ThetaPushExtension.imageOfBase Y ≤ Y.Q.fieldRange := by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩
    have h1 : IsGaussTuple (normValuation _) (ThetaPushExtension.imageOfBase Y).val (Fin.append a Y.c) (Fin.append 1 1) := by
      rw [append_one_one]; exact isGaussTuple_of_le hKQ hg1
    have hc : IsGaussTuple (normValuation _) (adjoinTuple (ThetaPushExtension.imageOfBase Y) a).val Y.c 1 := isGaussTuple_sup_adjoin_of_append h1
    have hu : IsGaussTuple (normValuation _) (adjoinTuple (adjoinTuple (ThetaPushExtension.imageOfBase Y) a) Y.c).val ![Y.u] ![Y.ru] := by
      rw [adjoinTuple_adjoinTuple]; exact ThetaPushExtension.isGaussTuple_parameter henselianFunctionsAreRestrictedPowerSeries Y
    have hcu := isGaussTuple_append hc hu
    refine isGaussTuple_of_le ?_ hcu
    rintro _ ⟨x, rfl⟩
    refine map_mem_of_forall_mem_sup_adjoin (L₀ := adjoinTuple K₀ T) (s := range a) Qa (adjoinTuple (ThetaPushExtension.imageOfBase Y) a)
      (fun x hx => ?_) (fun x hx => ?_) x
    · rw [show (⟨x, _⟩ : adjoinTuple (adjoinTuple K₀ T) a) = IntermediateField.inclusion le_sup_left ⟨x, hx⟩ from rfl, hQK]
      exact (le_sup_left : ThetaPushExtension.imageOfBase Y ≤ adjoinTuple (ThetaPushExtension.imageOfBase Y) a) ⟨⟨x, hx⟩, rfl⟩
    · obtain ⟨i, rfl⟩ := hx
      rw [show (⟨a i, _⟩ : adjoinTuple (adjoinTuple K₀ T) a) = ⟨a i, mem_adjoinTuple i⟩ from rfl, hQa_a]
      exact (le_sup_right : adjoin k _ ≤ adjoinTuple (ThetaPushExtension.imageOfBase Y) a) (subset_adjoin k _ ⟨i, rfl⟩)
  exact exists_isCompatibleFamily_of_largeField hLargeComplete.1 hLH hP1 hHenselImmediateIdempotent Y H.preserves_center_lowers_corank hg1 H.ga hKfin hIso hPt hSex hCU
    (fun t S hS hSinv π hπ g₁ hg₁n hg₁a hg₁R => apply_point_symm_eq_of_apply_point_eq Y t S hS hSinv π hπ g₁ hg₁n hg₁a hg₁R)
    (fun t S hS hSinv π hπ Qa hQK hQa_a hQa σ₁ hσR g₁ hg₁ =>
      apply_embedding_eq_of_toAlgEquiv_apply_eq Y H.preserves_center_lowers_corank hg1 H.ga t S hS hSinv π hπ Qa hQK hQa_a hQa σ₁ hσR g₁ hg₁)

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward
