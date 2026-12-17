import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.TiltChartHypotheses
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

namespace AdjoinInverseFinite

variable {kb Kb : Type u} [Field kb] [Field Kb] [Algebra kb Kb]

theorem fg_adjoinInverse {A : Subalgebra kb Kb} (hA : A.FG) (h : Kb) : (adjoinInverse A h).FG := by
  classical
  obtain ⟨t, ht⟩ := hA
  refine ⟨insert h⁻¹ t, ?_⟩
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    intro x hx
    rw [Finset.coe_insert] at hx
    rcases hx with rfl | hx
    · exact Algebra.subset_adjoin (Or.inr rfl)
    · apply Algebra.subset_adjoin
      left
      rw [← ht]
      exact Algebra.subset_adjoin hx
  · unfold adjoinInverse
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | hx)
    · have : x ∈ Algebra.adjoin kb (↑t : Set Kb) := by rw [ht]; exact hx
      exact Algebra.adjoin_mono (by rw [Finset.coe_insert]; exact Set.subset_insert _ _) this
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      apply Algebra.subset_adjoin
      rw [Finset.coe_insert]
      exact Set.mem_insert _ _

theorem le_adjoinInverse (A : Subalgebra kb Kb) (h : Kb) : A ≤ adjoinInverse A h :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

end AdjoinInverseFinite

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem tiltAffineRing_fg_and_exists_eq_div {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
    {KV : Type u} [Field KV] [Algebra Λ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l} {TD : TiltProductData Vp Λ kb red KV t l FV}
    {ek : IsSurjectiveReductionWithKernel p red t} (CD : TiltChart TD ek) :
    CD.D.Rb.FG ∧ ∀ x : TD.Kb, ∃ a ∈ CD.D.Rb, ∃ b ∈ CD.D.Rb, b ≠ 0 ∧ x = a / b := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hAAb, -⟩ := TD.clauses
  have hle : TD.AAb ≤ CD.D.Rb := by rw [CD.hRb]; exact AdjoinInverseFinite.le_adjoinInverse _ _
  refine ⟨?_, ?_⟩
  · rw [CD.hRb]
    exact AdjoinInverseFinite.fg_adjoinInverse hAAb.1 _
  · intro x
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hAAb.2.1 x
    exact ⟨a, hle ha, b, hle hb, hb0, rfl⟩

theorem tiltChartIsFGWithFractionField (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] :
    TiltChartIsFGWithFractionField Vp Λ kb := fun _ _ _ _ _ _ _ _ _ _ CD _ _ => tiltAffineRing_fg_and_exists_eq_div CD

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure
