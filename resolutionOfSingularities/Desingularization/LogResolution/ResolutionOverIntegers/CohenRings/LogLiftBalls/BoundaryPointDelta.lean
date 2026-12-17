import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.DimAddPDegreeOfFiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.DeltaAtBoundaryPoints
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing

theorem existsDeltaAtBoundaryPoints (p : ℕ) [Fact p.Prime] (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p] :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ExistsDeltaAtBoundaryPoints p Λ κ := by
  intro red m t KV _ _ _ j F V Tv r₀ hred hp hsc hwin R hR h1
  obtain ⟨e, s, φ, hB⟩ := hred
  obtain ⟨⟨W, ⟨J, -, rfl⟩, hVo⟩, -⟩ := hwin
  have hb := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB
  obtain ⟨A, hA, hRA, -⟩ := hVo.2 R hR
  obtain ⟨R0, hR0, -, -, -, -, -, -, hd⟩ := hVo.1 hR
  refine ⟨_, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.dimAddPDegreeEq_of_isChartPoint_over_closedPoint hB KV R ⟨A, hA, hRA⟩ fun c hc hu => ?_⟩
  have : IsLocalRing R := hb.loc_iff.1 (hb.spec_iff.1 hRA).1
  have hnu : ∀ c : Λ, algebraMap Λ KV c ∈ F.π R0 → algebraMap Λ R c ∈ maximalIdeal R :=
    fun c hc hu => h1 (by
      have hu' := (hb.isU_iff _).2 hu
      have hm : algebraMap Λ KV c ∈ pullback F.X F.π R := Submodule.subset_span ⟨R0, hR0, hd, hc⟩
      have := Submodule.smul_mem _ (⟨_, hu'.2.2⟩ : R) hm
      rwa [Subalgebra.smul_def, smul_eq_mul,
        show ((algebraMap Λ R c : R) : KV)⁻¹ * algebraMap Λ KV c = 1 from
          inv_mul_cancel₀ hu'.2.1] at this)
  have hle : maximalIdeal Λ ≤ (maximalIdeal R).comap (algebraMap Λ R) := by
    rw [hB.maxl, Ideal.span_le]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact hnu _ (by rw [map_natCast, ← hp]; exact F.pπ R0 hR0)
    · exact hnu _ (hsc R0 hR0 i)
  exact hle hc ((hb.isU_iff (algebraMap Λ R c)).1 hu)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
