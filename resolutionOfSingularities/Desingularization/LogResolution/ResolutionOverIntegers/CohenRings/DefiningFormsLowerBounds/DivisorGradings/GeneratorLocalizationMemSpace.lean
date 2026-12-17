import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GenericTorsorPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GeneratorLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayCharts
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.GeneratorLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalizationAtGenerator end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalizationAtGenerator
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalizationAtGenerator
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Submodule
universe u
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorConstructionData Λ p e t} {X : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.GenericTorsorPoint D} {f : D.Hp.K} {hf : f ∈ X.ξ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.exists_chart_localization_mem_spec (hP : (principalIdeal X f hf).IsPrime) : ∃ Cc : Subalgebra Λ D.Hp.K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart Cc ∧ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec Cc ⊆ D.Hp.F.X ∧ X.ξ ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec Cc ∧
    localizationAtForm X f hf ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec Cc := by
  obtain ⟨⟨s, -, -, hs, hX⟩, -⟩ := D.Hp.F.var
  have hξ := X.ξmem
  rw [hX, Set.mem_iUnion₂] at hξ
  obtain ⟨Cc, hC, hξC⟩ := hξ
  refine ⟨Cc, hs Cc hC, fun R hR => ?_, hξC, NormalAffineChart.mem_spec_trans hξC ⟨_, hP, rfl⟩⟩
  rw [hX, Set.mem_iUnion₂]
  exact ⟨Cc, hC, hR⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.localization_mem_space (hP : (principalIdeal X f hf).IsPrime) : localizationAtForm X f hf ∈ D.Hp.F.X := by
  obtain ⟨Cc, -, hBX, -, hηB⟩ := exists_chart_localization_mem_spec hP
  exact hBX hηB

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.one_mem_boundaryIdeal_localization (hP : (principalIdeal X f hf).IsPrime) : (1 : D.Hp.K) ∈ D.Hp.F.π (localizationAtForm X f hf) := by
  obtain ⟨Cc, hB, hBX, hξB, hηB⟩ := exists_chart_localization_mem_spec hP
  obtain ⟨S, -, -, -, hS⟩ := D.Hp.F.idl Cc hB hBX
  have h1 := X.ξoff
  rw [hS _ hξB] at h1
  rw [hS _ hηB]
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.spanIn_mono (point_le_localization X hf) S h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.localization_mem_of_isNoetherianRing [IsNoetherianRing Λ] (hP : (principalIdeal X f hf).IsPrime) : localizationAtForm X f hf ∈ D.blowupSpace := by
  obtain ⟨Cc, hB, hBX, -, hηB⟩ := exists_chart_localization_mem_spec hP
  obtain ⟨S, -, hSB, -, hS⟩ := D.q.1 Cc hB hBX
  set η := localizationAtForm X f hf with hηdef
  have hBη : Cc ≤ η := NormalAffineChart.le_of_mem_spec hηB
  have hJ : D.JJ η = spanIn η S := hS _ hηB
  have hJsub : D.JJ η ⊆ η := by
    rw [hJ]
    exact LocalizationAtGenerator.spanIn_subset (fun y hy => hBη (hSB hy))
  have hmem := localization_mem_space hP
  have h1J : (1 : D.Hp.K) ∈ D.JJ η := by
    have h1 : (1 : D.Hp.K) ∈ pullback D.Hp.F.X D.Hp.F.π η :=
      Submodule.subset_span ⟨η, hmem, NormalAffineChart.dominates_refl η, one_mem_boundaryIdeal_localization hP⟩
    obtain ⟨-, n, hn⟩ := D.q.2.2 η hmem h1
    rw [one_pow, hJ] at hn
    rw [hJ]
    unfold spanIn at hn ⊢
    rwa [Submodule.span_eq] at hn
  have hN : IsNormal η := (NormalAffineChart.isLocalSubalgebra_and_isNormal_of_isChartPoint ⟨Cc, hB, hηB⟩).2.1
  have hadj : Algebra.adjoin Λ ((η : Set D.Hp.K) ∪ (fun g => g / 1) '' D.JJ η) = η := by
    refine le_antisymm (Algebra.adjoin_le (Set.union_subset le_rfl ?_))
      (fun x hx => Algebra.subset_adjoin (Or.inl hx))
    rintro _ ⟨g, hg, rfl⟩
    show g / 1 ∈ η
    rw [div_one]
    exact hJsub hg
  have hnorm : normalization η = η := by
    refine le_antisymm (Algebra.adjoin_le (fun x hx => hN x hx))
      (fun x hx => Algebra.subset_adjoin ?_)
    exact isIntegral_algebraMap (R := η) (A := D.Hp.K) (x := ⟨x, hx⟩)
  refine ⟨η, hmem, 1, h1J, one_ne_zero, _, rfl, ?_, NormalAffineChart.dominates_refl η⟩
  rw [hadj, hnorm]
  exact NormalAffineChart.self_mem_spec (localization_isLocal hP)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension
