import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GenericTorsorPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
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
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Submodule
universe u
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorConstructionData Λ p e t} (X : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.GenericTorsorPoint D) {f : D.Hp.K} (hf : f ∈ X.ξ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.mem_generatorIdeal_iff (b : X.ξ) : b ∈ principalIdeal X f hf ↔ (b : D.Hp.K) ∈ spanIn X.ξ {f} := by
  unfold principalIdeal spanIn
  rw [Ideal.mem_span_singleton', SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, rfl⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, Subtype.ext ha⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.point_le_localization : X.ξ ≤ localizationAtForm X f hf := le_localizationAt _ _

variable {X hf}
variable (hP : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.principalIdeal X f hf).IsPrime)
include hP

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.localization_isLocal : IsLocalSubalgebra (localizationAtForm X f hf) := NormalAffineChart.isLocalSubalgebra_localizationAt hP

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.exists_eq_div_of_mem_localization : ∀ z ∈ localizationAtForm X f hf, ∃ a ∈ X.ξ, ∃ b ∈ X.ξ, b ∉ spanIn X.ξ {f} ∧ z = a / b := by
  intro z hz
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt hP).1 hz
  refine ⟨a, a.2, b, b.2, ?_, rfl⟩
  intro h
  exact hb ((mem_generatorIdeal_iff X hf b).2 h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.generator_not_isUnitIn_localization : ¬ IsUnitIn (localizationAtForm X f hf) f :=
  (NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hP ⟨f, hf⟩).1 (Ideal.subset_span rfl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.nonUnits_localization_eq_spanIn : nonUnitsIn (localizationAtForm X f hf) = spanIn (localizationAtForm X f hf) {f} := by
  ext z
  constructor
  · rintro ⟨hz, hnu⟩
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt hP).1 hz
    have ha : a ∈ principalIdeal X f hf := by
      by_contra ha
      exact hnu (NormalAffineChart.isUnitIn_localizationAt_div hP ha hb)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 ha
    refine Submodule.mem_span_singleton.2 ⟨⟨(c : D.Hp.K) / b, (mem_localizationAt hP).2 ⟨c, b, hb, rfl⟩⟩, ?_⟩
    show ((c : D.Hp.K) / b) * f = a / b
    rw [← hc]
    push_cast
    ring
  · intro hz
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have hfm : f ∈ localizationAtForm X f hf := point_le_localization X hf hf
    refine ⟨mul_mem r.2 hfm, fun hu => generator_not_isUnitIn_localization hP ?_⟩
    have hu' : IsUnitIn (localizationAtForm X f hf) (f * r) := by
      have hcomm : (r • f : D.Hp.K) = f * r := by
        show (r : D.Hp.K) * f = f * r
        ring
      rw [← hcomm]
      exact hu
    exact NormalAffineChart.IsUnitIn.of_mul_left hu' hfm r.2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension
