import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.LogBlowupLocalToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.DominationComapBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LocalizationAtUnits
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LogBlowupToricForm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem pullback_eq_spanIn_of_boundaryIdeal_eq {j : ℕ} (F : EquivariantBoundaryVariety k K j) {A : Subalgebra k K} (hAX : spec A ⊆ F.X) {m : K}
    (hm : ∀ R ∈ spec A, F.π R = spanIn R {m}) : ∀ R ∈ spec A, pullback F.X F.π R = spanIn R {m} := by
  intro R hR
  have hRX := hAX hR
  obtain ⟨P, hP, hRP⟩ := hR
  have : IsLocalRing R := hRP ▸ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitMonomial.isLocalRing_localizationAt hP
  obtain ⟨O, hO, hOR⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.exists_valuation_subalgebra_dominates (R := R)
  have hset : {f | ∃ R'' ∈ F.X, Dominates R R'' ∧ f ∈ F.π R''} = F.π R := by
    ext f
    constructor
    · rintro ⟨R'', hR'', hd, hf⟩
      rwa [F.var.2 R'' hR'' R hRX O hO (dominates_trans hOR hd) hOR] at hf
    · intro hf
      exact ⟨R, hRX, ⟨le_rfl, fun _ h => h⟩, hf⟩
  unfold pullback
  rw [hset, hm R ⟨P, hP, hRP⟩, spanIn_spanIn_of_le le_rfl]

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LogBlowupToricForm
