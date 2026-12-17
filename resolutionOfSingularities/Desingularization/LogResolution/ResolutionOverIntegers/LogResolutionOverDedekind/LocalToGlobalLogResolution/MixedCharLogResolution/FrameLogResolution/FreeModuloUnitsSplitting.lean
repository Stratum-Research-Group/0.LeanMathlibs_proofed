import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialUnit
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RegularityOfEtaleQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialFreeLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.KrullDimLocalizationQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.TranscendenceDegree
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientMonomialIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.FreeModuloUnitsSplitting
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit
universe u

theorem exists_sub_of_closure_eq_top {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
    (h : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (b : Fin r → ℤ) : ∃ q₁ ∈ Q, ∃ q₂ ∈ Q, b = q₁ - q₂ := by
  have hb : b ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := by rw [h]; trivial
  induction hb using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨x, hx, 0, Q.zero_mem, by simp⟩
  | zero => exact ⟨0, Q.zero_mem, 0, Q.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨c, hc, d, hd, rfl⟩ := hy
    exact ⟨a + c, Q.add_mem ha hc, b + d, Q.add_mem hb hd, by abel⟩
  | neg x _ hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact ⟨b, hb, a, ha, by abel⟩

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem exists_add_mem_of_isUnitIn_unitMonomial {R : Subalgebra k K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
    (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (h5 : ∀ E, IsMonoidIdeal Q E → ∀ q ∈ Q, unitMonomial e q ∈ monomialSpanOfSet R e E ↔ ∃ b ∈ Q, IsUnitIn R (unitMonomial e b) ∧ q + b ∈ E)
    (b : Fin r → ℤ) (hb : IsUnitIn R (unitMonomial e b)) : ∃ f ∈ Q, IsUnitIn R (unitMonomial e f) ∧ b + f ∈ Q := by
  obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := exists_sub_of_closure_eq_top hQ b
  have hEi : IsMonoidIdeal Q {x | x ∈ Q ∧ x - q₂ ∈ Q} := by
    refine ⟨fun x hx => hx.1, fun x hx y hy => ⟨Q.add_mem hx.1 hy, ?_⟩⟩
    have := Q.add_mem hx.2 hy
    rwa [show x + y - q₂ = x - q₂ + y by abel]
  have hmem : unitMonomial e q₁ ∈ monomialSpanOfSet R e {x | x ∈ Q ∧ x - q₂ ∈ Q} := by
    have : unitMonomial e q₁ = unitMonomial e (q₁ - q₂) * unitMonomial e q₂ := by rw [← unitMonomial_add, sub_add_cancel]
    rw [this]; exact mul_mem_spanIn _ hb.1 ⟨q₂, ⟨hq₂, by rw [sub_self]; exact Q.zero_mem⟩, rfl⟩
  obtain ⟨f, hfQ, hfU, hfE⟩ := (h5 _ hEi q₁ hq₁).1 hmem
  exact ⟨f, hfQ, hfU, by rw [show q₁ - q₂ + f = q₁ + f - q₂ by abel]; exact hfE.2⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.FreeModuloUnitsSplitting
