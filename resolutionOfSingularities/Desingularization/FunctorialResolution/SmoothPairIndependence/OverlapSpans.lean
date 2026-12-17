import Desingularization.FunctorialResolution.SmoothPairIndependence.OverlapLocalization
import Desingularization.FunctorialResolution.SmoothPairIndependence.IntegrallyClosedSpans
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.SmoothPairIndependence

open Desingularization.FunctorialResolution Desingularization.FunctorialResolution.FormalTubes
open scoped nonZeroDivisors

noncomputable section

theorem fg_and_isNoetherian_refinedChart {k A K : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
    [IsLocalization (nonZeroDivisors A) K] [PerfectField k] [Algebra.FiniteType k A] [IsReduced A]
    (C : ChartChain A K) (i : Fin C.numFirstCharts) (l : Fin (C.numSecondCharts i)) :
    (C.secondChart i l).FG ∧ IsNoetherianRing (C.secondChart i l) := by
  have hA : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hbase : (Algebra.adjoin A ((C.firstChart i : Set K) ∪
      (fun n => n * Ring.inverse (C.secondGenerator i l)) '' Set.range (C.secondGenerator i))).FG :=
    adjoin_union_finite_fg _ (fg_and_isNoetherian_chart (k := k) C i).1 _ ((Set.finite_range _).image _)
  have hfg : (C.secondChart i l).FG :=
    ChainConstruction.integralClosure_fg k A K inferInstance inferInstance _ hbase
  exact ⟨hfg, isNoetherianRing_of_fg hfg⟩

theorem overlap_spans_agree : OverlapNormality.{u} := by
  intro k _ _ A _ _ _ _ 𝔞 IS ea eb _ _ C hC hG B _ _ _ _ P i l i' l' hnn
  have H := overlap_is_localization k A 𝔞 IS ea eb C hC B P i l i' l' hnn
  dsimp only at H ⊢
  obtain ⟨h1, h2, h3, h4, ⟨u₁, hu₁, w₁, -, e₁, hD₁⟩, ⟨u₂, hu₂, w₂, -, e₂, hD₂⟩, -⟩ := H
  have hJG : ∀ i l, Set.range (C.thirdGenerator i l) ⊆ (C.secondChart i l : Set (FractionRing A)) := by
    rintro i l _ ⟨l'', rfl⟩
    exact (hC.2.2.2.1 i l l'').1
  have hNoeth : ∀ i l, IsNoetherianRing (C.secondChart i l) := fun i l =>
    (fg_and_isNoetherian_refinedChart (k := k) C i l).2
  refine ⟨h1, h2, h3, h4, ?_, ?_⟩
  · letI : Algebra A B := (P.1 : A →+* B).toAlgebra
    haveI : Algebra.Smooth A B := P.3
    exact span_integrallyClosed_pullback_of_adjoin_inverse P.φ₁ P.12 (C.secondChart i l) (hNoeth i l) _
      (hJG i l) (hG ⟨i, l⟩) _ hu₁ e₁ hD₁
  · letI : Algebra A B := (P.2 : A →+* B).toAlgebra
    haveI : Algebra.Smooth A B := P.4
    exact span_integrallyClosed_pullback_of_adjoin_inverse P.φ₂ P.13 (C.secondChart i' l') (hNoeth i' l') _
      (hJG i' l') (hG ⟨i', l'⟩) _ hu₂ e₂ hD₂

end

end Desingularization.FunctorialResolution.SmoothPairIndependence
