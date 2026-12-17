import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToroidalPairs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.AdjoinedCharts
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.le_of_mem_spec {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {A R' : Subalgebra Λ K}
    (h : R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) : (A : Set K) ⊆ R' := by
  obtain ⟨P0, -, rfl⟩ := h
  exact fun x hx => Algebra.subset_adjoin (Or.inl hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.adjoin_union_adjoin {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {A R' : Subalgebra Λ K}
    (M : Set K) (hAR : (A : Set K) ⊆ R') :
    Algebra.adjoin Λ ((R' : Set K) ∪ (Algebra.adjoin Λ ((A : Set K) ∪ M) : Set K)) =
      Algebra.adjoin Λ ((R' : Set K) ∪ M) := by
  apply le_antisymm
  · refine Algebra.adjoin_le (Set.union_subset (fun x hx => Algebra.subset_adjoin (Or.inl hx)) ?_)
    exact Algebra.adjoin_mono (Set.union_subset_union_left M hAR)
  · exact Algebra.adjoin_mono
      (Set.union_subset_union_right _ (fun x hx => Algebra.subset_adjoin (Or.inr hx)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.toric_chart_blowup_of_parts (p : ℕ) [Fact p.Prime] (hML : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.MonomialLift.{u} p) (hBA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.AdjoinToricChart.{u} p)
    (hCI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.ChartImage.{u} p) (hLC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.LocalizationOfChartAdjoin.{u} p) (hRF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.FreeToricChartRegular.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToricChartBlowup.{u} p := by
  intro R _ _ f K _ _ _ A r Q e α f' hT hC hf'A hrad R' hR' hα ε hεf s k hk hs hSat hFree P hP hPm
  obtain ⟨Q', hQt, hQQ, hαQ, hFQ, hadj⟩ :=
    hML R f K A Q e α f' hT hC hf'A hrad R' hR' hα ε hεf s k hk hs hSat hFree
  obtain ⟨-, ⟨T'⟩⟩ := hBA K A Q e α hT hC Q' hQt hQQ hαQ
  obtain ⟨P₁, hP₁, hNP, ⟨e₁⟩⟩ := hCI R K R' ε s k P hP hPm
  obtain ⟨P', hP', ⟨e₂⟩, hNU⟩ := hLC K A R' hR' (Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ((A : Set K) ∪ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.monomialSet e Q'))
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.chartGenerators R' ε s k) (fun x hx => Algebra.subset_adjoin (Or.inl hx))
    (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.adjoin_union_adjoin _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.le_of_mem_spec hR'), hadj]) P₁ hP₁ hNP
  have := hRF K _ Q' e α T' hFQ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt _ P') ⟨P', hP', rfl⟩ (hNU hα)
  exact IsRegularLocalRing.of_ringEquiv (e₁.trans e₂).symm

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.AdjoinedCharts
