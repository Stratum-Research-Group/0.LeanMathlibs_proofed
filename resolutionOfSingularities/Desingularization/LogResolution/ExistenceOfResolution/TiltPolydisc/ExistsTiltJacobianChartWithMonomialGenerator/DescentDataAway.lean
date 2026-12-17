import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.ChartMaps
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.ChartDataAway
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.DescentDataAway
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.algebraMap_mem_map_iff_of_away {S' S'' : Type u} [CommRing S'] [CommRing S''] [Algebra S' S''] (h : S')
    [IsLocalization.Away h S''] (z : Ideal S') [z.IsPrime] (hh : h ∉ z) (s : S') :
    algebraMap S' S'' s ∈ z.map (algebraMap S' S'') ↔ s ∈ z := by
  have hdisj : Disjoint ((Submonoid.powers h : Submonoid S') : Set S') (z : Set S') := by
    rw [Set.disjoint_left]
    rintro x ⟨k, rfl⟩ hx
    exact hh (‹z.IsPrime›.mem_of_pow_mem k hx)
  have hund :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers h) S'' ‹z.IsPrime› hdisj
  have key : s ∈ (z.map (algebraMap S' S'')).under S' ↔ s ∈ z := by rw [hund]
  exact key

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.exists_localizationAway_descentData (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field kb] [Field Kb]
    [Algebra kb Kb] (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (Tb : Finset Kb) (Rb : Subalgebra kb Kb)
    {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C')
    (Lb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C')) (A' : Subalgebra kb Kb) (σ' : S' →+* A') (z : Ideal S')
    (δ : Fin D.n → ℕ) (f₀ : Kb) (Del : S') (μ : Fin D.n → ℕ)
    (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltJacobianChart V D Tb Rb C' L Lb A' σ' z δ f₀ Del μ) (h : S') (hh : h ∉ z) :
    ∃ (S'' : Type u) (_ : CommRing S'') (_ : Algebra S' S'') (_ : IsLocalization.Away h S'') (C'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S'')
      (L'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C'') (Lb'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C'')) (A'' : Subalgebra kb Kb)
      (σ'' : S'' →+* A''),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.IsChartMap (algebraMap S' S'') C' C'' ∧ L''.Φ = (algebraMap S' S'').comp L.Φ ∧
      (∀ s' : S', ((σ'' (algebraMap S' S'' s') : A'') : Kb) = ((σ' s' : A') : Kb)) ∧
      (∀ s, algebraMap S' S'' s ∈ z.map (algebraMap S' S'') ↔ s ∈ z) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltJacobianChart V D Tb Rb C'' L'' Lb'' A'' σ'' (z.map (algebraMap S' S'')) δ f₀ (algebraMap S' S'' Del) μ := by
  obtain ⟨S'', hR, hA, hloc, C'', L'', Lb'', A'', σ'', hxs, hα, ht, hg, hΦ, hσ, hP⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartData_localizationAway (p := p) (Λ := Λ) (kb := kb) K Kb D Tb Rb S' C' L Lb A' σ' z δ f₀ hS.1 h hh
  have hzp : z.IsPrime := hS.1.1.2.2.2.2.2.2.2.2.1
  have hz := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.algebraMap_mem_map_iff_of_away (S'' := S'') h z hh
  exact ⟨S'', hR, hA, hloc, C'', L'', Lb'', A'', σ'', ⟨hxs, hα, ht, hg⟩, hΦ, hσ, hz,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.firstDescentCondition_localization V D Tb Rb C' L Lb A' σ' z δ f₀ Del μ hS (algebraMap S' S'') C'' L'' Lb'' A'' σ''
      _ ⟨hxs, hα, ht, hg⟩ hΦ hP hz⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.DescentDataAway
