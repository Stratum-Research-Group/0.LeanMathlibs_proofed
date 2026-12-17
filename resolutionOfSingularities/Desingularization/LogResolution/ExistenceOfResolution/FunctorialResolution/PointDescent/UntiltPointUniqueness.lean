import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IsomorphismLocusExtension.IsomorphismLocusExtension
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.DescentConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.AffineIdealSheaves
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.UniquenessOfWindowIdeals
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.UntiltPointUniqueness
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.mem_support_span_singleton_iff {R : Type u} [CommRing R] (r : R) (x : Spec (CommRingCat.of R)) :
    x ∈ (_root_.Desingularization.Blowup.specIdealSheaf (Ideal.span {r})).support ↔ r ∈ (show PrimeSpectrum R from x).asIdeal := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.mem_support_specIdealSheaf_iff, Ideal.map_span, Set.image_singleton, Scheme.zeroLocus_span,
    ← Set.image_singleton, Spec_zeroLocus_eq_zeroLocus]
  exact (PrimeSpectrum.mem_zeroLocus _ _).trans Set.singleton_subset_iff

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.untiltPointsUnique (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.UntiltPointsUnique.{u} p := by
  intro s s' X X' ν hsep hπ hiso O _ _ _ Vp hAC hSF χ L γ hχ j hj l hl
  obtain ⟨U, hU, hisoU⟩ := hiso
  have hdist := hj.2
  haveI : IsDomain (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.isDomain Vp _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) hdist
  let g : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})) :=
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}))
  have hg : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j ≫ ν).base g ∈ (U : Set X.V) := by
    rw [hU]
    intro hmem
    have h2 : g ∈ ((X.π.comap ν).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j)).support := by
      rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap]
      exact hmem
    rw [← hπ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltPoint_eq, Scheme.IdealSheafData.comap_comp,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.comap_eq_specIdealSheaf_span X'.π χ hχ.2.2.2.2.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap, Ideal.map_span,
      Set.image_singleton, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.mem_support_span_singleton_iff] at h2
    have h4 : Ideal.Quotient.mk (Ideal.span {j (χ.C.equation p)}) (j (∏ i, χ.C.coord i ^ χ.C.α i)) = 0 := h2
    rw [Ideal.Quotient.eq_zero_iff_mem] at h4
    have h5 := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hdist).2.2.2.2.1 _).2 h4
    obtain ⟨τ₀, hτ, hne0, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltNorm_monomial Vp χ j hj
    rw [hτ] at h5
    exact hne0 (Vp.eq_zero _ h5)
  let W' : (Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}))).Opens := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j ≫ ν) ⁻¹ᵁ U
  have hd : Dense (W' : Set (Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})))) :=
    W'.isOpen.dense ⟨g, hg⟩
  haveI := hisoU
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IsomorphismLocusExtension.hom_ext_of_dense_of_isIso_restrict ν U (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) ν W' hd
    (fun y hy => by simpa only [W', Scheme.Hom.mem_preimage, Scheme.Hom.comp_apply] using hy) hl rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.UntiltPointUniqueness
