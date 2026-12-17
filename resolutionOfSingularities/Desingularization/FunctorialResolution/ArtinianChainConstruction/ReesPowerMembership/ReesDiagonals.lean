import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.TorusGradedCharts
import Desingularization.FunctorialResolution.NormalizedChartCompatibility.LaurentEmbedding
import Desingularization.FunctorialResolution.NormalizedChartCompatibility.WeightedFittingIdeals
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.ReesDiagonals
universe u

section

open AddMonoidAlgebra

noncomputable section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K)

section

variable {c c' : K} (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1))

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.laurent_el_mul_el : _root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.toLaurent Q (Q.generator hc * Q.generator hc') = single (1, 1) (c * c') := by
  rw [map_mul, _root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.toLaurent_elem, _root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.toLaurent_elem, single_mul_single]
  rfl

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.isUnit_laurent_el_mul_el (hu : IsUnit (c * c')) : IsUnit (_root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.toLaurent Q (Q.generator hc * Q.generator hc')) := by
  rw [_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.laurent_el_mul_el]
  exact _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.isUnit_single_of_isUnit _ hu

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.chartToLaurent (hu : IsUnit (c * c')) : Q.Chart hc hc' →+* AddMonoidAlgebra K (ℤ × ℤ) :=
  IsLocalization.Away.lift (Q.generator hc * Q.generator hc') (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.isUnit_laurent_el_mul_el Q hc hc' hu)

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.chartToLaurent_algebraMap (hu : IsUnit (c * c')) (s : Q.bigradedAlgebra) :
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.chartToLaurent Q hc hc' hu (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') s) = _root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.toLaurent Q s :=
  IsLocalization.lift_eq (M := Submonoid.powers (Q.generator hc * Q.generator hc')) (S := Q.Chart hc hc') _ s

variable {b b' : K} (hb : b ∈ Q.piece (0 + 1, 0)) (hb' : b' ∈ Q.piece (0, 0 + 1))

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.doubleChartToLaurent (hu : IsUnit (c * c')) (hub : IsUnit (b * b')) : _root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.ChartOverlap Q hc hc' hb hb' →+* AddMonoidAlgebra K (ℤ × ℤ) :=
  IsLocalization.Away.lift (g := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.chartToLaurent Q hb hb' hub) (algebraMap Q.bigradedAlgebra (Q.Chart hb hb') (Q.generator hc * Q.generator hc'))
    (by rw [_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.chartToLaurent_algebraMap]; exact _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.isUnit_laurent_el_mul_el Q hc hc' hu)

end

end

section

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesDiagonalMemIffIntegralOver : Prop :=
  ∀ (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (𝔈 : Submodule A K) (IS : Ideal A),
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS → ∀ (k : ℕ) (x : K), x ∈ Q.piece (k, k) ↔ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule ((𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) ^ k) x

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesDiagonalDivMemBlowupChart : Prop :=
  ∀ (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (𝔈 : Submodule A K) (IS : Ideal A),
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS → ∀ (mc : ℕ) (cc : Fin mc → K), Submodule.span A (Set.range cc) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) →
      ∀ (f : K) (n : ℕ) (x : K), x ∈ Q.piece (n, n) → x * Ring.inverse f ^ n ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc f

end

end

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.ReesDiagonals
