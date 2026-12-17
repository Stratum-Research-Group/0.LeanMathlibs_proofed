import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.LocalCovering
universe u

section

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.BlowupChartsLocallyCoveredOfGenerators : Prop :=
  ∀ (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] (𝔈 : Submodule A K) (IS : Ideal A)
    (mc : ℕ) (cc : Fin mc → K), Submodule.span A (Set.range cc) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) → (∀ i, IsUnit (cc i)) →
    ∀ (a b : ℕ) (cg : Fin a → K) (cg' : Fin b → K), Submodule.span A (Set.range cg) = 𝔈 →
      Submodule.span A (Set.range cg') = 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS → (∀ j j', IsUnit (cg j * cg' j')) →
      ∀ (i : Fin mc) (𝔮 : Ideal (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i))), 𝔮.IsPrime →
        ∃ (j : Fin a) (j' : Fin b) (t : K) (ht : t ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) (t' : K),
          (⟨t, ht⟩ : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) ∉ 𝔮 ∧ t ∈ nonZeroDivisors K ∧ t' ∈ nonZeroDivisors K ∧
          t' ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cg j * cg' j') ∧
          _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) t = _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cg j * cg' j')) t'

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.CenterLocallyPrincipalOverBlowupCharts : Prop :=
  ∀ (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] (𝔈 : Submodule A K) (IS : Ideal A)
    (mc : ℕ) (cc : Fin mc → K), Submodule.span A (Set.range cc) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) → (∀ i, IsUnit (cc i)) →
    ∀ (i : Fin mc) (R : Subalgebra A K), _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) ≤ R → ∀ (P : Ideal R) [P.IsPrime],
      ∃ t ∈ nonZeroDivisors (Localization.AtPrime P), IS.map (algebraMap A (Localization.AtPrime P)) = Ideal.span {t}

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.LocalCovering
