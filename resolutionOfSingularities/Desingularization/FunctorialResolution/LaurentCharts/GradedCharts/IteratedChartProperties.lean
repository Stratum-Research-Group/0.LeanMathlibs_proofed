import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividingPowers
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.FiniteGeneration
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.GradedSubalgebras
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.RegularityAwayFromMonomial
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.SquareRootClosedness
namespace Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IteratedChartProperties
universe u

section

open AddMonoidAlgebra

def _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IteratedNormalizedBlowupChartGradedAndContainsWeightTwoMonomials : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (r : ℕ) (O : Subalgebra k K) (l : Fin r → K),
    (∀ D, l D ≠ 0) → ∀ (Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cn : K) (nn : Fin r → ℤ) (GJ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cJ : K) (nJ : Fin r → ℤ),
    (∀ g ∈ Gn, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous g) → (∀ g ∈ GJ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous g) →
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ ∧
      ∀ D, (l D)⁻¹ ≠ 0 ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (l D)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ ∧
        AddMonoidAlgebra.single (-(2 • Pi.single D 1)) ((l D)⁻¹)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ ∧
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.forall_iteratedNormalizedBlowupChart_graded_and_contains_weightTwoMonomials : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IteratedNormalizedBlowupChartGradedAndContainsWeightTwoMonomials.{u} := fun _ _ _ _ _ _ O l hl Gn cn nn GJ cJ nJ hGn hGJ =>
  ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.iteratedNormalizedBlowupChart_isGradedSubalgebra O l Gn cn nn GJ cJ nJ hGn hGJ, _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedLaurentChart_le_iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ,
    _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomials_mem_iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ hl⟩

def _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IteratedNormalizedBlowupChartFiniteType : Prop :=
  ∀ (k K : Type u) [Field k] [PerfectField k] [Field K] [Algebra k K] (r : ℕ) (O : Subalgebra k K) (l : Fin r → K),
    O.FG → _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsFractionSubalgebra O → ∀ (Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)), Gn.Finite → ∀ (cn : K) (nn : Fin r → ℤ) (GJ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)), GJ.Finite →
    ∀ (cJ : K) (nJ : Fin r → ℤ),
    Algebra.FiniteType k (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) ∧ IsNoetherianRing (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.forall_iteratedNormalizedBlowupChart_finiteType : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IteratedNormalizedBlowupChartFiniteType.{u} := fun _ _ _ _ _ _ _ O l hO hOF Gn hGn cn nn GJ hGJ cJ nJ =>
  _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.iteratedNormalizedBlowupChart_finiteType O l hO hOF Gn hGn cn nn GJ hGJ cJ nJ

def _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IteratedNormalizedBlowupChartAwayFromMonomialEqAndRoot : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (r : ℕ) (O : Subalgebra k K) (l : Fin r → K),
    (∀ D, l D ≠ 0) → ∀ (Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cn : K) (nn : Fin r → ℤ) (GJ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cJ : K) (nJ : Fin r → ℤ)
    (cπ : K) (nπ : Fin r → ℤ) (cπ' : K) (nπ' : Fin r → ℤ), cπ ≠ 0 → cπ' ≠ 0 →
    (single nπ' cπ' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l → _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsSquareRootClosedAwayFromMonomial O l cπ' nπ' →
    cn ≠ 0 → (single nn cn : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l → Gn ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l →
    cJ ≠ 0 → (single nJ cJ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn → GJ ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn →
    _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividesPower (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) cπ nπ cπ' nπ' → _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividesPower (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) cπ' nπ' cπ nπ →
    _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividesPower (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) cn nn cπ nπ → _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividesPower (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) cJ nJ cπ nπ →
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) cπ nπ = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) cπ' nπ') cn nn) cJ nJ ∧
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasParityFactorization (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) cπ nπ Finset.univ

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.forall_iteratedNormalizedBlowupChart_awayFromMonomial_eq_and_root : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IteratedNormalizedBlowupChartAwayFromMonomialEqAndRoot.{u} :=
  fun _ _ _ _ _ _ O l hl Gn cn nn GJ cJ nJ cπ nπ cπ' nπ' hcπ hcπ' hπ'Y hsq hcn hgn hGn hcJ hgJ hGJ h1 h2 hen heJ =>
    ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.awayFromMonomial_iteratedNormalizedBlowupChart_eq O l Gn cn nn GJ cJ nJ cπ nπ cπ' nπ' hcπ hcπ' hπ'Y hcn hgn hGn hcJ hgJ hGJ h1 h2 hen heJ,
      _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.iteratedNormalizedBlowupChart_awayFromMonomial_eq_and_root O l hl Gn cn nn GJ cJ nJ cπ nπ cπ' nπ' hcπ hcπ' hπ'Y hsq hcn hgn hGn hcJ hgJ hGJ h1 h2 hen heJ⟩

def _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IteratedNormalizedBlowupChartRegularAwayFromMonomial : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (r : ℕ) (O : Subalgebra k K) (l : Fin r → K)
    (Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cn : K) (nn : Fin r → ℤ) (GJ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cJ : K) (nJ : Fin r → ℤ)
    (cπ : K) (nπ : Fin r → ℤ) (cπ' : K) (nπ' : Fin r → ℤ), cπ ≠ 0 → cπ' ≠ 0 →
    ∀ hπ'Y : (single nπ' cπ' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l,
    cn ≠ 0 → (single nn cn : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l → Gn ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l →
    cJ ≠ 0 → (single nJ cJ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn → GJ ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn →
    _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividesPower (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) cπ nπ cπ' nπ' → _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividesPower (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) cπ' nπ' cπ nπ →
    _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividesPower (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) cn nn cπ nπ → _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividesPower (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) cJ nJ cπ nπ →
    (∀ (P : Ideal (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) P → (⟨_, hπ'Y⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) ∉ P →
      IsRegularLocalRing (Localization.AtPrime P)) →
    ∀ (Q : Ideal (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ)) [Q.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) Q →
      ∀ hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ,
        (⟨_, hπ⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) ∉ Q → IsRegularLocalRing (Localization.AtPrime Q)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.forall_iteratedNormalizedBlowupChart_regular_awayFromMonomial : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IteratedNormalizedBlowupChartRegularAwayFromMonomial.{u} :=
  fun _ _ _ _ _ _ O l Gn cn nn GJ cJ nJ cπ nπ cπ' nπ' hcπ hcπ' hπ'Y hcn hgn hGn hcJ hgJ hGJ h1 h2 hen heJ hYreg
    Q _ hQ hπ hπQ =>
  _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.iteratedNormalizedBlowupChart_regular_awayFromMonomial O l Gn cn nn GJ cJ nJ cπ nπ cπ' nπ' hcπ hcπ' hπ'Y hcn hgn hGn hcJ hgJ hGJ h1 h2 hen heJ hYreg
    Q hQ hπ hπQ

end

end Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IteratedChartProperties
