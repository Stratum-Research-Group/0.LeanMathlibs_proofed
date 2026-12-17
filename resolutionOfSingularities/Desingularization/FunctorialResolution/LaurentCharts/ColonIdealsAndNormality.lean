import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.LocalEmbeddings
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.ColumnIdeals.ColumnCuts
import Desingularization.FunctorialResolution.LaurentCharts.EmptyColumnsAndZeroSets
import Desingularization.FunctorialResolution.LaurentCharts.PrincipalityOnCharts
import Desingularization.FunctorialResolution.LaurentCharts.WeightZeroParts.WeightZeroContraction
import Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.GoodOpensOfSubalgebras
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCentersOfChains
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.ColonIdealsAndNormality
universe u

section

open AlgebraicGeometry

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ColumnIdealsCutByCoordinatesAtPoint : Prop :=
  ∀ (k : Type u) [Field k] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (_ : IsAffine W.variety.X)
    [IsDomain Γ(W.variety.X, ⊤)] (𝔞 : Ideal Γ(W.variety.X, ⊤)) {r : ℕ} (cidx : Fin r ↪ ℕ) (d : ℕ)
    (𝔡 : Fin r → Ideal Γ(W.variety.X, ⊤)), _root_.Desingularization.FunctorialResolution.GoodSetups.IsPushedFromNormalization R W 𝔞 cidx d 𝔡 →
    ∀ O : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)), IsIntegrallyClosed O →
    ∀ (t : FractionRing Γ(W.variety.X, ⊤)) (ht : t ∈ O), t ≠ 0 →
      Submodule.span O (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) '' (𝔞 : Set Γ(W.variety.X, ⊤))) =
        Submodule.span O {t} →
    ∀ (Rg : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r)) (cπ : FractionRing Γ(W.variety.X, ⊤)) (nπ : Fin r → ℤ)
      (τ : Fin r → FractionRing Γ(W.variety.X, ⊤)),
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra Rg →
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart Rg : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r)) =
        (fun x => AddMonoidAlgebra.single 0 x) '' (O : Set (FractionRing Γ(W.variety.X, ⊤))) →
      cπ ≠ 0 → AddMonoidAlgebra.single nπ cπ ∈ Rg → (∀ D, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ∈ Rg) →
      (∀ D, τ D ≠ 0 ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D) ∈ Rg ∧ AddMonoidAlgebra.single (-(2 • Pi.single D 1)) (τ D)⁻¹ ∈ Rg) →
      (∃ h : cπ ^ 2 * ∏ D : Fin r, τ D ^ (-(nπ D)) ∈ O,
        ∀ (Q : Ideal O) [Q.IsPrime], ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map (algebraMap Γ(W.variety.X, ⊤) O) ≤ Q ↔ (⟨_, h⟩ : O) ∈ Q)) →
      (∀ D, ∃ hℓ : (τ D)⁻¹ ∈ O,
        (𝔡 D).map (algebraMap Γ(W.variety.X, ⊤) O) = Ideal.span {(⟨t, ht⟩ : O) ^ d * ⟨_, hℓ⟩}) →
      ∀ (D : Fin r) (Q : Ideal O) [Q.IsPrime], ¬ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map (algebraMap Γ(W.variety.X, ⊤) O) ≤ Q →
        (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal k s j R W O (cidx D) ≤ Q ↔ ∀ x : O,
          (∃ h : AddMonoidAlgebra.single 0 (x : FractionRing Γ(W.variety.X, ⊤)) ∈ Rg, (⟨_, h⟩ : Rg) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D Rg cπ nπ) →
            x ∈ Q)

def _root_.Desingularization.FunctorialResolution.LaurentCharts.BoundaryPrincipalAndColumnAtPoint : Prop :=
  ∀ (k : Type u) [Field k] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW : IsAffine W.variety.X)
    [IsDomain Γ(W.variety.X, ⊤)] (w : W.variety.X) (𝔞 𝔟 : Ideal Γ(W.variety.X, ⊤)) {r : ℕ} (cidx : Fin r ↪ ℕ),
    _root_.Desingularization.FunctorialResolution.GoodSetups.IsPrincipalOnBlowupCharts 𝔟 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) → _root_.Desingularization.FunctorialResolution.GoodSetups.IsPrincipalOnBlowupCharts 𝔟 (W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩) → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsNormalizationOfTowerLevel R W 𝔞 →
    (∀ m ∉ Set.range cidx, (R.tower W).B j m = ∅) →
    ∀ O : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)), _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.IsIntegrallyClosedSubalgebra O →
    (∃ f ∈ 𝔟, algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) f ≠ 0 ∧
      ∀ g ∈ 𝔟, algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) g *
        (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) f)⁻¹ ∈ O) →
    (∃ t ∈ O, t ≠ 0 ∧ Submodule.span O (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) '' (𝔞 : Set Γ(W.variety.X, ⊤))) =
      Submodule.span O {t}) →
    ∀ (Q : Ideal O) [Q.IsPrime], Q.comap (algebraMap Γ(W.variety.X, ⊤) O) ≤ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W hW w).asIdeal →
      (∃ t ∈ nonZeroDivisors (Localization.AtPrime Q),
        (W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩).map (algebraMap Γ(W.variety.X, ⊤) (Localization.AtPrime Q)) =
          Ideal.span {t}) ∧
      (∃ t ∈ nonZeroDivisors (Localization.AtPrime Q),
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map (algebraMap Γ(W.variety.X, ⊤) (Localization.AtPrime Q)) = Ideal.span {t}) ∧
      ((W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩).map (algebraMap Γ(W.variety.X, ⊤) O) ≤ Q →
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map (algebraMap Γ(W.variety.X, ⊤) O) ≤ Q ∨ ∃ D, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal k s j R W O (cidx D) ≤ Q)

section

private theorem forall_mul_pow_mem_imp_mem_iff {C : Type u} [CommRing C] [IsDomain C] {𝔡 : Ideal C} {t ℓ : C} (ht : t ≠ 0) (d : ℕ)
    (h : 𝔡 = Ideal.span {t ^ d * ℓ}) (Q : Ideal C) :
    (∀ x : C, x * t ^ d ∈ 𝔡 → x ∈ Q) ↔ ℓ ∈ Q := by
  subst h
  refine ⟨fun hall => hall ℓ (by rw [mul_comm]; exact Ideal.mem_span_singleton_self _), ?_⟩
  intro hℓ x hx
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hx
  have hxa : x = a * ℓ := by
    have h2 : t ^ d * x = t ^ d * (a * ℓ) := by rw [mul_comm (t ^ d) x, ← ha]; ring
    exact mul_left_cancel₀ (pow_ne_zero d ht) h2
  rw [hxa]
  exact Q.mul_mem_left a hℓ

private theorem isIntegrallyClosed_of_forall_isIntegral_mem {A : Type u} [CommRing A] [IsDomain A]
    (O : Subalgebra A (FractionRing A)) (hO : _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.IsIntegrallyClosedSubalgebra O) : IsIntegrallyClosed O := by
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.isFractionRing_subalgebra A O
  exact (isIntegrallyClosed_iff (FractionRing A)).2 fun {x} hx => ⟨⟨x, hO x hx⟩, rfl⟩

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.columnIdeals_cut_by_coordinates_at_point : _root_.Desingularization.FunctorialResolution.LaurentCharts.ColumnIdealsCutByCoordinatesAtPoint.{u} := by
  intro k _ s j R W hX _ 𝔞 r cidx d 𝔡 hP O hic t ht ht0 hspan Rg cπ nπ τ hR hz hc hπ hu hτ hlink hloc D Q _ hSQ
  obtain ⟨hπ', hl⟩ := hlink
  have hπ'Q : (⟨_, hπ'⟩ : O) ∉ Q := fun h => hSQ ((hl Q).2 h)
  have hcol := _root_.Desingularization.FunctorialResolution.LaurentCharts.forall_weightZero_contraction k (FractionRing Γ(W.variety.X, ⊤)) Γ(W.variety.X, ⊤) r Rg O cπ nπ τ D hR hz hc hπ (hu D) hτ hπ' Q hπ'Q
  obtain ⟨hℓ, hiff⟩ := hcol
  refine (_root_.Desingularization.FunctorialResolution.LaurentCharts.columnIdeal_le_iff k s j R W hX 𝔞 cidx d 𝔡 hP O hic t ht ht0 hspan D Q).trans (Iff.trans ?_ hiff.symm)
  obtain ⟨hℓ', hD⟩ := hloc D
  have ht0' : (⟨t, ht⟩ : O) ≠ 0 := fun h => ht0 (congrArg Subtype.val h)
  exact forall_mul_pow_mem_imp_mem_iff ht0' d hD Q

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.boundary_principal_and_column_at_point : _root_.Desingularization.FunctorialResolution.LaurentCharts.BoundaryPrincipalAndColumnAtPoint.{u} := by
  intro k _ s j R W hW _ w 𝔞 𝔟 r cidx hS hI hN hemp O hO hf ht Q _ _
  obtain ⟨f, hf'⟩ := hf
  refine ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.principal_on_normalized_chart _ 𝔟 _ hI f hf'.1 hf'.2.1 O hO hf'.2.2 Q,
    _root_.Desingularization.FunctorialResolution.LaurentCharts.principal_on_normalized_chart _ 𝔟 _ hS f hf'.1 hf'.2.1 O hO hf'.2.2 Q, fun hIQ => ?_⟩
  by_cases hSQ : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map (algebraMap Γ(W.variety.X, ⊤) O) ≤ Q
  · exact Or.inl hSQ
  · exact Or.inr (_root_.Desingularization.FunctorialResolution.LaurentCharts.exists_columnIdeal_le_of_boundary k s j R W hW 𝔞 cidx hN hemp O
      ⟨isIntegrallyClosed_of_forall_isIntegral_mem O hO, ht⟩ Q hIQ hSQ)

end

end Desingularization.FunctorialResolution.LaurentCharts.ColonIdealsAndNormality
