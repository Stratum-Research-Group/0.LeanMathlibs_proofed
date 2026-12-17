import Mathlib
import Foliation.Statement.RestatedComparisonBasic

universe u

namespace Foliation.Statement.Restated

def NormalizationMaxIdealsConjugate : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [Field E] [Algebra k E], IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E → ∀ (F : Submodule K (Derivation k K K)),
  (∀ X ∈ F, ∀ Y ∈ F, ⁅X, Y⁆ ∈ F) → F.FG →
  ∀ (A : Subalgebra k E) (pT : Ideal A), (A : Set E) ⊆ K → (∀ x ∈ K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) →
    IsIntegrallyClosed A → pT.IsPrime →
  ∀ {r' : ℕ} (G n : Fin r' → E) (m : ℕ), 0 < m → (∀ i, G i ∈ RationalCharts.localizationAt A pT) → (∀ i, n i ^ m = G i) →
  ∀ M₀ : Ideal (RationalCharts.kummerNormalization K (RationalCharts.localizationAt A pT) n m), M₀.IsMaximal →
    ((∃ _ : IsRegularLocalRing (RationalCharts.localizationAt (RationalCharts.kummerNormalization K (RationalCharts.localizationAt A pT) n m) M₀),
        ∃ nb : Fin r' → RationalCharts.localizationAt (RationalCharts.kummerNormalization K (RationalCharts.localizationAt A pT) n m) M₀, (∀ i, (nb i : E) = n i) ∧
          CodimOne.Local.Statement.IsPartOfRegularSystem nb) → RationalCharts.IsWeakKummerData K (RationalCharts.localizationAt A pT) G n m) ∧
    ((∃ nb : Fin r' → RationalCharts.localizationAt (RationalCharts.kummerNormalization K (RationalCharts.localizationAt A pT) n m) M₀, (∀ i, (nb i : E) = n i) ∧
        RationalCharts.IsFreeStronglyGoodAt K F (RationalCharts.localizationAt (RationalCharts.kummerNormalization K (RationalCharts.localizationAt A pT) n m) M₀) nb) →
      RationalCharts.IsFreeStronglyGoodAfterKummer K F (RationalCharts.localizationAt A pT) n m)

def NormalizedIffResidueField : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (D : RationalCharts.UniformizationData k Ω E),
  IsAlgClosed E → Algebra.IsAlgebraic D.K E → (D.A : Set E) ⊆ D.K → D.A.FG →
  (∀ x ∈ D.K, ∃ a ∈ D.A, ∃ b ∈ D.A, b ≠ 0 ∧ x = a / b) → IsIntegrallyClosed D.A → D.supportPrime.IsPrime →
  RationalCharts.IsWeakKummerData D.K D.localRing D.G D.n D.rootOrder →
  ∀ M : Ideal (RationalCharts.kummerNormalization D.K D.localRing D.n D.rootOrder), M.IsMaximal →
    (D.IsNormalized ↔
      IsNormalizedKummerData D.K (RationalCharts.localizationAt (RationalCharts.kummerNormalization D.K D.localRing D.n D.rootOrder) M) D.n)

def FractionSpanOfStable : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [Field E] [Algebra k E] (K : IntermediateField k E)
    (F : Submodule K (Derivation k K K)) (O : Subalgebra k E),
  Algebra.IsAlgebraic K E → F.FG → (∀ z ∈ K, z ∈ fractionFieldIn O) →
  ∀ θ ∈ RationalCharts.extendedFoliation K F, (∀ s ∈ O, θ s ∈ O) → θ ∈ foliationOverFractionField K F O

def FreeRankBound : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [Field E] [Algebra k E] (K : IntermediateField k E)
    (F : Submodule K (Derivation k K K)) (O : Subalgebra k E) {ι : Type} (x : ι → O),
  Algebra.IsAlgebraic K E → F.FG →
  Module.Free O (RationalCharts.logFoliationOn K F O x) → Module.Finite O (RationalCharts.logFoliationOn K F O x)

def ResidueTranscendenceBasisExists : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (A : Subalgebra k E) (ρ : A →ₐ[k] Ω),
  A.FG → (∀ a, ‖ρ a‖ ≤ 1) → (∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) → ∃ d : ℕ, HasResidueTrdeg ρ d

def ChartTrdegEq : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (D : RationalCharts.UniformizationData k Ω E) (C : RationalCharts.RationalChart D) (d : ℕ),
  Curves.Local.Derivations.IsCompletedAlgClosureSetup D.residueField → (∀ a, ‖D.ρ a‖ ≤ 1) → C.IsChart → HasResidueTrdeg D.ρ d → C.d = d

def ResidueAlgebraicOverChart : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (D : RationalCharts.UniformizationData k Ω E) (C : RationalCharts.RationalChart D),
  Curves.Local.Derivations.IsCompletedAlgClosureSetup D.residueField → (∀ a, ‖D.ρ a‖ ≤ 1) → HasResidueTrdeg D.ρ C.d →
  (∀ j, C.transcendenceBasis j ∈ C.κ) → AlgebraicIndependent k C.transcendenceBasis →
  (∃ h : IntermediateField.adjoin k (Set.range C.transcendenceBasis) ≤ C.κ,
    FiniteDimensional (IntermediateField.adjoin k (Set.range C.transcendenceBasis)) (IntermediateField.extendScalars h)) →
  (∀ c ∈ C.κ, c ∈ C.R) → (∀ z, ‖C.toAmbient z‖ ≤ 1) → (∀ z, ¬ IsUnit z ↔ ‖C.toAmbient z‖ < 1) →
  ∀ a ∈ D.residueField, ‖a‖ ≤ 1 → ∃ Q : Polynomial E, Q ≠ 0 ∧ (∀ i, Q.coeff i ∈ C.κ) ∧
    ‖Q.sum (fun i q => C.epsExtended q * a ^ i)‖ < 1

noncomputable def localizedPolynomialRingAt {k E : Type u} [Field k] [Field E] [Algebra k E] (κ : IntermediateField k E) {V : Type}
    (y : V → E) : Subalgebra k E :=
  Algebra.adjoin k ((κ : Set E) ∪ Set.range y ∪
    {z | ∃ Q : MvPolynomial V κ, MvPolynomial.constantCoeff Q ≠ 0 ∧ z = (MvPolynomial.aeval y Q)⁻¹})

def HenselizationCharacterizations : Prop :=
  ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (κ : IntermediateField k E) (R : Subalgebra k E) {V : Type}
    [Fintype V] (y : V → R),
  RationalCharts.IsHenselizationAtOrigin κ R y ↔
    (AlgebraicIndependent κ (fun v => (y v : E)) ∧ IsHenselizationOf (localizedPolynomialRingAt κ (fun v => (y v : E))) R)

def DerivationDimensionBound : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (F : Submodule K (Derivation k K K)) (n : ℕ),
  Algebra.trdeg k K = n → F.FG ∧ Module.finrank K F ≤ n

def HenselizationNoetherian : Prop :=
  ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (κ : IntermediateField k E) (R : Subalgebra k E) {V : Type}
    [Fintype V] (y : V → R), RationalCharts.IsHenselizationAtOrigin κ R y → IsNoetherianRing R

def ComparisonFacts : Prop :=
  NormalizationMaxIdealsConjugate.{u} ∧ NormalizedIffResidueField.{u} ∧ FractionSpanOfStable.{u} ∧ FreeRankBound.{u} ∧ ResidueTranscendenceBasisExists.{u} ∧ ChartTrdegEq.{u} ∧ ResidueAlgebraicOverChart.{u} ∧
    HenselizationCharacterizations.{u} ∧ DerivationDimensionBound.{u} ∧ HenselizationNoetherian.{u}

end Foliation.Statement.Restated
