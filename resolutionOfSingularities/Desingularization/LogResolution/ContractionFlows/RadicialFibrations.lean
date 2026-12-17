import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.PurelyInseparableApproximation.DeckTransformation
import Desingularization.LogResolution.IsometricExtensions.FiberSystem
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems

section
variable {P : Type u} [NormedField P]

def IsCoeffwiseInjectiveSubst {σ σ' : Type} (c : σ → MvPowerSeries σ' P) : Prop :=
  (∀ m, CoeffNormLeOne (c m) ∧ constantCoeff (c m) = 0) ∧
  ∀ g : MvPowerSeries σ P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → ∀ I, ∃ I', ‖coeff I g‖ ≤ ‖coeff I' (subst c g : MvPowerSeries σ' P)‖

def IsRadicialSubst (p : ℕ) {m : ℕ} (c : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) : Prop :=
  IsCoeffwiseInjectiveSubst c ∧ (∃ e : ℕ, ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧ f ^ p ^ e = subst c g) ∧
  ∃ (d : ℕ) (bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P), (∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (bas i)) ∧
    (∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ a : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a i)) ∧ f = ∑ i, subst c (a i) * bas i) ∧
    ∀ a : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a i)) → ∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (a i) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', subst c (a i') * bas i')

def IsKilledByHasseDerivatives {j : ℕ} (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (i : Fin j) (q : ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop :=
  ∀ n, 0 < n → n < q → coeff (Finsupp.single i n) (T f) = 0

def IsOrderFunction (p : ℕ) {j : ℕ} (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (i : Fin j)
    (ord : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P → ℕ∞) : Prop :=
  (∀ f g, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g → ord (f * g) = ord f + ord g ∧ min (ord f) (ord g) ≤ ord (f + g)) ∧
  (∀ f, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → (ord f = 0 ↔ ‖constantCoeff f‖ = 1)) ∧
  (∀ f, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → (∀ I, ‖coeff I f‖ < 1) → ord f = ⊤) ∧
  (∀ N f, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → IsKilledByHasseDerivatives T i (p ^ N) f → ∀ m : ℕ, ord f = m → p ^ N ∣ m) ∧ ∃ m, ord (X m) ≠ ⊤

def IsKernelCoordinates (p : ℕ) {j : ℕ} (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (i : Fin j) (N : ℕ) (c : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop :=
  IsCoeffwiseInjectiveSubst c ∧ (∀ f, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → (IsKilledByHasseDerivatives T i (p ^ N) f ↔ ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ f = subst c g)) ∧
  ∀ m, m ≠ i → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ Desingularization.NonarchimedeanAnalysis.VarsSubset {l | l ≠ i} g ∧ β m = subst c g
end

variable (k : Type u) [Field k] (p : ℕ)

def SimpleRadicialExtensionFibration : Prop :=
  ∀ (M M' P : Type u) [Field M] [Field M'] [Algebra k M] [Algebra k M'] [NormedField P]
    [IsUltrametricDist P] [Algebra k P] (ι : M →ₐ[k] M') (m : ℕ) (B : IntermediateField k M)
    (y : Fin m → M) (η : M' →ₐ[k] P) (Ψ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (z : M') (f : M), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → IsRelativePBasis B y →
    IsFiberSystem B y (η.comp ι) Ψ → z ^ p = ι f → ι.fieldRange ⊔ IntermediateField.adjoin k {z} = ⊤ →
    (∃ D : Derivation k M M, (∀ b ∈ B, D b = 0) ∧ D f ≠ 0) → Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η) →
    ∃ (y' : Fin m → M') (Ψ' : M' →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (c : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P), IsRelativePBasis (B.map ι) y' ∧
      IsFiberSystem (B.map ι) y' η Ψ' ∧ IsRadicialSubst p c ∧ (∀ h, Ψ' (ι h) = subst c (Ψ h)) ∧
      ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → ∃ (r : ℕ) (a : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (h : Fin r → M'), (∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a s)) ∧
        g = ∑ s, subst c (a s) * Ψ' (h s)

def RadicialExtensionFibration : Prop :=
  ∀ (M M' P : Type u) [Field M] [Field M'] [Algebra k M] [Algebra k M'] [NormedField P]
    [IsUltrametricDist P] [Algebra k P] (ι : M →ₐ[k] M') (m a : ℕ) (B : IntermediateField k M)
    (y : Fin m → M) (y' : Fin m → M') (η : M' →ₐ[k] P) (Ψ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P →
    HasFinitePBasis M' → (∀ g : M', g ^ p ^ a ∈ ι.fieldRange) → IsRelativePBasis B y → IsRelativePBasis (B.map ι) y' →
    IsFiberSystem B y (η.comp ι) Ψ → Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η) →
    ∃ (Ψ' : M' →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (c : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P), IsFiberSystem (B.map ι) y' η Ψ' ∧ IsRadicialSubst p c ∧
      (∀ h, Ψ' (ι h) = subst c (Ψ h)) ∧
      ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → ∃ (r : ℕ) (a : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (h : Fin r → M'), (∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a s)) ∧
        g = ∑ s, subst c (a s) * Ψ' (h s)

def IntermediateFieldHasRelativePBasis : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (n j a : ℕ) (t : Fin n → K) (M : IntermediateField k K)
    (hb : ∀ m : Desingularization.NonarchimedeanAnalysis.FinBelow n j, t m.1 ∈ M), IsSeparatingBasis k t → (∀ g : K, g ^ p ^ a ∈ M) →
    Desingularization.LogResolution.AlgClosedValuedFields.HasFinitePBasis M ∧ ∃ y : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → M,
      IsRelativePBasis (⊥ : IntermediateField k M) (Sum.elim (fun m : Desingularization.NonarchimedeanAnalysis.FinBelow n j => (⟨t m.1, hb m⟩ : M)) y) ∧
      IsRelativePBasis (IntermediateField.adjoin k (Set.range fun m : Desingularization.NonarchimedeanAnalysis.FinBelow n j => (⟨t m.1, hb m⟩ : M))) y

def ContractionHigherCoeffNormLt : Prop :=
  ∀ (K P : Type u) [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K ℝ≥0) (n s : ℕ) (t : Fin n → K) (B : IntermediateField k K) (η : K →ₐ[k] P)
    (σ : Type) [Fintype σ] (Ψ : K →ₐ[k] MvPowerSeries σ P), Desingularization.NonarchimedeanAnalysis.IsGradedPBasis v p t s → (∀ g, ‖η g‖ = v g) →
    (∀ m : Desingularization.NonarchimedeanAnalysis.FinBelow n s, t m.1 ∈ B) → IsContractingPolydisc B η Ψ → ∀ h : K, h ≠ 0 → ∀ I, I ≠ 0 → ‖coeff I (Ψ h)‖ < ‖η h‖

def ExistsOrderFunctionOfVisibleFlow : Prop :=
  ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P] (β β' w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (i : Fin j) (lam : P) (U : Fin j → PowerSeries P),
    Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p w → (∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m) ∧ β m = subst w (β' m)) → Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) → IsTaylorExpansionInCoords β T →
    lam ≠ 0 → (∀ m, PowerSeries.constantCoeff (U m) = 0 ∧ ∀ n, ‖PowerSeries.coeff n (U m)‖ ≤ 1) →
    (∀ m, (subst U (β' m) : PowerSeries P) =
      PowerSeries.C (constantCoeff (β' m)) + if m = i then PowerSeries.C lam * PowerSeries.X else 0) →
    (∃ m n, ‖PowerSeries.coeff n (U m)‖ = 1) → ∃ ord, IsOrderFunction p T i ord

def ExistsKernelCoordinatesOfOrder : Prop :=
  ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P] (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (i : Fin j) (ord : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P → ℕ∞),
    Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → (∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) → Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) → Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousEverywhere k β ∅ → IsTaylorExpansionInCoords β T → IsOrderFunction p T i ord →
    ∃ N c, IsKernelCoordinates p β T i N c

def ExistsLowerTangentModel : Prop := DeckTransformations.ForallSmallIsometricPoint k p fun {K P _ _ _ _ _ _} _ η => ∀ (n : ℕ) (t : Fin n → K) (j : ℕ) (hj : j + 1 ≤ n)
  (S : TangentModelData p η t (j + 1)) (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P →ₐ[P] MvPowerSeries (Fin (j + 1)) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P)) (N : ℕ)
  (c : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → IsSeparatingBasis k t → IsTaylorExpansionInCoords (DeckTransformations.baseMap S hj) T →
    IsKernelCoordinates p (DeckTransformations.baseMap S hj) T (Fin.last j) N c → Nonempty (TangentModelData p η t j)

def NormDetectingFibersDescent : Prop := DeckTransformations.ForallSmallIsometricPoint k p fun {K P _ _ _ _ _ _} _ η => ∀ (n : ℕ) (t : Fin n → K) (j : ℕ) (_ : j ≤ n)
  (S : TangentModelData p η t j) (y : Fin (n - j) → K) (Ψ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → IsSeparatingBasis k t →
    IsRelativePBasis (DeckTransformations.baseSubfield k t j) y → IsFiberSystem (DeckTransformations.baseSubfield k t j) y η Ψ →
    (∃ x : Fin (n - j) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P, (∀ l, x l ∈ Submodule.span P (Set.range Ψ) ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (x l)) ∧
      ∀ (G : MvPolynomial (Fin (n - j)) P) I, ∃ I', ‖G.coeff I‖ ≤ ‖coeff I' (MvPolynomial.aeval x G)‖) → S.HasNormDetectingFibers

end Desingularization.LogResolution.ArtinSchreierFlows
