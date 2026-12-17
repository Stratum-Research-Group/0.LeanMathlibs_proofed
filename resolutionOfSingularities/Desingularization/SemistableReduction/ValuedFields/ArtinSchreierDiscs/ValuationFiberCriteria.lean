import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.ChartData
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.Fibrations
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics

section
variable {P : Type u} [NormedField P]

def ComparisonInjective {σ σ' : Type} (c : σ → MvPowerSeries σ' P) : Prop :=
  (∀ m, IntegralityCondition (c m) ∧ constantCoeff (c m) = 0) ∧
  ∀ g : MvPowerSeries σ P, IsBounded g → ∀ I, ∃ I', ‖coeff I g‖ ≤ ‖coeff I' (subst c g : MvPowerSeries σ' P)‖

def IsRadical (p : ℕ) {m : ℕ} (c : Fin m → series m P) : Prop :=
  ComparisonInjective c ∧ (∃ e : ℕ, ∀ f : series m P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f → ∃ g : series m P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g ∧ f ^ p ^ e = subst c g) ∧
  ∃ (d : ℕ) (bas : Fin d → series m P), (∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (bas i)) ∧
    (∀ f : series m P, IsBounded f → ∃ a : Fin d → series m P, (∀ i, IsBounded (a i)) ∧ f = ∑ i, subst c (a i) * bas i) ∧
    ∀ a : Fin d → series m P, (∀ i, IsBounded (a i)) → ∀ i, supNorm (a i) ≤ supNorm (∑ i', subst c (a i') * bas i')

def Annihilates {j : ℕ} (T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)) (i : Fin j) (q : ℕ) (f : series j P) : Prop :=
  ∀ n, 0 < n → n < q → coeff (Finsupp.single i n) (T f) = 0

def IsOrdinary (p : ℕ) {j : ℕ} (T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)) (i : Fin j)
    (ord : series j P → ℕ∞) : Prop :=
  (∀ f g, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f → Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g → ord (f * g) = ord f + ord g ∧ min (ord f) (ord g) ≤ ord (f + g)) ∧
  (∀ f, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f → (ord f = 0 ↔ ‖constantCoeff f‖ = 1)) ∧
  (∀ f, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f → (∀ I, ‖coeff I f‖ < 1) → ord f = ⊤) ∧
  (∀ N f, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f → Annihilates T i (p ^ N) f → ∀ m : ℕ, ord f = m → p ^ N ∣ m) ∧ ∃ m, ord (X m) ≠ ⊤

def ValuationCoordinates (p : ℕ) {j : ℕ} (β : Fin j → series j P) (T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P))
    (i : Fin j) (N : ℕ) (c : Fin j → series j P) : Prop :=
  ComparisonInjective c ∧ (∀ f, IsBounded f → (Annihilates T i (p ^ N) f ↔ ∃ g : series j P, IsBounded g ∧ f = subst c g)) ∧
  ∀ m, m ≠ i → ∃ g : series j P, IsBounded g ∧ SupportedIn {l | l ≠ i} g ∧ β m = subst c g
end

variable (k : Type u) [Field k] (p : ℕ)

def ExistsFibrationExtensionAdjoinPthRoot : Prop :=
  ∀ (M M' P : Type u) [Field M] [Field M'] [Algebra k M] [Algebra k M'] [NormedField P]
    [IsUltrametricDist P] [Algebra k P] (ι : M →ₐ[k] M') (m : ℕ) (B : IntermediateField k M)
    (y : Fin m → M) (η : M' →ₐ[k] P) (Ψ : M →ₐ[k] series m P) (z : M') (f : M), LargeAction k P → IsRelativelySeparating B y →
    IsFibration B y (η.comp ι) Ψ → z ^ p = ι f → ι.fieldRange ⊔ IntermediateField.adjoin k {z} = ⊤ →
    (∃ D : Derivation k M M, (∀ b ∈ B, D b = 0) ∧ D f ≠ 0) →
    ∃ (y' : Fin m → M') (Ψ' : M' →ₐ[k] series m P) (c : Fin m → series m P), IsRelativelySeparating (B.map ι) y' ∧
      IsFibration (B.map ι) y' η Ψ' ∧ IsRadical p c ∧ (∀ h, Ψ' (ι h) = subst c (Ψ h)) ∧
      ∀ g : series m P, IsBounded g → ∃ (r : ℕ) (a : Fin r → series m P) (h : Fin r → M'), (∀ s, IsBounded (a s)) ∧
        g = ∑ s, subst c (a s) * Ψ' (h s)

def ExistsFibrationExtensionPurelyInseparable : Prop :=
  ∀ (M M' P : Type u) [Field M] [Field M'] [Algebra k M] [Algebra k M'] [NormedField P]
    [IsUltrametricDist P] [Algebra k P] (ι : M →ₐ[k] M') (m a : ℕ) (B : IntermediateField k M)
    (y : Fin m → M) (y' : Fin m → M') (η : M' →ₐ[k] P) (Ψ : M →ₐ[k] series m P), LargeAction k P →
    Algebra.EssFiniteType k M' → (∀ g : M', g ^ p ^ a ∈ ι.fieldRange) → IsRelativelySeparating B y → IsRelativelySeparating (B.map ι) y' →
    IsFibration B y (η.comp ι) Ψ →
    ∃ (Ψ' : M' →ₐ[k] series m P) (c : Fin m → series m P), IsFibration (B.map ι) y' η Ψ' ∧ IsRadical p c ∧
      (∀ h, Ψ' (ι h) = subst c (Ψ h)) ∧
      ∀ g : series m P, IsBounded g → ∃ (r : ℕ) (a : Fin r → series m P) (h : Fin r → M'), (∀ s, IsBounded (a s)) ∧
        g = ∑ s, subst c (a s) * Ψ' (h s)

def SeparableIntermediate : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (n j a : ℕ) (t : Fin n → K) (M : IntermediateField k K)
    (hb : ∀ m : basisSet n j, t m.1 ∈ M), IsSeparatingBasis k t → Algebra.EssFiniteType k K → (∀ g : K, g ^ p ^ a ∈ M) →
    Algebra.EssFiniteType k M ∧ ∃ y : valuationVector n j → M,
      IsRelativelySeparating (⊥ : IntermediateField k M) (Sum.elim (fun m : basisSet n j => (⟨t m.1, hb m⟩ : M)) y) ∧
      IsRelativelySeparating (IntermediateField.adjoin k (Set.range fun m : basisSet n j => (⟨t m.1, hb m⟩ : M))) y

def FiberConnectedComponents : Prop :=
  ∀ (K P : Type u) [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K ℝ≥0) (n s : ℕ) (t : Fin n → K) (B : IntermediateField k K) (η : K →ₐ[k] P)
    (σ : Type) [Fintype σ] (Ψ : K →ₐ[k] MvPowerSeries σ P), gradedBasis v p t s → (∀ g, ‖η g‖ = v g) →
    (∀ m : basisSet n s, t m.1 ∈ B) → IsContraction B η Ψ → ∀ h : K, h ≠ 0 → ∀ I, I ≠ 0 → ‖coeff I (Ψ h)‖ < ‖η h‖

def IsOrdinaryValuation : Prop :=
  ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P] (β β' w : Fin j → series j P)
    (T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)) (i : Fin j) (lam : P) (U : Fin j → PowerSeries P),
    LargeAction k P → IsQuotient p w → (∀ m, IsBounded (β' m) ∧ β m = subst w (β' m)) → Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian β) → IsBoundedTaylorSeries β T →
    lam ≠ 0 → (∀ m, PowerSeries.constantCoeff (U m) = 0 ∧ ∀ n, ‖PowerSeries.coeff n (U m)‖ ≤ 1) →
    (∀ m, (subst U (β' m) : PowerSeries P) =
      PowerSeries.C (constantCoeff (β' m)) + if m = i then PowerSeries.C lam * PowerSeries.X else 0) →
    (∃ m n, ‖PowerSeries.coeff n (U m)‖ = 1) → ∃ ord, IsOrdinary p T i ord

def ValuationCriterion : Prop :=
  ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P] (β : Fin j → series j P)
    (T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)) (i : Fin j) (ord : series j P → ℕ∞),
    LargeAction k P → (∀ m, IsBounded (β m)) → Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian β) → AllHomsAgree k β ∅ → IsBoundedTaylorSeries β T → IsOrdinary p T i ord →
    ∃ N c, ValuationCoordinates p β T i N c

def ExistsModification : Prop := AffineSemistableModels.IsTrueAtAllIsometricEmbeddings k fun {K P _ _ _ _ _} _ η => ∀ (n : ℕ) (t : Fin n → K) (j : ℕ) (hj : j + 1 ≤ n)
  (S : ChartPredatum p η t (j + 1)) (T : series (j + 1) P →ₐ[P] MvPowerSeries (Fin (j + 1)) (series (j + 1) P)) (N : ℕ)
  (c : Fin (j + 1) → series (j + 1) P), LargeAction k P → IsSeparatingBasis k t → IsBoundedTaylorSeries (AffineSemistableModels.beta S hj) T →
    ValuationCoordinates p (AffineSemistableModels.beta S hj) T (Fin.last j) N c → Nonempty (ChartPredatum p η t j)

def IdealDescends : Prop := AffineSemistableModels.IsTrueAtAllIsometricEmbeddings k fun {K P _ _ _ _ _} _ η => ∀ (n : ℕ) (t : Fin n → K) (j : ℕ) (_ : j ≤ n)
  (S : ChartPredatum p η t j) (y : Fin (n - j) → K) (Ψ : K →ₐ[k] series (n - j) P), LargeAction k P → IsSeparatingBasis k t →
    IsRelativelySeparating (AffineSemistableModels.chartBasis k t j) y → IsFibration (AffineSemistableModels.chartBasis k t j) y η Ψ →
    (∃ x : Fin (n - j) → series (n - j) P, (∀ l, x l ∈ Submodule.span P (Set.range Ψ) ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (x l)) ∧
      ∀ (G : MvPolynomial (Fin (n - j)) P) I, ∃ I', ‖G.coeff I‖ ≤ ‖coeff I' (MvPolynomial.aeval x G)‖) → S.ideal

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting
