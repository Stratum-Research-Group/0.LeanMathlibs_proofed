import Desingularization.LogResolution.FFiniteResolution.GroundChange.CompletedCompositum
import Desingularization.LogResolution.FFiniteResolution.GroundChange.GenericAnchor
import Desingularization.LogResolution.ContractionFlows.GoodFiberSystems
import Desingularization.LogResolution.ContractionFlows.RadicialFibrations
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ThickLocalUniformization

section
variable {k K Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField Q] {σ : Type}

def FiberSystemCloseToConstant {n : ℕ} (t : Fin n → K) (j s e' : ℕ) (η : K → Q) (Ψ : K → MvPowerSeries σ Q) : Prop :=
  ∃ ρ : ℝ, ρ < 1 ∧ ∀ m : Fin n, max j s ≤ (m : ℕ) → (m : ℕ) < s + e' → Desingularization.NonarchimedeanAnalysis.supNorm (Ψ (t m) - C (η (t m))) ≤ ρ

end

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def FiberCloseToConstantOfConjugate : Prop :=
  ∀ (K Q : Type u) [Field K] [Algebra k K] [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (η η' : K →ₐ[k] Q)
    (n : ℕ) (t : Fin n → K) (j : ℕ) (hj : j ≤ n) (S : TangentModelData p η t j) (S' : TangentModelData p η' t j) (g : Q ≃ₐ[k] Q)
    (τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (s e' : ℕ),
    Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q → S'.M = S.M → Desingularization.LogResolution.FiberSystems.IsIsometric g → (∀ h, g (η h) = η' h) → Desingularization.LogResolution.FiberSystems.IsAutFixingOrigin τ → Desingularization.LogResolution.FiberSystems.IsAutFixingOrigin σ →
    (∀ m, τ (Fin.castLE hj m) = baseToAll hj (σ m)) →
    (∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = subst τ (map (g : Q →+* Q) (S.Φ h))) →
    FiberSeriesNearConstant S s e' → FiberSeriesNearConstant S' s e'

section
variable {k} {K P : Type u} [Field K] [Algebra k K] [NormedField P] [Algebra k P]

structure IsUniversalPolydiscMap (η : K →ₐ[k] P) (M : IntermediateField k K) {l m : ℕ} (tb : Fin l → M) (Ψ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) :
    Prop where
  const : ∀ h : M, constantCoeff (Ψ h) = η h
  contr : ∀ (h : M) I, ‖coeff I (Ψ h)‖ ≤ ‖η h‖
  base : ∀ h : M, h ∈ IntermediateField.adjoin k (Set.range tb) → Ψ h = C (η h)
  et : ∃ y : Fin m → M, Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun l => Ψ (y l)) ∧ Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim tb y)
  max : ∀ (E : BigIsometricExtension k P) (m' : ℕ) (Ψ' : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m' E.Q), (∀ h : M, constantCoeff (Ψ' h) = E.i (η h)) →
    (∀ (h : M) I, ‖coeff I (Ψ' h)‖ ≤ ‖η h‖) →
    (∀ h : M, h ∈ IntermediateField.adjoin k (Set.range tb) → Ψ' h = C (E.i (η h))) →
    ∃ τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m' E.Q, (∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ l) ∧ constantCoeff (τ l) = 0) ∧
      ∀ h, Ψ' h = subst τ (map (E.i : P →+* E.Q) (Ψ h))

end

def HullAnchorPremise {K Q : Type u} [Field K] [Algebra k K] [NormedField Q] [Algebra k Q] {n m : ℕ} (t : Fin n → K)
    (j : ℕ) (M : IntermediateField k K) (η : K →ₐ[k] Q) (Ψ' : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) : Prop :=
  ∃ (κM : Subfield K) (hκ : ∀ c ∈ κM, c ∈ M) (e0 e'' : ℕ) (s0 : Fin e0 → κM) (ss : Fin e'' → κM) (ρ : ℝ),
    ρ < 1 ∧ Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim s0 ss) ∧ (∀ i, (s0 i : K) ∈ baseSubfield k t j) ∧
    (∀ c : κM, (c : K) ≠ 0 → ‖η c‖ = 1) ∧
    ∀ b, Desingularization.NonarchimedeanAnalysis.supNorm (Ψ' ⟨(ss b : K), hκ _ (ss b).2⟩ - C (η (ss b))) ≤ ρ

def HullAnchorPremiseFinitelyGenerated {K Q : Type u} [Field K] [Algebra k K] [NormedField Q] [Algebra k Q] {n m : ℕ} (t : Fin n → K)
    (j : ℕ) (M : IntermediateField k K) (η : K →ₐ[k] Q) (Ψ' : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) : Prop :=
  ∃ (κM : Subfield K) (hκ : ∀ c ∈ κM, c ∈ M) (e0 e'' : ℕ) (s0 : Fin e0 → κM) (ss : Fin e'' → κM) (ρ : ℝ),
    ρ < 1 ∧ Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim s0 ss) ∧ (∀ i, (s0 i : K) ∈ baseSubfield k t j) ∧
    (∀ c : κM, (c : K) ≠ 0 → ‖η c‖ = 1) ∧
    (∀ b, Desingularization.NonarchimedeanAnalysis.supNorm (Ψ' ⟨(ss b : K), hκ _ (ss b).2⟩ - C (η (ss b))) ≤ ρ) ∧
    ∃ S : Finset K, (∀ x ∈ S, x ∈ M) ∧ ∀ x ∈ M, x ∈ Subfield.closure ((κM : Set K) ∪ (S : Set K))

def FiberSystemCloseToConstantAtFlowStart : Prop := Desingularization.LogResolution.ArtinSchreierFlows.ForallFlatLevel k p fun {K P _ _ _ _ _ η n t j _hj} _ Y => ∀ (W : Desingularization.LogResolution.ArtinSchreierFlows.LineFlow Y)
  (Z : Desingularization.LogResolution.ArtinSchreierFlows.FlowStartData W) (y : Fin (n - j) → K) (Ψ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P)
  (l : Fin n ⊕ Fin 1 → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) Z.E.Q) (s e' : ℕ) (kst : Subfield K) (al : kst →+* Y.T.K') (ρ0 ρ₃ : ℝ),
  ρ0 < 1 → ρ₃ < 1 → (∀ c : kst, ‖η c - ((al c : Y.T.K') : P)‖ ≤ ρ0) →
  (∀ (c : kst) (m : ℕ), 0 < m → ‖PowerSeries.coeff m (W.ψ (al c))‖ ≤ ρ₃) →
  (∀ m : Fin n, max j s ≤ (m : ℕ) → (m : ℕ) < s + e' → (m : ℕ) ≠ j → ∃ q : ℕ, t m ^ p ^ q ∈ kst) →
  (max j s ≤ j → j < s + e' → ‖((W.lam : Y.T.K') : P)‖ < 1) →
  Desingularization.LogResolution.ArtinSchreierFlows.IsGoodFiberSystem W y Ψ → Z.IsLiftToFiber (fun h => map (Z.E.i : P →+* Z.E.Q) (Ψ h)) l →
  FiberSystemCloseToConstant t j s e' (fun h => Z.E.i (η h)) (fun h => map (Z.E.i : P →+* Z.E.Q) (Ψ h))

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
