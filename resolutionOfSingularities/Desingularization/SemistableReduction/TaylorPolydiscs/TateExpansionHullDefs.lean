import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.TaylorPolydiscs.UniversalPolydiscFiber
open scoped NNReal Cardinal
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs

section
variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [Algebra k P] {m : ℕ}

def tensorSpan (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) : Submodule P (MvPowerSeries (Fin m) P) :=
  Submodule.span P (Set.range Ψ)

def ReductionsAlgIndependent {ι : Type} (x : ι → MvPowerSeries (Fin m) P) : Prop :=
  (∀ a, CoeffsNormLeOne (x a)) ∧ ∀ (G : MvPolynomial ι P) I, ∃ J, ‖G.coeff I‖ ≤ ‖coeff J (MvPolynomial.aeval x G)‖

def HasIndependentSpanCoords (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) : Prop :=
  ∃ x : Fin m → MvPowerSeries (Fin m) P, (∀ a, x a ∈ tensorSpan Ψ) ∧ ReductionsAlgIndependent x

def NormCoeffLtNormBase (η : L →ₐ[k] P) (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) : Prop :=
  ∀ h : L, h ≠ 0 → ∀ I, I ≠ 0 → ‖coeff I (Ψ h)‖ < ‖η h‖

def IsSupNormStabilizing (B : IntermediateField k L) (η : L →ₐ[k] P) (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P)
    (g : P ≃ₐ[k] P) : Prop :=
  Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧ (∀ b ∈ B, g (η b) = η b) ∧ ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → L),
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, g (c s) • Ψ (h s)) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Ψ (h s))

def SupNormAttained (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) : Prop := ∀ x ∈ tensorSpan Ψ, ∃ I, ‖coeff I x‖ = Desingularization.NonarchimedeanAnalysis.supNorm x

def DenseOrbitOrigin (B : IntermediateField k L) (η : L →ₐ[k] P) (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) : Prop :=
  ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → L), ∃ g, IsSupNormStabilizing B η Ψ g ∧
    ‖∑ s, c s * g (η (h s))‖ = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Ψ (h s))

def IsDenseGeneratingFamily (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) (hv : Fin m → MvPowerSeries (Fin m) P) : Prop :=
  (∀ l, hv l ∈ tensorSpan Ψ ∧ constantCoeff (hv l) = 0) ∧ ReductionsAlgIndependent hv ∧
  ∀ x ∈ tensorSpan Ψ, x ≠ 0 → ∃ G : MvPolynomial (Fin m) P, Desingularization.NonarchimedeanAnalysis.supNorm (x - MvPolynomial.aeval hv G) < Desingularization.NonarchimedeanAnalysis.supNorm x

structure TateExpansionHull (η : L →ₐ[k] P) (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) where
  hv : Fin m → MvPowerSeries (Fin m) P
  mem : ∀ l, hv l ∈ tensorSpan Ψ
  zero : ∀ l, constantCoeff (hv l) = 0
  le : ∀ l, CoeffsNormLeOne (hv l)
  jac : ‖jacobianAtOrigin hv‖ = 1
  ex : L →ₐ[k] MvPowerSeries (Fin m) P
  restr : ∀ h, Desingularization.NonarchimedeanAnalysis.IsRestricted (ex h)
  eq : ∀ h, subst hv (ex h) = Ψ h
  cls : ∀ h : L, h ≠ 0 → ∀ I, I ≠ 0 → ‖coeff I (ex h)‖ < ‖η h‖
end

variable (k : Type u) [Field k] (p : ℕ)

def HullSupNormAttained : Prop := ForallUniversalPolydiscFibers k fun _ _ _ Ψ => HasIndependentSpanCoords Ψ → SupNormAttained Ψ

def HullDenseOrbitAfterExtension : Prop := ForallUniversalPolydiscFibers k fun {L P _ _ _ _ _ m} B y η Ψ => HasIndependentSpanCoords Ψ → NormCoeffLtNormBase η Ψ →
  ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (i : P →ₐ[k] Q), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q → IsIsometric i →
    #(MvPowerSeries (Fin m) P) < #(Desingularization.NonarchimedeanAnalysis.NormResidueField Q) → ∀ Ψ' : L →ₐ[k] MvPowerSeries (Fin m) Q,
      (∀ h, Ψ' h = map (i : P →+* Q) (Ψ h)) → HasIndependentSpanCoords Ψ' ∧ DenseOrbitOrigin B (i.comp η) Ψ'

def UnipotentDenseOrbitIsPolynomialRing : Prop :=
  ∀ (κ A : Type u) [Field κ] [IsAlgClosed κ] [CharP κ p] [CommRing A] [IsDomain A] [Algebra κ A]
    (Γ : Subgroup (A ≃ₐ[κ] A)) (N : ℕ) (a : Fin N → A) (o : A →ₐ[κ] κ),
    Algebra.adjoin κ (Set.range a) = ⊤ →
    (∀ g ∈ Γ, ∀ s, g (a s) - a s ∈ Submodule.span κ (a '' {s' | s' < s})) →
    (∀ f : A, (∀ g ∈ Γ, o (g f) = 0) → f = 0) →
    ∃ (m : ℕ) (x : Fin m → A), AlgebraicIndependent κ x ∧ Algebra.adjoin κ (Set.range x) = ⊤

def ExistsCentralAdditiveGroupAction : Prop :=
  ∀ (κ A : Type u) [Field κ] [IsAlgClosed κ] [CharP κ p] [CommRing A] [IsDomain A] [Algebra κ A]
    (Γ : Subgroup (A ≃ₐ[κ] A)) (N : ℕ) (a : Fin N → A),
    Algebra.adjoin κ (Set.range a) = ⊤ →
    (∀ g ∈ Γ, ∀ s, g (a s) - a s ∈ Submodule.span κ (a '' {s' | s' < s})) → (Γ : Set (A ≃ₐ[κ] A)).Infinite →
    ∃ (Γ' : Subgroup (A ≃ₐ[κ] A)) (γ : A →ₐ[κ] Polynomial A), Γ' ≤ Γ ∧ (Γ'.subgroupOf Γ).FiniteIndex ∧
      (∀ f, (γ f).coeff 0 = f) ∧
      (∀ f l n, (γ ((γ f).coeff n)).coeff l = ((l + n).choose l : A) * (γ f).coeff (l + n)) ∧
      (∃ f n, 0 < n ∧ (γ f).coeff n ≠ 0) ∧ ∀ g ∈ Γ', ∀ f n, (γ (g f)).coeff n = g ((γ f).coeff n)

def ExistsGenericCoordinatesOfDenseOrbit : Prop := ForallUniversalPolydiscFibers k fun {L _ _ _ _ _ _ _} B _ η Ψ => Algebra.EssFiniteType B L →
  HasIndependentSpanCoords Ψ → DenseOrbitOrigin B η Ψ → ∃ hv, IsDenseGeneratingFamily Ψ hv

def AlgebraicImmediateMemClosureOfMaximal : Prop :=
  ∀ (P E : Type u) [NormedField P] [IsUltrametricDist P] [NormedField E] [IsUltrametricDist E]
    [CharP P p] [NormedAlgebra P E] (m : ℕ) (y : Fin m → E), IsMaximalValuedField P → (∀ a, ‖y a‖ ≤ 1) →
    (∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ ‖MvPolynomial.aeval y G‖) →
    (∀ x : E, IsAlgebraic (IntermediateField.adjoin P (Set.range y)) x) →
    (∀ x : E, x ≠ 0 → ∃ c ∈ IntermediateField.adjoin P (Set.range y), ‖x - c‖ < ‖x‖) →
    ∀ x : E, x ∈ closure (IntermediateField.adjoin P (Set.range y) : Set E)

def MemClosurePolynomialsOfLeadingForms : Prop :=
  ∀ (P E : Type u) [NormedField P] [IsUltrametricDist P] [NormedField E] [IsUltrametricDist E]
    [NormedAlgebra P E] (m : ℕ) (y : Fin m → E) (R : Subalgebra P E), (∀ a, ‖y a‖ ≤ 1 ∧ y a ∈ R) →
    (∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) →
    (∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ ‖MvPolynomial.aeval y G‖) →
    (∀ x ∈ R, x ≠ 0 → ∃ G : MvPolynomial (Fin m) P, ‖x - MvPolynomial.aeval y G‖ < ‖x‖) →
    ∀ x ∈ R, x ∈ closure (IntermediateField.adjoin P (Set.range y) : Set E) →
      ∀ ε : ℝ, 0 < ε → ∃ G : MvPolynomial (Fin m) P, ‖x - MvPolynomial.aeval y G‖ < ε

def ExistsHullOfGenerators : Prop := ForallUniversalPolydiscFibers k fun _ _ η Ψ => NormCoeffLtNormBase η Ψ → SupNormAttained Ψ → ∀ hv, IsDenseGeneratingFamily Ψ hv →
  ∃ H : TateExpansionHull η Ψ, H.hv = hv

def ExistsTateExpansionHull : Prop := ForallUniversalPolydiscFibers k fun {L P _ _ _ _ _ m} B _ η Ψ => Algebra.EssFiniteType B L →
  HasIndependentSpanCoords Ψ → NormCoeffLtNormBase η Ψ →
  ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (i : P →ₐ[k] Q), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q → IsIsometric i →
    #(MvPowerSeries (Fin m) P) < #(Desingularization.NonarchimedeanAnalysis.NormResidueField Q) → ∀ Ψ' : L →ₐ[k] MvPowerSeries (Fin m) Q,
      (∀ h, Ψ' h = map (i : P →+* Q) (Ψ h)) → Nonempty (TateExpansionHull (i.comp η) Ψ')

def TateExpansionHullPoints : Prop := ForallUniversalPolydiscFibers k fun {L P _ _ _ _ _ m} B y η Ψ => ∀ H : TateExpansionHull η Ψ,
  IsUniversalPolydiscFiber B y η H.ex ∧
  (∀ (r : ℕ) (c : Fin r → P) (h : Fin r → L), Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Ψ (h s)) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • H.ex (h s))) ∧
  (∀ b : Fin m → P, (∀ l, ‖b l‖ ≤ 1) → ∃ (g : P ≃ₐ[k] P) (Ψb : L →ₐ[k] MvPowerSeries (Fin m) P),
    IsSupNormStabilizing B η Ψ g ∧ (∀ h, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum b (H.ex h)) ∧
    (∀ h, Ψb h = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l => C (b l) + X l) (H.ex h)) ∧ IsUniversalPolydiscFiber B y ((g : P →ₐ[k] P).comp η) Ψb) ∧
  (∀ g : P ≃ₐ[k] P, Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g → (∀ b ∈ B, g (η b) = η b) →
    ((∃ b : Fin m → P, (∀ l, ‖b l‖ ≤ 1) ∧ ∀ h, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum b (H.ex h)) ↔ IsSupNormStabilizing B η Ψ g)) ∧
  ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (i : P →ₐ[k] Q), IsIsometric i →
    ∀ Ψ' : L →ₐ[k] MvPowerSeries (Fin m) Q, (∀ h, Ψ' h = map (i : P →+* Q) (Ψ h)) →
      ∃ H' : TateExpansionHull (i.comp η) Ψ', (∀ l, H'.hv l = map (i : P →+* Q) (H.hv l)) ∧
        ∀ h, H'.ex h = map (i : P →+* Q) (H.ex h)

end Desingularization.SemistableReduction.UniversalPolydiscs
