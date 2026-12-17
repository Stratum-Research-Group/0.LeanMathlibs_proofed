import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.IsometricExtensions.FiberSystem
open scoped NNReal Cardinal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.FiberSystems

section
variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [Algebra k P] {m : ℕ}

def spanRange (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) : Submodule P (MvPowerSeries (Fin m) P) :=
  Submodule.span P (Set.range Ψ)

def ReductionsAlgIndependent {ι : Type} (x : ι → MvPowerSeries (Fin m) P) : Prop :=
  (∀ a, CoeffNormLeOne (x a)) ∧ ∀ (G : MvPolynomial ι P) I, ∃ J, ‖G.coeff I‖ ≤ ‖coeff J (MvPolynomial.aeval x G)‖

def ExistsIndependentCoordsInSpan (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) : Prop :=
  ∃ x : Fin m → MvPowerSeries (Fin m) P, (∀ a, x a ∈ spanRange Ψ) ∧ ReductionsAlgIndependent x

def NormCoeffLt (η : L →ₐ[k] P) (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) : Prop :=
  ∀ h : L, h ≠ 0 → ∀ I, I ≠ 0 → ‖coeff I (Ψ h)‖ < ‖η h‖

def FixesAndPreservesSupNorm (B : IntermediateField k L) (η : L →ₐ[k] P) (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P)
    (g : P ≃ₐ[k] P) : Prop :=
  Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧ (∀ b ∈ B, g (η b) = η b) ∧ ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → L),
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, g (c s) • Ψ (h s)) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Ψ (h s))

def SupNormAttained (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) : Prop := ∀ x ∈ spanRange Ψ, ∃ I, ‖coeff I x‖ = Desingularization.NonarchimedeanAnalysis.supNorm x

def DenseOrbit (B : IntermediateField k L) (η : L →ₐ[k] P) (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) : Prop :=
  ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → L), ∃ g, FixesAndPreservesSupNorm B η Ψ g ∧
    ‖∑ s, c s * g (η (h s))‖ = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Ψ (h s))

def IsReductionGenerators (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) (hv : Fin m → MvPowerSeries (Fin m) P) : Prop :=
  (∀ l, hv l ∈ spanRange Ψ ∧ constantCoeff (hv l) = 0) ∧ ReductionsAlgIndependent hv ∧
  ∀ x ∈ spanRange Ψ, x ≠ 0 → ∃ G : MvPolynomial (Fin m) P, Desingularization.NonarchimedeanAnalysis.supNorm (x - MvPolynomial.aeval hv G) < Desingularization.NonarchimedeanAnalysis.supNorm x

structure Hull (η : L →ₐ[k] P) (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) where
  hv : Fin m → MvPowerSeries (Fin m) P
  mem : ∀ l, hv l ∈ spanRange Ψ
  zero : ∀ l, constantCoeff (hv l) = 0
  le : ∀ l, CoeffNormLeOne (hv l)
  jac : ‖jacobianAtOrigin hv‖ = 1
  ex : L →ₐ[k] MvPowerSeries (Fin m) P
  restr : ∀ h, Desingularization.NonarchimedeanAnalysis.IsRestricted (ex h)
  eq : ∀ h, subst hv (ex h) = Ψ h
  cls : ∀ h : L, h ≠ 0 → ∀ I, I ≠ 0 → ‖coeff I (ex h)‖ < ‖η h‖
end

variable (k : Type u) [Field k] (p : ℕ)

def DenseOrbitAfterEnlargement : Prop := ForallFiberSystems k fun {L P _ _ _ _ _ m} B y η Ψ => ExistsIndependentCoordsInSpan Ψ → NormCoeffLt η Ψ →
  ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (i : P →ₐ[k] Q), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q → IsIsometric i →
    #(MvPowerSeries (Fin m) P) < #(Desingularization.NonarchimedeanAnalysis.NormResidueField Q) → ∀ Ψ' : L →ₐ[k] MvPowerSeries (Fin m) Q,
      (∀ h, Ψ' h = map (i : P →+* Q) (Ψ h)) → ExistsIndependentCoordsInSpan Ψ' ∧ DenseOrbit B (i.comp η) Ψ'

def UnipotentDenseOrbitIsPolynomial : Prop :=
  ∀ (κ A : Type u) [Field κ] [IsAlgClosed κ] [CharP κ p] [CommRing A] [IsDomain A] [Algebra κ A]
    (Γ : Subgroup (A ≃ₐ[κ] A)) (N : ℕ) (a : Fin N → A) (o : A →ₐ[κ] κ),
    Algebra.adjoin κ (Set.range a) = ⊤ →
    (∀ g ∈ Γ, ∀ s, g (a s) - a s ∈ Submodule.span κ (a '' {s' | s' < s})) →
    (∀ f : A, (∀ g ∈ Γ, o (g f) = 0) → f = 0) →
    ∃ (m : ℕ) (x : Fin m → A), AlgebraicIndependent κ x ∧ Algebra.adjoin κ (Set.range x) = ⊤

def ExistsCentralAdditiveGroup : Prop :=
  ∀ (κ A : Type u) [Field κ] [IsAlgClosed κ] [CharP κ p] [CommRing A] [IsDomain A] [Algebra κ A]
    (Γ : Subgroup (A ≃ₐ[κ] A)) (N : ℕ) (a : Fin N → A),
    Algebra.adjoin κ (Set.range a) = ⊤ →
    (∀ g ∈ Γ, ∀ s, g (a s) - a s ∈ Submodule.span κ (a '' {s' | s' < s})) → (Γ : Set (A ≃ₐ[κ] A)).Infinite →
    ∃ (Γ' : Subgroup (A ≃ₐ[κ] A)) (γ : A →ₐ[κ] Polynomial A), Γ' ≤ Γ ∧ (Γ'.subgroupOf Γ).FiniteIndex ∧
      (∀ f, (γ f).coeff 0 = f) ∧
      (∀ f l n, (γ ((γ f).coeff n)).coeff l = ((l + n).choose l : A) * (γ f).coeff (l + n)) ∧
      (∃ f n, 0 < n ∧ (γ f).coeff n ≠ 0) ∧ ∀ g ∈ Γ', ∀ f n, (γ (g f)).coeff n = g ((γ f).coeff n)

def ImmediateAlgebraicMemClosure : Prop :=
  ∀ (P E : Type u) [NormedField P] [IsUltrametricDist P] [NormedField E] [IsUltrametricDist E]
    [CharP P p] [NormedAlgebra P E] (m : ℕ) (y : Fin m → E), IsMaximalValuedField P → (∀ a, ‖y a‖ ≤ 1) →
    (∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ ‖MvPolynomial.aeval y G‖) →
    (∀ x : E, IsAlgebraic (IntermediateField.adjoin P (Set.range y)) x) →
    (∀ x : E, x ≠ 0 → ∃ c ∈ IntermediateField.adjoin P (Set.range y), ‖x - c‖ < ‖x‖) →
    ∀ x : E, x ∈ closure (IntermediateField.adjoin P (Set.range y) : Set E)

def ApproxByPolynomialsOfLeadingForms : Prop :=
  ∀ (P E : Type u) [NormedField P] [IsUltrametricDist P] [NormedField E] [IsUltrametricDist E]
    [NormedAlgebra P E] (m : ℕ) (y : Fin m → E) (R : Subalgebra P E), (∀ a, ‖y a‖ ≤ 1 ∧ y a ∈ R) →
    (∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) →
    (∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ ‖MvPolynomial.aeval y G‖) →
    (∀ x ∈ R, x ≠ 0 → ∃ G : MvPolynomial (Fin m) P, ‖x - MvPolynomial.aeval y G‖ < ‖x‖) →
    ∀ x ∈ R, x ∈ closure (IntermediateField.adjoin P (Set.range y) : Set E) →
      ∀ ε : ℝ, 0 < ε → ∃ G : MvPolynomial (Fin m) P, ‖x - MvPolynomial.aeval y G‖ < ε

def HullFiberProperties : Prop := ForallFiberSystems k fun {L P _ _ _ _ _ m} B y η Ψ => ∀ H : Hull η Ψ,
  IsFiberSystem B y η H.ex ∧
  (∀ (r : ℕ) (c : Fin r → P) (h : Fin r → L), Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Ψ (h s)) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • H.ex (h s))) ∧
  (∀ b : Fin m → P, (∀ l, ‖b l‖ ≤ 1) → ∃ (g : P ≃ₐ[k] P) (Ψb : L →ₐ[k] MvPowerSeries (Fin m) P),
    FixesAndPreservesSupNorm B η Ψ g ∧ (∀ h, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum b (H.ex h)) ∧
    (∀ h, Ψb h = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l => C (b l) + X l) (H.ex h)) ∧ IsFiberSystem B y ((g : P →ₐ[k] P).comp η) Ψb) ∧
  (∀ g : P ≃ₐ[k] P, Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g → (∀ b ∈ B, g (η b) = η b) →
    ((∃ b : Fin m → P, (∀ l, ‖b l‖ ≤ 1) ∧ ∀ h, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum b (H.ex h)) ↔ FixesAndPreservesSupNorm B η Ψ g)) ∧
  ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (i : P →ₐ[k] Q), IsIsometric i →
    ∀ Ψ' : L →ₐ[k] MvPowerSeries (Fin m) Q, (∀ h, Ψ' h = map (i : P →+* Q) (Ψ h)) →
      ∃ H' : Hull (i.comp η) Ψ', (∀ l, H'.hv l = map (i : P →+* Q) (H.hv l)) ∧
        ∀ h, H'.ex h = map (i : P →+* Q) (H.ex h)

section
variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [Algebra k P] {m : ℕ}

def IsUniquePBasis (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type u} [Field F] (u : ι → F) : Prop :=
  ∀ x : F, ∃! a : (ι → Fin p) → F, x = ∑ I, (∏ s, u s ^ (I s : ℕ)) * a I ^ p

def SupNormMoveLe (η : L →ₐ[k] P) (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) {e : ℕ} (ss : Fin e → L) (ρ : ℝ) : Prop :=
  ∀ b, Desingularization.NonarchimedeanAnalysis.supNorm (Ψ (ss b) - C (η (ss b))) ≤ ρ

end

variable (k : Type u) [Field k] (p : ℕ)

def ForallFFiniteFiberSystems [Fact p.Prime] (X : ∀ {L P : Type u} [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {m : ℕ}, IntermediateField k L → (Fin m → L) → (L →ₐ[k] P) →
    (L →ₐ[k] MvPowerSeries (Fin m) P) → Prop) : Prop :=
  ∀ (L P : Type u) [Field L] [Algebra k L] [CharP L p] [NormedField P] [IsUltrametricDist P] [Algebra k P] (m l : ℕ)
    (tb : Fin l → L) (y : Fin m → L) (η : L →ₐ[k] P) (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P),
    Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → IsUniquePBasis p (Sum.elim tb y) → IsFiberSystem (IntermediateField.adjoin k (Set.range tb)) y η Ψ →
    (Cardinal.aleph0 < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) ∧ #(Set.range η) < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) → X (IntermediateField.adjoin k (Set.range tb)) y η Ψ

def HullExistsOfTriviallyValuedPBasis [Fact p.Prime] : Prop := ForallFFiniteFiberSystems k p fun {L P _ _ _ _ _ m} B _ η Ψ =>
  ∀ (κM : Subfield L) (e0 e'' : ℕ) (s0 : Fin e0 → κM) (ss : Fin e'' → κM) (ρ : ℝ), ρ < 1 →
    IsUniquePBasis p (Sum.elim s0 ss) → (∀ i, (s0 i : L) ∈ B) → Algebra.EssFiniteType κM L →
    (∀ c : κM, c ≠ 0 → ‖η (c : L)‖ = 1) → SupNormMoveLe η Ψ (fun b => (ss b : L)) ρ →
    ExistsIndependentCoordsInSpan Ψ → NormCoeffLt η Ψ →
    ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (i : P →ₐ[k] Q), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q → IsIsometric i →
      #(MvPowerSeries (Fin m) P) < #(Desingularization.NonarchimedeanAnalysis.NormResidueField Q) → ∀ Ψ' : L →ₐ[k] MvPowerSeries (Fin m) Q,
        (∀ h, Ψ' h = map (i : P →+* Q) (Ψ h)) → Nonempty (Hull (i.comp η) Ψ')

end Desingularization.LogResolution.FiberSystems
