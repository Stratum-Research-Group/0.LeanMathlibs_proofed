import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.Fibrations
open scoped NNReal Cardinal
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics

section
variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [Algebra k P] {m : ℕ}

def specialization (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) : Submodule P (MvPowerSeries (Fin m) P) :=
  Submodule.span P (Set.range Ψ)

def cellwiseInduction {ι : Type} (x : ι → MvPowerSeries (Fin m) P) : Prop :=
  (∀ a, IntegralityCondition (x a)) ∧ ∀ (G : MvPolynomial ι P) I, ∃ J, ‖G.coeff I‖ ≤ ‖coeff J (MvPolynomial.aeval x G)‖

def JacobianCondition (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) : Prop :=
  ∃ x : Fin m → MvPowerSeries (Fin m) P, (∀ a, x a ∈ specialization Ψ) ∧ cellwiseInduction x

def ConnectedComponents (η : L →ₐ[k] P) (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) : Prop :=
  ∀ h : L, h ≠ 0 → ∀ I, I ≠ 0 → ‖coeff I (Ψ h)‖ < ‖η h‖

def MemValueGroupHull (B : IntermediateField k L) (η : L →ₐ[k] P) (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P)
    (g : P ≃ₐ[k] P) : Prop :=
  MemValueGroup g ∧ (∀ b ∈ B, g (η b) = η b) ∧ ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → L),
    supNorm (∑ s, g (c s) • Ψ (h s)) = supNorm (∑ s, c s • Ψ (h s))

def IsAttracting (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) : Prop := ∀ x ∈ specialization Ψ, ∃ I, ‖coeff I x‖ = supNorm x

def HasDenseOrbit (B : IntermediateField k L) (η : L →ₐ[k] P) (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) : Prop :=
  ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → L), ∃ g, MemValueGroupHull B η Ψ g ∧
    ‖∑ s, c s * g (η (h s))‖ = supNorm (∑ s, c s • Ψ (h s))

def GeneratesAlgebra (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) (hv : Fin m → MvPowerSeries (Fin m) P) : Prop :=
  (∀ l, hv l ∈ specialization Ψ ∧ constantCoeff (hv l) = 0) ∧ cellwiseInduction hv ∧
  ∀ x ∈ specialization Ψ, x ≠ 0 → ∃ G : MvPolynomial (Fin m) P, supNorm (x - MvPolynomial.aeval hv G) < supNorm x

structure Hull (η : L →ₐ[k] P) (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) where
  hv : Fin m → MvPowerSeries (Fin m) P
  mem : ∀ l, hv l ∈ specialization Ψ
  zero : ∀ l, constantCoeff (hv l) = 0
  le : ∀ l, IntegralityCondition (hv l)
  jac : ‖linearPart hv‖ = 1
  ex : L →ₐ[k] MvPowerSeries (Fin m) P
  restr : ∀ h, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (ex h)
  eq : ∀ h, subst hv (ex h) = Ψ h
  cls : ∀ h : L, h ≠ 0 → ∀ I, I ≠ 0 → ‖coeff I (ex h)‖ < ‖η h‖
end

variable (k : Type u) [Field k] (p : ℕ)

def HullAttracting : Prop := ForAllFibrations k fun _ _ _ Ψ => JacobianCondition Ψ → IsAttracting Ψ

def HullDense : Prop := ForAllFibrations k fun {L P _ _ _ _ _ m} B y η Ψ => JacobianCondition Ψ → ConnectedComponents η Ψ →
  ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (i : P →ₐ[k] Q), LargeAction k Q → iso i →
    Cardinal.mk (MvPowerSeries (Fin m) P) < Cardinal.mk (residue Q) → ∀ Ψ' : L →ₐ[k] MvPowerSeries (Fin m) Q,
      (∀ h, Ψ' h = map (i : P →+* Q) (Ψ h)) → JacobianCondition Ψ' ∧ HasDenseOrbit B (i.comp η) Ψ'

def unipotentDatum : Prop :=
  ∀ (κ A : Type u) [Field κ] [IsAlgClosed κ] [CharP κ p] [CommRing A] [IsDomain A] [Algebra κ A]
    (Γ : Subgroup (A ≃ₐ[κ] A)) (N : ℕ) (a : Fin N → A) (o : A →ₐ[κ] κ),
    Algebra.adjoin κ (Set.range a) = ⊤ →
    (∀ g ∈ Γ, ∀ s, g (a s) - a s ∈ Submodule.span κ (a '' {s' | s' < s})) →
    (∀ f : A, (∀ g ∈ Γ, o (g f) = 0) → f = 0) →
    ∃ (m : ℕ) (x : Fin m → A), AlgebraicIndependent κ x ∧ Algebra.adjoin κ (Set.range x) = ⊤

def IsCentralAdditiveGroup : Prop :=
  ∀ (κ A : Type u) [Field κ] [IsAlgClosed κ] [CharP κ p] [CommRing A] [IsDomain A] [Algebra κ A]
    (Γ : Subgroup (A ≃ₐ[κ] A)) (N : ℕ) (a : Fin N → A),
    Algebra.adjoin κ (Set.range a) = ⊤ →
    (∀ g ∈ Γ, ∀ s, g (a s) - a s ∈ Submodule.span κ (a '' {s' | s' < s})) → (Γ : Set (A ≃ₐ[κ] A)).Infinite →
    ∃ (Γ' : Subgroup (A ≃ₐ[κ] A)) (γ : A →ₐ[κ] Polynomial A), Γ' ≤ Γ ∧ (Γ'.subgroupOf Γ).FiniteIndex ∧
      (∀ f, (γ f).coeff 0 = f) ∧
      (∀ f l n, (γ ((γ f).coeff n)).coeff l = ((l + n).choose l : A) * (γ f).coeff (l + n)) ∧
      (∃ f n, 0 < n ∧ (γ f).coeff n ≠ 0) ∧ ∀ g ∈ Γ', ∀ f n, (γ (g f)).coeff n = g ((γ f).coeff n)

def HullGeneratesAlgebra : Prop := ForAllFibrations k fun {L _ _ _ _ _ _ _} B _ η Ψ => Algebra.EssFiniteType B L →
  JacobianCondition Ψ → HasDenseOrbit B η Ψ → ∃ hv, GeneratesAlgebra Ψ hv

def stabilizer : Prop :=
  ∀ (P E : Type u) [NormedField P] [IsUltrametricDist P] [NormedField E] [IsUltrametricDist E]
    [CharP P p] [NormedAlgebra P E] (m : ℕ) (y : Fin m → E), IsMaximallyComplete P → (∀ a, ‖y a‖ ≤ 1) →
    (∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ ‖MvPolynomial.aeval y G‖) →
    (∀ x : E, IsAlgebraic (IntermediateField.adjoin P (Set.range y)) x) →
    (∀ x : E, x ≠ 0 → ∃ c ∈ IntermediateField.adjoin P (Set.range y), ‖x - c‖ < ‖x‖) →
    ∀ x : E, x ∈ closure (IntermediateField.adjoin P (Set.range y) : Set E)

def cubicPolynomial : Prop :=
  ∀ (P E : Type u) [NormedField P] [IsUltrametricDist P] [NormedField E] [IsUltrametricDist E]
    [NormedAlgebra P E] (m : ℕ) (y : Fin m → E) (R : Subalgebra P E), (∀ a, ‖y a‖ ≤ 1 ∧ y a ∈ R) →
    (∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) →
    (∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ ‖MvPolynomial.aeval y G‖) →
    (∀ x ∈ R, x ≠ 0 → ∃ G : MvPolynomial (Fin m) P, ‖x - MvPolynomial.aeval y G‖ < ‖x‖) →
    ∀ x ∈ R, x ∈ closure (IntermediateField.adjoin P (Set.range y) : Set E) →
      ∀ ε : ℝ, 0 < ε → ∃ G : MvPolynomial (Fin m) P, ‖x - MvPolynomial.aeval y G‖ < ε

def HullEndomorphism : Prop := ForAllFibrations k fun _ _ η Ψ => ConnectedComponents η Ψ → IsAttracting Ψ → ∀ hv, GeneratesAlgebra Ψ hv →
  ∃ H : Hull η Ψ, H.hv = hv

def ExistsHull : Prop := ForAllFibrations k fun {L P _ _ _ _ _ m} B _ η Ψ => Algebra.EssFiniteType B L →
  JacobianCondition Ψ → ConnectedComponents η Ψ →
  ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (i : P →ₐ[k] Q), LargeAction k Q → iso i →
    Cardinal.mk (MvPowerSeries (Fin m) P) < Cardinal.mk (residue Q) → ∀ Ψ' : L →ₐ[k] MvPowerSeries (Fin m) Q,
      (∀ h, Ψ' h = map (i : P →+* Q) (Ψ h)) → Nonempty (Hull (i.comp η) Ψ')

def hullPoints : Prop := ForAllFibrations k fun {L P _ _ _ _ _ m} B y η Ψ => ∀ H : Hull η Ψ,
  IsFibration B y η H.ex ∧
  (∀ (r : ℕ) (c : Fin r → P) (h : Fin r → L), supNorm (∑ s, c s • Ψ (h s)) = supNorm (∑ s, c s • H.ex (h s))) ∧
  (∀ b : Fin m → P, (∀ l, ‖b l‖ ≤ 1) → ∃ (g : P ≃ₐ[k] P) (Ψb : L →ₐ[k] MvPowerSeries (Fin m) P),
    MemValueGroupHull B η Ψ g ∧ (∀ h, g (η h) = evalAt b (H.ex h)) ∧
    (∀ h, Ψb h = GlobalFrames.comparison (fun l => C (b l) + X l) (H.ex h)) ∧ IsFibration B y ((g : P →ₐ[k] P).comp η) Ψb) ∧
  (∀ g : P ≃ₐ[k] P, MemValueGroup g → (∀ b ∈ B, g (η b) = η b) →
    ((∃ b : Fin m → P, (∀ l, ‖b l‖ ≤ 1) ∧ ∀ h, g (η h) = evalAt b (H.ex h)) ↔ MemValueGroupHull B η Ψ g)) ∧
  ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (i : P →ₐ[k] Q), iso i →
    ∀ Ψ' : L →ₐ[k] MvPowerSeries (Fin m) Q, (∀ h, Ψ' h = map (i : P →+* Q) (Ψ h)) →
      ∃ H' : Hull (i.comp η) Ψ', (∀ l, H'.hv l = map (i : P →+* Q) (H.hv l)) ∧
        ∀ h, H'.ex h = map (i : P →+* Q) (H.ex h)

end Desingularization.SemistableReduction.RegularModels.HullDynamics
