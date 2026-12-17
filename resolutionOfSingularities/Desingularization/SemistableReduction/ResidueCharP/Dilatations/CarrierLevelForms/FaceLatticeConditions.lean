import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.VerticalResolutionFromStability
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.FaceCutOut
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

def ExistsSaturatedLatticeOfFace : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (B : Subfield g.Eb) (L : DiscreteSubfieldOver g B) (r m : ℕ) (t : Fin m → Fin r → g.Ebˣ), (m = 0 → r = 0) →
    ∀ F', IsFace L t F' →
    ∃ (r' : ℕ) (lam : (Fin r → ℤ) → (Fin r' → ℤ)) (Q : AddSubmonoid (Fin r' → ℤ)),
      Q.FG ∧ (∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q) ∧ AddSubgroup.closure (Q : Set (Fin r' → ℤ)) = ⊤ ∧
      (∀ q ∈ F', lam q.2 ∈ Q) ∧ (∀ a ∈ Q, ∃ q ∈ F', lam q.2 = a) ∧
      (∀ q ∈ F', ∀ q' ∈ F', lam (q.2 + q'.2) = lam q.2 + lam q'.2) ∧
      (∀ q ∈ F', ∀ q' ∈ F', lam q.2 = lam q'.2 → q.2 = q'.2)

def ExistsCharacterOfQuasiMultiplicative : Prop :=
  ∀ (G : Type u) [CommGroup G] (C : Subgroup G) (r' : ℕ) (Q : AddSubmonoid (Fin r' → ℤ)) (χ : (Fin r' → ℤ) → G),
    AddSubgroup.closure (Q : Set (Fin r' → ℤ)) = ⊤ → (∀ b ∈ Q, ∀ b' ∈ Q, ∃ c ∈ C, χ (b + b') = c * χ b * χ b') →
    ∃ eb : Fin r' → G, ∀ b ∈ Q, ∃ c ∈ C, χ b = c * ∏ i, eb i ^ b i

def NonUnitMemFacePrime : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (A' : Subalgebra L.valuation.integer L.FormField) (r s m : ℕ) (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → L.FormFieldˣ) (z : Fin s → L.FormField),
    IsLogChartWith L A' t e z → ∀ ξ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A',
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span ξ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ ∩ monomialsAtPoint L ξ) →
      ∀ x : logChartAlgebra L t e z, (x : L.FormField) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ → x ∈ faceComplementIdeal L t e z (unitFace L t e ξ)

def ResidueTermsLinearIndependent : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (A' : Subalgebra L.valuation.integer L.FormField) (r s m : ℕ) (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → L.FormFieldˣ) (z : Fin s → L.FormField),
    IsLogChartWith L A' t e z → ∀ ξ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A', IsInClosedFiber L ξ →
    (∀ x : logChartAlgebra L t e z, (x : L.FormField) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ → x ∈ faceComplementIdeal L t e z (unitFace L t e ξ)) →
    ∀ (K' : Type u) [Field K'] [Algebra kk K'] (ρ : ξ →+* K'), IsResidueMap L ξ ρ →
    ∀ (ι : Type) (q : ι → L.E × (Fin r → ℤ)) (β : ι → (Fin s ⊕ Fin 0) →₀ ℕ) (f : ι → ξ),
      (∀ i, q i ∈ unitFace L t e ξ) → Function.Injective (fun i => ((q i).2, β i)) →
      (∀ i, (f i : L.FormField) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e (q i) * (β i).prod fun j n => Sum.elim z (Fin.elim0 : Fin 0 → L.FormField) j ^ n) →
      LinearIndependent kk (fun i => ρ (f i))

end Desingularization.SemistableReduction.LevelIdeals
