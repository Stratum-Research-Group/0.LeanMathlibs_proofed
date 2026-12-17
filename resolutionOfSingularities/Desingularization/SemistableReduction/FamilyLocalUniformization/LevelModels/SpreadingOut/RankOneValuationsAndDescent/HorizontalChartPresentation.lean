import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EtaleConstantsOverAffineLine
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.GoodChartOverValuationRing
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

def GoodOnHorizontalChartOfPresentation : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K)
    (B : Subalgebra g.vE.integer K) (c d : ℕ) (ys : Fin c → L.formField) (Ws : Fin d → L.formField)
    (hB : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsHorizontalChart B c d (L.incl ∘ ys) (L.incl ∘ Ws)) (Sg Ys : Finset L.formField)
    (S : Set (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateSubalgebra g (L.incl ∘ ys) (L.incl ∘ Ws))) (Y : Set B),
    (∀ z ∈ Sg, z ∈ L.familyConstants) →
    (∀ p ∈ S, (p : K) ∈ Subring.closure (L.incl '' ((Sg : Set L.formField) ∪ Set.range ys ∪ Set.range Ws))) →
    (∀ b ∈ Y, ∃ z ∈ Ys, L.incl z = b) → (∀ z ∈ Ys, ∃ b ∈ Y, (b : K) = L.incl z) →
    Subring.closure (Set.range (Subalgebra.inclusion hB.le).toRingHom ∪ Y) = ⊤ →
    (∀ (P₀ : Type u) [CommRing P₀] (i : P₀ →+* Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateSubalgebra g (L.incl ∘ ys) (L.incl ∘ Ws)), Function.Injective i → S ⊆ Set.range i →
      ∃ (B' : Type u) (_ : CommRing B') (t' : P₀ →+* B') (φ : B' →+* B), t'.Etale ∧
        φ.comp t' = (Subalgebra.inclusion hB.le).toRingHom.comp i ∧ Function.Injective φ ∧
        (∀ y ∈ Y, y ∈ Set.range φ) ∧
        ∀ z, φ z ∈ Subring.closure (Set.range ((Subalgebra.inclusion hB.le).toRingHom.comp i) ∪ Y)) →
    ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec B, Desingularization.LogRegularModels.IsLogRegular L.uniformizerIdeal (L.comapSubalgebra R)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
