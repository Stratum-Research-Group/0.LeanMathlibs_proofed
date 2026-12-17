import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.BaseChangeComponents
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableComponents
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationAxioms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open AlgebraicGeometry CategoryTheory
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

def DiscreteFormAlgebraHypotheses : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk), Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE →
    ∀ (K : Type u) [Field K] [Algebra g.Eb K], IsFunctionField g K → ∀ F : FunctionFieldFormOverFracField g K, IntegralClosureProperties F.valuation F.FormField

def ExistsNormalizedComponentModels : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p]
    (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (g : RankOneBase kk) (ι : O →+* g.Eb),
    IsRankOneBaseFor O g ι → Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE →
    ∀ (X₀ : Scheme.{u}) (f : X₀ ⟶ Spec (CommRingCat.of O))
      [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [Flat f],
      Smooth (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))))) →
      ∃ (h : ℕ) (K : Fin h → Type u) (_ : ∀ i, Field (K i)) (_ : ∀ i, Algebra g.Eb (K i))
        (X : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)) (F₁ : ∀ i, FunctionFieldFormOverFracField g (K i)),
        (∀ i, IsFunctionField g (K i)) ∧ (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (X i)) ∧
        (∀ i, ∀ R ∈ X i, ¬ IsVertical g R → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g (K i)) R) ∧
        ∀ (L₀ : DiscreteSubfieldOverFracField g) (F : ∀ i, FunctionFieldFormOverFracField g (K i)), (∀ i, F₁ i ≤ F i) → (∀ i, (F i).toDiscreteSubfieldOver = L₀) →
          ∀ (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] (j : O' →+* g.Eb),
            IsValuationRingOfDiscreteSubfield g ι L₀ O' j → IsComponentDecompositionOfBaseChange g f O' j h K X F

theorem existsFormWithSemistableComponents_of_componentModels (h1 : ExistsNormalizedComponentModels.{u}) (hB : DiscreteFormAlgebraHypotheses.{u}) (h2 : ExistsSemistableBlowupOfIntegral.{u}) : ExistsFormWithSemistableComponents.{u} := by
  intro p _ kk _ _ _ O _ _ _ g ι hg hR hK X₀ f _ _ _ _ hsm
  obtain ⟨h, K, iF, iA, X, F₁, hF, hV, hG, hD⟩ := h1 p kk O g ι hg hR X₀ f hsm
  obtain ⟨L₀, F, 𝔰, N, hle, hlev, h3, hN, hnv, hSS⟩ := hK h K X hF hV hG F₁
  refine ⟨L₀, fun O' _ _ _ _ j hj => ?_⟩
  obtain ⟨hno, q, hint, M, κ, hq, -, hfn, ⟨ϖ', hϖ, hϖi⟩, hmeet, hnor, hpts⟩ := hD L₀ F hle hlev O' j hj
  have hne : ∀ i, (F i).uniformizerForm ≠ 0 := fun i =>
    (map_ne_zero (algebraMap (F i).E (F i).FormField)).2 fun h0 => (F i).ne (congrArg Subtype.val h0)
  have key := fun i => h2 (F i).E (F i).valuation O' (κ i) (q i).subscheme ((q i).subschemeι ≫
      Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) (F i).FormField (M i) (F i).uniformizerForm ((F i).formSpace (X i)) (𝔰 i) N
      ((⨅ (l : Fin h) (_ : l ≠ i), q l).comap (q i).subschemeι) (hB p kk g hR (K i) (hF i) (F i)) (hfn i) (h3 i).2.1 (h3 i).2.2 (hN i) (hnv i) (hSS i)
      (hpts i) ⟨ϖ', hϖ, hϖi i⟩ (hne i) (hnor i) (hmeet i)
  choose b W π hb1 hb2 hb3 hb4 using key
  exact ⟨hno, h, q, b, W, π, hq, hb1, hb2, hb3, hb4⟩

theorem semistableReductionOfBlowup_of_semistableBlowupOfIntegral (hB1 : DiscreteSubfieldRingIsLocalizationOfIntegralClosure.{u}) (hS : ExistsNormalizedComponentModels.{u}) (hB : DiscreteFormAlgebraHypotheses.{u}) (hI : ExistsSemistableBlowupOfIntegral.{u}) : SemistableReductionOfBlowupOverFracField.{u} :=
  semistableReductionOfBlowup_of_formWithSemistableComponents hB1 (existsFormWithSemistableComponents_of_componentModels hS hB hI)

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
