import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.ComponentModelDefs
import Desingularization.SemistableReduction.GroundFieldChange.SemistableRefinement.NormalComponentDictionary

open AlgebraicGeometry CategoryTheory
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent

def ModelChartIsFGWithFractionField : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk]
    (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (g : RankOneBase kk) [CharZero g.Eb] (ι : O →+* g.Eb),
    IsRankOneBaseFor O g ι → VertexValuationFinitenessAt g.vE →
    ∀ (X₀ : Scheme.{u}) (f : X₀ ⟶ Spec (CommRingCat.of O))
      [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [Flat f]
      (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
      (G : Fin h → Scheme.{u}) [∀ i, IsIntegral (G i)] (Mg : ∀ i, Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel (G i) g.Eb (K i))
      (γ : ∀ i, G i ⟶ Limits.pullback f (Spec.map (CommRingCat.ofHom ι))),
      (∀ i, IsFunctionField g (K i)) → IsIso (Limits.Sigma.desc γ) →
      (∀ i, (Mg i).s = γ i ≫ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom ι))) →
      (∀ i x, IsIntegrallyClosed ((Mg i).stalkSubalgebra x)) →
      ∀ i (U : X₀.affineOpens) (hU : (γ i ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom ι))) (genericPoint (G i)) ∈ (U : X₀.Opens)),
        (NormalizedClosureChart.chart g (γ i ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom ι))) (Mg i).φ U hU).FG ∧
        HasFractionField (NormalizedClosureChart.chart g (γ i ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom ι))) (Mg i).φ U hU)

def IntegralModelIsVariety : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk]
    (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (g : RankOneBase kk) [CharZero g.Eb] (ι : O →+* g.Eb),
    IsRankOneBaseFor O g ι → VertexValuationFinitenessAt g.vE →
    ∀ (X₀ : Scheme.{u}) (f : X₀ ⟶ Spec (CommRingCat.of O))
      [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [Flat f]
      (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
      (G : Fin h → Scheme.{u}) [∀ i, IsIntegral (G i)] (Mg : ∀ i, Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel (G i) g.Eb (K i))
      (γ : ∀ i, G i ⟶ Limits.pullback f (Spec.map (CommRingCat.ofHom ι))),
      (∀ i, IsFunctionField g (K i)) → IsIso (Limits.Sigma.desc γ) →
      (∀ i, (Mg i).s = γ i ≫ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom ι))) →
      (∀ i x, IsIntegrallyClosed ((Mg i).stalkSubalgebra x)) →
      ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (NormalizedClosureChart.normalizedClosure g (γ i ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom ι))) (Mg i).φ)

def HorizontalModelPointsComeFromGenericFiber : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk]
    (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (g : RankOneBase kk) [CharZero g.Eb] (ι : O →+* g.Eb),
    IsRankOneBaseFor O g ι → VertexValuationFinitenessAt g.vE →
    ∀ (X₀ : Scheme.{u}) (f : X₀ ⟶ Spec (CommRingCat.of O))
      [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [Flat f]
      (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
      (G : Fin h → Scheme.{u}) [∀ i, IsIntegral (G i)] (Mg : ∀ i, Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel (G i) g.Eb (K i))
      (γ : ∀ i, G i ⟶ Limits.pullback f (Spec.map (CommRingCat.ofHom ι))),
      (∀ i, IsFunctionField g (K i)) → IsIso (Limits.Sigma.desc γ) →
      (∀ i, (Mg i).s = γ i ≫ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom ι))) →
      (∀ i x, IsIntegrallyClosed ((Mg i).stalkSubalgebra x)) →
      ∀ i, ∀ R ∈ NormalizedClosureChart.normalizedClosure g (γ i ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom ι))) (Mg i).φ, ¬ IsVertical g R →
        ∃ x : G i, (R : Set (K i)) = ((Mg i).stalkSubalgebra x : Set (K i))

def EventuallyNormalizationCommutesWithBaseChange : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb], VertexValuationFinitenessAt g.vE →
    ∀ (K : Type u) [Field K] [Algebra g.Eb K] (A : Subalgebra g.vE.integer K), A.FG → HasFractionField A →
      EventuallyLarge fun L : FunctionFieldFormOverFracField g K => ∀ T ∈ normalizationSpace (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (L.restrictSubalgebra A)),
        ∃ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A), T = L.restrictSubalgebra R

def ExistsFiniteChartsCompatibleWithBaseChange : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk]
    (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (g : RankOneBase kk) [CharZero g.Eb] (ι : O →+* g.Eb),
    IsRankOneBaseFor O g ι → VertexValuationFinitenessAt g.vE →
    ∀ (X₀ : Scheme.{u}) (f : X₀ ⟶ Spec (CommRingCat.of O))
      [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [Flat f]
      (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
      (G : Fin h → Scheme.{u}) [∀ i, IsIntegral (G i)] (Mg : ∀ i, Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel (G i) g.Eb (K i))
      (γ : ∀ i, G i ⟶ Limits.pullback f (Spec.map (CommRingCat.ofHom ι))),
      (∀ i, IsFunctionField g (K i)) → IsIso (Limits.Sigma.desc γ) →
      (∀ i, (Mg i).s = γ i ≫ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom ι))) →
      (∀ i x, IsIntegrallyClosed ((Mg i).stalkSubalgebra x)) →
      ∃ (𝒜 : ∀ i, Set (Subalgebra g.vE.integer (K i))) (L₁ : ∀ i, FunctionFieldFormOverFracField g (K i)), (∀ i, (𝒜 i).Finite) ∧
        (∀ i, ∀ A ∈ 𝒜 i, ∃ (U : X₀.affineOpens) (hU : (γ i ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom ι))) (genericPoint (G i)) ∈ (U : X₀.Opens)),
          A = NormalizedClosureChart.chart g (γ i ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom ι))) (Mg i).φ U hU) ∧
        ∀ (L₀ : DiscreteSubfieldOverFracField g) (L : ∀ i, FunctionFieldFormOverFracField g (K i)), (∀ i, L₁ i ≤ L i) → (∀ i, (L i).toDiscreteSubfieldOver = L₀) →
          ∀ (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] (j : O' →+* g.Eb),
            IsValuationRingOfDiscreteSubfield g ι L₀ O' j → HasComponentModelsFromCharts g f O' j h K 𝒜 L

theorem fiberCondition_of_chart_of_compatibility (hdir : FieldFormsDirectedOverSubfield.{u}) (h1 : ModelChartIsFGWithFractionField.{u}) (h2 : IntegralModelIsVariety.{u}) (h3 : HorizontalModelPointsComeFromGenericFiber.{u}) (h4 : EventuallyNormalizationCommutesWithBaseChange.{u}) (h5 : ExistsFiniteChartsCompatibleWithBaseChange.{u}) : ExistsDictionaryOfNormalComponents.{u} := by
  intro k _ _ _ O _ _ _ g _ ι hg hR X₀ f _ _ _ _ h K _ _ G _ Mg γ hF hiso hs hn
  obtain ⟨𝒜, L₁, hfin, hch, hD⟩ := h5 k O g ι hg hR X₀ f h K G Mg γ hF hiso hs hn
  have hd := fun i => (hdir k g g.F₀ (K i) (isDiscreteAlgebraicBase_baseSubfield g)).1
  have hev : ∀ i, EventuallyLarge fun L : FunctionFieldFormOverFracField g (K i) => ∀ A ∈ 𝒜 i, ∀ T ∈ normalizationSpace (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (L.restrictSubalgebra A)),
      ∃ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A), T = L.restrictSubalgebra R := fun i =>
    EventuallyLarge.forall_of_finite ⟨L₁ i⟩ (hd i) (hfin i) fun A hA => by
      obtain ⟨U, hU, rfl⟩ := hch i A hA
      obtain ⟨hfg, hfr⟩ := h1 k O g ι hg hR X₀ f h K G Mg γ hF hiso hs hn i U hU
      exact h4 k g hR (K i) _ hfg hfr
  choose L₂ hL₂ using hev
  choose L₃ hL₃ using fun i => hd i (L₁ i) (L₂ i)
  refine ⟨fun i => NormalizedClosureChart.normalizedClosure g (γ i ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom ι))) (Mg i).φ, L₃,
    h2 k O g ι hg hR X₀ f h K G Mg γ hF hiso hs hn, h3 k O g ι hg hR X₀ f h K G Mg γ hF hiso hs hn,
    fun L₀ L hle hlev O' _ _ _ _ j hj => ?_⟩
  refine isComponentDecomposition_of_hasComponentModels g f O' j h K 𝒜 _ L (hD L₀ L (fun i => (hL₃ i).1.trans (hle i)) hlev O' j hj) fun i A hA T hT => ?_
  obtain ⟨R, hR1, hR2⟩ := hL₂ i (L i) ((hL₃ i).2.trans (hle i)) A hA T hT
  obtain ⟨U, hU, rfl⟩ := hch i A hA
  exact ⟨R, ⟨U, hU, hR1⟩, hR2⟩

end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
