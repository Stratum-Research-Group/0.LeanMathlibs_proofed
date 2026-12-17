import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.RegularFunctionFieldModels
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.IdealOperationsDefinedOver
open AlgebraicGeometry CategoryTheory
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

namespace NormalizedClosureChart

noncomputable def sectionToField {G X₀ : Scheme.{u}} [IsIntegral G] (ψ : G ⟶ X₀) {K : Type u} [Field K] (φ : G.functionField →+* K)
    (U : X₀.Opens) (hU : ψ (genericPoint G) ∈ U) (a : Γ(X₀, U)) : K :=
  φ ((ψ.stalkMap (genericPoint G)).hom ((X₀.presheaf.germ U (ψ (genericPoint G)) hU).hom a))

noncomputable def chart {k : Type u} [Field k] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround k) {G X₀ : Scheme.{u}} [IsIntegral G] (ψ : G ⟶ X₀) {K : Type u} [Field K] [Algebra g.Eb K]
    (φ : G.functionField →+* K) (U : X₀.Opens) (hU : ψ (genericPoint G) ∈ U) : Subalgebra g.vE.integer K :=
  Algebra.adjoin g.vE.integer (Set.range (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.sectionToField ψ φ U hU))

def normalizedClosureOfImage {k : Type u} [Field k] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround k) {G X₀ : Scheme.{u}} [IsIntegral G] (ψ : G ⟶ X₀) {K : Type u} [Field K] [Algebra g.Eb K]
    (φ : G.functionField →+* K) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K :=
  {R | ∃ (U : X₀.affineOpens) (hU : ψ (genericPoint G) ∈ (U : X₀.Opens)), R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.chart g ψ φ U hU))}

end NormalizedClosureChart

def BaseChangeComponentsAreLevelModels {k : Type u} [Field k] {O : Type u} [CommRing O] [Algebra k O] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround k)
    {X₀ : Scheme.{u}} (f : X₀ ⟶ Spec (CommRingCat.of O)) (O' : Type u) [CommRing O'] [IsLocalRing O'] [Algebra O O']
    (j : O' →+* g.Eb) (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (𝒜 : ∀ i, Set (Subalgebra g.vE.integer (K i))) (L : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)) : Prop :=
  IsLocallyNoetherian (Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) ∧
  ∃ (q : Fin h → (Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap O O')))).IdealSheafData)
    (_ : ∀ i, IsIntegral (q i).subscheme) (M : ∀ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField (q i).subscheme k (L i).formField),
    (⨅ i, q i) = ⊥ ∧ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EssFiniteTypeRingHom ((algebraMap O O').comp (algebraMap k O)) ∧
    (∀ i (c : k), (M i).baseFunction ((q i).subschemeι ≫
      Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) (algebraMap O O' (algebraMap k O c)) =
        algebraMap k (L i).formField c) ∧
    (∀ i (y : O'), (L i).incl ((M i).baseFunction ((q i).subschemeι ≫
      Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) y) = algebraMap g.Eb (K i) (j y)) ∧
    (∃ ϖ' : O', Irreducible ϖ' ∧ ∀ i, (M i).baseFunction ((q i).subschemeι ≫
      Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) ϖ' = (L i).formUniformizer) ∧
    (∀ i, ∀ y ∈ ((⨅ (l : Fin h) (_ : l ≠ i), q l).comap (q i).subschemeι).support,
      Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O'))) ((q i).subschemeι y) =
        IsLocalRing.closedPoint O') ∧
    (∀ i, ∀ x : (q i).subscheme, Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O')))
      ((q i).subschemeι x) ≠ IsLocalRing.closedPoint O' → IsIntegrallyClosed ((M i).stalkSubalgebra x)) ∧
    ∀ i, ∀ x : (q i).subscheme, ∃ A ∈ 𝒜 i, (M i).stalkSubalgebra x ∈ Desingularization.LogRegularModels.spec ((L i).comapSubalgebra A)

theorem componentFunctionFieldCorrespondence_of_levelModels {k : Type u} [Field k] {O : Type u} [CommRing O] [Algebra k O] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround k)
    {X₀ : Scheme.{u}} (f : X₀ ⟶ Spec (CommRingCat.of O)) (O' : Type u) [CommRing O'] [IsLocalRing O'] [Algebra O O']
    (j : O' →+* g.Eb) (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (𝒜 : ∀ i, Set (Subalgebra g.vE.integer (K i))) (X : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)) (L : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i))
    (hD : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.BaseChangeComponentsAreLevelModels g f O' j h K 𝒜 L)
    (hN : ∀ i, ∀ A ∈ 𝒜 i, ∀ T ∈ Desingularization.SemistableReduction.SchemeModels.normalization (Desingularization.LogRegularModels.spec ((L i).comapSubalgebra A)), ∃ R ∈ X i, T = (L i).comapSubalgebra R) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ComponentFunctionFieldCorrespondence g f O' j h K X L := by
  obtain ⟨hno, q, hint, M, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hD
  refine ⟨hno, q, hint, M, h1, h2, h3, h4, h5, h6, h7, fun i T hT => ?_⟩
  obtain ⟨R, ⟨x, rfl⟩, hT1, hT2⟩ := hT
  obtain ⟨A, hA, hx⟩ := h8 i x
  exact hN i A hA T ⟨_, hx, hT1, hT2⟩

def ChartsFGWithFractionField : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [IsAlgClosed k] [CharP k p]
    (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra k O] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround k) (ι : O →ₐ[k] g.Eb),
    Algebra.EssFiniteType k O → Desingularization.SemistableReduction.LevelSubrings.IsGroundOf O g ι → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE →
    ∀ (X₀ : Scheme.{u}) (f : X₀ ⟶ Spec (CommRingCat.of O))
      [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [Flat f]
      (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
      (G : Fin h → Scheme.{u}) [∀ i, IsIntegral (G i)] (Mg : ∀ i, Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel (G i) g.Eb (K i))
      (γ : ∀ i, G i ⟶ Limits.pullback f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb)))),
      (∀ i, Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g (K i)) → IsIso (Limits.Sigma.desc γ) →
      (∀ i, (Mg i).s = γ i ≫ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb)))) →
      (∀ i x, IsIntegrallyClosed ((Mg i).stalkSubalgebra x)) →
      ∀ i (U : X₀.affineOpens) (hU : (γ i ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb)))) (genericPoint (G i)) ∈ (U : X₀.Opens)),
        (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.chart g (γ i ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb)))) (Mg i).φ U hU).FG ∧
        Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FractionFieldEq (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.chart g (γ i ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb)))) (Mg i).φ U hU)

def NormalizedClosureIsVariety : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [IsAlgClosed k] [CharP k p]
    (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra k O] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround k) (ι : O →ₐ[k] g.Eb),
    Algebra.EssFiniteType k O → Desingularization.SemistableReduction.LevelSubrings.IsGroundOf O g ι → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE →
    ∀ (X₀ : Scheme.{u}) (f : X₀ ⟶ Spec (CommRingCat.of O))
      [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [Flat f]
      (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
      (G : Fin h → Scheme.{u}) [∀ i, IsIntegral (G i)] (Mg : ∀ i, Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel (G i) g.Eb (K i))
      (γ : ∀ i, G i ⟶ Limits.pullback f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb)))),
      (∀ i, Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g (K i)) → IsIso (Limits.Sigma.desc γ) →
      (∀ i, (Mg i).s = γ i ≫ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb)))) →
      (∀ i x, IsIntegrallyClosed ((Mg i).stalkSubalgebra x)) →
      ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.normalizedClosureOfImage g (γ i ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb)))) (Mg i).φ)

def HorizontalPointsAreStalksOfComponents : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [IsAlgClosed k] [CharP k p]
    (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra k O] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround k) (ι : O →ₐ[k] g.Eb),
    Algebra.EssFiniteType k O → Desingularization.SemistableReduction.LevelSubrings.IsGroundOf O g ι → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE →
    ∀ (X₀ : Scheme.{u}) (f : X₀ ⟶ Spec (CommRingCat.of O))
      [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [Flat f]
      (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
      (G : Fin h → Scheme.{u}) [∀ i, IsIntegral (G i)] (Mg : ∀ i, Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel (G i) g.Eb (K i))
      (γ : ∀ i, G i ⟶ Limits.pullback f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb)))),
      (∀ i, Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g (K i)) → IsIso (Limits.Sigma.desc γ) →
      (∀ i, (Mg i).s = γ i ≫ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb)))) →
      (∀ i x, IsIntegrallyClosed ((Mg i).stalkSubalgebra x)) →
      ∀ i, ∀ R ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.normalizedClosureOfImage g (γ i ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb)))) (Mg i).φ, ¬ Desingularization.SemistableReduction.LevelSubrings.IsVertical g R →
        ∃ x : G i, (R : Set (K i)) = ((Mg i).stalkSubalgebra x : Set (K i))

def NormalizationDescendsToLevels : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE →
    ∀ (K : Type u) [Field K] [Algebra g.Eb K] (A : Subalgebra g.vE.integer K), A.FG → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FractionFieldEq A →
      Desingularization.SemistableReduction.LevelSubrings.ForAllLargeForms fun L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K => ∀ T ∈ Desingularization.SemistableReduction.SchemeModels.normalization (Desingularization.LogRegularModels.spec (L.comapSubalgebra A)),
        ∃ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A), T = L.comapSubalgebra R

def EventuallyBaseChangeComponentsAreLevelModels : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [IsAlgClosed k] [CharP k p]
    (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra k O] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround k) (ι : O →ₐ[k] g.Eb),
    Algebra.EssFiniteType k O → Desingularization.SemistableReduction.LevelSubrings.IsGroundOf O g ι → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE →
    ∀ (X₀ : Scheme.{u}) (f : X₀ ⟶ Spec (CommRingCat.of O))
      [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [Flat f]
      (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
      (G : Fin h → Scheme.{u}) [∀ i, IsIntegral (G i)] (Mg : ∀ i, Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel (G i) g.Eb (K i))
      (γ : ∀ i, G i ⟶ Limits.pullback f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb)))),
      (∀ i, Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g (K i)) → IsIso (Limits.Sigma.desc γ) →
      (∀ i, (Mg i).s = γ i ≫ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb)))) →
      (∀ i x, IsIntegrallyClosed ((Mg i).stalkSubalgebra x)) →
      ∃ (𝒜 : ∀ i, Set (Subalgebra g.vE.integer (K i))) (L₁ : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)), (∀ i, (𝒜 i).Finite) ∧
        (∀ i, ∀ A ∈ 𝒜 i, ∃ (U : X₀.affineOpens) (hU : (γ i ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb)))) (genericPoint (G i)) ∈ (U : X₀.Opens)),
          A = Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.chart g (γ i ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb)))) (Mg i).φ U hU) ∧
        ∀ (L₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (L : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)), (∀ i, L₁ i ≤ L i) → (∀ i, (L i).toDiscretelyValuedSubfield = L₀) →
          ∀ (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] (j : O' →+* g.Eb),
            Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsValuationRingOfDiscretelyValuedSubfield g ι L₀ O' j → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.BaseChangeComponentsAreLevelModels g f O' j h K 𝒜 L

theorem existsIntegralModelsOfComponents_of_formsDirected (hdir : _root_.Desingularization.SemistableReduction.LevelSubrings.FormsDirected.{u}) (h1 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartsFGWithFractionField.{u}) (h2 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureIsVariety.{u}) (h3 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HorizontalPointsAreStalksOfComponents.{u}) (h4 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationDescendsToLevels.{u}) (h5 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyBaseChangeComponentsAreLevelModels.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsIntegralModelsOfComponents.{u} := by
  intro p _ k _ _ _ O _ _ _ _ g ι hft hg hR X₀ f _ _ _ _ h K _ _ G _ Mg γ hF hiso hs hn
  obtain ⟨𝒜, L₁, hfin, hch, hD⟩ := h5 p k O g ι hft hg hR X₀ f h K G Mg γ hF hiso hs hn
  have hd := fun i => (hdir k g (K i)).1
  have hev : ∀ i, Desingularization.SemistableReduction.LevelSubrings.ForAllLargeForms fun L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i) => ∀ A ∈ 𝒜 i, ∀ T ∈ Desingularization.SemistableReduction.SchemeModels.normalization (Desingularization.LogRegularModels.spec (L.comapSubalgebra A)),
      ∃ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A), T = L.comapSubalgebra R := fun i =>
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForAllLargeForms.forall_mem_of_finite ⟨L₁ i⟩ (hd i) (hfin i) fun A hA => by
      obtain ⟨U, hU, rfl⟩ := hch i A hA
      obtain ⟨hfg, hfr⟩ := h1 p k O g ι hft hg hR X₀ f h K G Mg γ hF hiso hs hn i U hU
      exact h4 p k g hR (K i) _ hfg hfr
  choose L₂ hL₂ using hev
  choose L₃ hL₃ using fun i => hd i (L₁ i) (L₂ i)
  refine ⟨fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.normalizedClosureOfImage g (γ i ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb)))) (Mg i).φ, L₃,
    h2 p k O g ι hft hg hR X₀ f h K G Mg γ hF hiso hs hn, h3 p k O g ι hft hg hR X₀ f h K G Mg γ hF hiso hs hn,
    fun L₀ L hle hlev O' _ _ _ _ j hj => ?_⟩
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.componentFunctionFieldCorrespondence_of_levelModels g f O' j h K 𝒜 _ L (hD L₀ L (fun i => (hL₃ i).1.trans (hle i)) hlev O' j hj) fun i A hA T hT => ?_
  obtain ⟨R, hR1, hR2⟩ := hL₂ i (L i) ((hL₃ i).2.trans (hle i)) A hA T hT
  obtain ⟨U, hU, rfl⟩ := hch i A hA
  exact ⟨R, ⟨U, hU, hR1⟩, hR2⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
