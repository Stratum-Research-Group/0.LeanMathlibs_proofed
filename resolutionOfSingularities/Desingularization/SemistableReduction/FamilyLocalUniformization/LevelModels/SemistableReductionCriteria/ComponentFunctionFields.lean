import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.ComponentwiseSemistableReduction
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModel
open AlgebraicGeometry CategoryTheory
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

structure ModelOfFunctionField (S : Scheme.{u}) [IsIntegral S] (k K : Type u) [Field k] [Field K] [Algebra k K] where
  φ : S.functionField →+* K
  bij : Function.Bijective φ
  kin : ∀ (x : S) (c : k), ∃ a : S.presheaf.stalk x, φ ((Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField x).hom a) = algebraMap k K c

noncomputable def ModelOfFunctionField.stalkSubalgebra {S : Scheme.{u}} [IsIntegral S] {k K : Type u} [Field k] [Field K] [Algebra k K]
    (M : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField S k K) (x : S) : Subalgebra k K :=
  Algebra.adjoin k (Set.range fun a : S.presheaf.stalk x => M.φ ((Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField x).hom a))

noncomputable def ModelOfFunctionField.toModelSpace {S : Scheme.{u}} [IsIntegral S] {k K : Type u} [Field k] [Field K] [Algebra k K]
    (M : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField S k K) : Desingularization.LogRegularModels.Model k K := Set.range M.stalkSubalgebra

noncomputable def ModelOfFunctionField.baseFunction {Z : Scheme.{u}} [IsIntegral Z] {k K : Type u} [Field k] [Field K] [Algebra k K]
    (M : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField Z k K) {O' : Type u} [CommRing O'] (pz : Z ⟶ Spec (CommRingCat.of O')) (y : O') : K :=
  M.φ ((Z.presheaf.germ ⊤ (genericPoint Z) trivial).hom
    (pz.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of O')).inv.hom y)))

def EssFiniteTypeRingHom {k O' : Type u} [Field k] [CommRing O'] (κ : k →+* O') : Prop :=
  ∃ t : Finset O', ∀ y : O', ∃ a ∈ Subring.closure (Set.range κ ∪ (t : Set O')),
    ∃ b ∈ Subring.closure (Set.range κ ∪ (t : Set O')), IsUnit b ∧ y * b = a

def ComponentFunctionFieldCorrespondence {k : Type u} [Field k] {O : Type u} [CommRing O] [Algebra k O] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround k)
    {X₀ : Scheme.{u}} (f : X₀ ⟶ Spec (CommRingCat.of O)) (O' : Type u) [CommRing O'] [IsLocalRing O'] [Algebra O O']
    (j : O' →+* g.Eb) (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (X : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)) (L : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)) : Prop :=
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
    ∀ i, ∀ T ∈ Desingularization.SemistableReduction.SchemeModels.normalization (M i).toModelSpace, ∃ R ∈ X i, T = (L i).comapSubalgebra R

def ExistsComponentFunctionFieldForms : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [IsAlgClosed k] [CharP k p]
    (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra k O] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround k) (ι : O →ₐ[k] g.Eb),
    Algebra.EssFiniteType k O → Desingularization.SemistableReduction.LevelSubrings.IsGroundOf O g ι → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE →
    ∀ (X₀ : Scheme.{u}) (f : X₀ ⟶ Spec (CommRingCat.of O))
      [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [Flat f],
      Smooth (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))))) →
      ∃ (h : ℕ) (K : Fin h → Type u) (_ : ∀ i, Field (K i)) (_ : ∀ i, Algebra g.Eb (K i))
        (X : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)) (L₁ : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)),
        (∀ i, Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g (K i)) ∧ (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (X i)) ∧
        (∀ i, ∀ R ∈ X i, ¬ Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g (K i)) R) ∧
        ∀ (L₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (L : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)), (∀ i, L₁ i ≤ L i) → (∀ i, (L i).toDiscretelyValuedSubfield = L₀) →
          ∀ (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] (j : O' →+* g.Eb),
            Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsValuationRingOfDiscretelyValuedSubfield g ι L₀ O' j → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ComponentFunctionFieldCorrespondence g f O' j h K X L

def ExistsSemistableBlowupOfIntegral : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [IsAlgClosed k] [CharP k p]
    (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] (κ : k →+* O')
    (Z : Scheme.{u}) [IsIntegral Z] (pz : Z ⟶ Spec (CommRingCat.of O'))
    [IsSeparated pz] [LocallyOfFiniteType pz] [QuasiCompact pz]
    (Ks : Type u) [Field Ks] [Algebra k Ks] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField Z k Ks) (ϖs : Ks)
    (𝒳 : Desingularization.LogRegularModels.Model k Ks) (𝔰 : Desingularization.LogRegularModels.IdealSheaf k Ks) (N : ℕ) (e : Z.IdealSheafData),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EssFiniteTypeRingHom κ → (∀ c : k, M.baseFunction pz (κ c) = algebraMap k Ks c) →
    Desingularization.LogRegularModels.IsNormalVariety 𝒳 → Desingularization.LogRegularModels.IsCoherentIdeal 𝒳 𝔰 → (∀ S ∈ 𝒳, ϖs ^ N ∈ 𝔰 S) →
    (∀ S ∈ Desingularization.LogRegularModels.normalizedBlowup 𝒳 𝔰, Desingularization.SemistableReduction.LevelSubrings.IsSemistableAt ϖs S) → (∀ T ∈ Desingularization.SemistableReduction.SchemeModels.normalization M.toModelSpace, T ∈ 𝒳) →
    (∃ ϖ' : O', Irreducible ϖ' ∧ M.baseFunction pz ϖ' = ϖs) → ϖs ≠ 0 →
    (∀ x : Z, pz x ≠ IsLocalRing.closedPoint O' → IsIntegrallyClosed (M.stalkSubalgebra x)) →
    (∀ y ∈ e.support, pz y = IsLocalRing.closedPoint O') →
    ∃ (b : Z.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ Z), b ≤ e ∧ Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π b ∧
      (∀ y ∈ b.support, pz y = IsLocalRing.closedPoint O') ∧ Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsStrictlySemistable (π ≫ pz)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
