import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.DiscreteSubfieldReduction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationAxioms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
open AlgebraicGeometry CategoryTheory
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

structure ValuedFunctionFieldModel (S : Scheme.{u}) [IsIntegral S] {k : Type u} [Field k] (vk : Valuation k ℝ≥0) (K : Type u) [Field K] [Algebra k K] where
  φ : S.functionField →+* K
  bij : Function.Bijective φ
  kin : ∀ (x : S) (c : vk.integer), ∃ a : S.presheaf.stalk x, φ ((Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField x).hom a) = algebraMap k K (c : k)

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {K : Type u} [Field K] [Algebra k K]

noncomputable def ValuedFunctionFieldModel.stalkSubalgebra {S : Scheme.{u}} [IsIntegral S] (M : ValuedFunctionFieldModel S vk K) (x : S) : Subalgebra vk.integer K :=
  Algebra.adjoin vk.integer (Set.range fun a : S.presheaf.stalk x => M.φ ((Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField x).hom a))

noncomputable def ValuedFunctionFieldModel.stalkSpace {S : Scheme.{u}} [IsIntegral S] (M : ValuedFunctionFieldModel S vk K) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace vk K := Set.range M.stalkSubalgebra

noncomputable def ValuedFunctionFieldModel.baseFunction {Z : Scheme.{u}} [IsIntegral Z] (M : ValuedFunctionFieldModel Z vk K) {O' : Type u} [CommRing O']
    (pz : Z ⟶ Spec (CommRingCat.of O')) (y : O') : K :=
  M.φ ((Z.presheaf.germ ⊤ (genericPoint Z) trivial).hom (pz.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of O')).inv.hom y)))

def normalizationSpace (W : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace vk K) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace vk K :=
  {R' | ∃ R ∈ W, R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization R) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R' R}

def NormalizationFiniteIn (vk : Valuation k ℝ≥0) (K : Type u) [Field K] [Algebra k K] : Prop :=
  ∀ A : Subalgebra vk.integer K, A.FG → Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsFractionSubalgebra A →
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A) ∧ ∃ T : Set K, T.Finite ∧ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A T

end

structure IntegralClosureProperties {k : Type u} [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (K : Type u) [Field K] [Algebra k K] : Prop where
  base : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk
  iclVal : ∀ {R : Subalgebra vk.integer K} {I : Set K} {f : K},
    f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I ↔ ∀ O, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsValuationSubalgebra O → R ≤ O → f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span O I
  iclSpan : ∀ {R : Subalgebra vk.integer K} {I : Set K},
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R I) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I ∧
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R I ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I
  iclLoc : ∀ {A R : Subalgebra vk.integer K} {I : Set K}, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalizationOf A R →
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A I)
  nf : NormalizationFiniteIn vk K

def IsComponentDecompositionOfBaseChange {kk : Type u} [Field kk] {O : Type u} [CommRing O] (g : RankOneBase kk)
    {X₀ : Scheme.{u}} (f : X₀ ⟶ Spec (CommRingCat.of O)) (O' : Type u) [CommRing O'] [IsLocalRing O'] [Algebra O O']
    (j : O' →+* g.Eb) (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (X : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)) (F : ∀ i, FunctionFieldFormOverFracField g (K i)) : Prop :=
  IsLocallyNoetherian (Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) ∧
  ∃ (q : Fin h → (Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap O O')))).IdealSheafData)
    (_ : ∀ i, IsIntegral (q i).subscheme) (M : ∀ i, ValuedFunctionFieldModel (q i).subscheme (F i).valuation (F i).FormField)
    (κ : ∀ i, O' ≃+* (F i).valuation.integer),
    (⨅ i, q i) = ⊥ ∧
    (∀ i (y : O'), (((κ i y : (F i).valuation.integer) : (F i).E) : g.Eb) = j y) ∧
    (∀ i (y : O'), (M i).baseFunction ((q i).subschemeι ≫
      Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) y = algebraMap (F i).E (F i).FormField (κ i y : (F i).E)) ∧
    (∃ ϖ' : O', Irreducible ϖ' ∧ ∀ i, (M i).baseFunction ((q i).subschemeι ≫
      Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) ϖ' = (F i).uniformizerForm) ∧
    (∀ i, ∀ y ∈ ((⨅ (l : Fin h) (_ : l ≠ i), q l).comap (q i).subschemeι).support,
      Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O'))) ((q i).subschemeι y) =
        IsLocalRing.closedPoint O') ∧
    (∀ i, ∀ x : (q i).subscheme, Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O')))
      ((q i).subschemeι x) ≠ IsLocalRing.closedPoint O' → IsIntegrallyClosed ((M i).stalkSubalgebra x)) ∧
    ∀ i, ∀ T ∈ normalizationSpace (M i).stalkSpace, T ∈ (F i).formSpace (X i)

def ExistsSemistableBlowupOfIntegral : Prop :=
  ∀ (k : Type u) [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
    (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] (κ : O' ≃+* vk.integer)
    (Z : Scheme.{u}) [IsIntegral Z] (pz : Z ⟶ Spec (CommRingCat.of O'))
    [IsSeparated pz] [LocallyOfFiniteType pz] [QuasiCompact pz]
    (Ks : Type u) [Field Ks] [Algebra k Ks] (M : ValuedFunctionFieldModel Z vk Ks) (ϖs : Ks)
    (𝒳 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace vk Ks) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk Ks) (N : ℕ) (e : Z.IdealSheafData),
    IntegralClosureProperties vk Ks → (∀ y : O', M.baseFunction pz y = algebraMap k Ks (κ y : k)) →
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety 𝒳 → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf 𝒳 𝔰 → (∀ S ∈ 𝒳, ϖs ^ N ∈ 𝔰 S) → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup 𝒳 𝔰) →
    (∀ S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup 𝒳 𝔰, IsRegularAndSemistableAt ϖs S) → (∀ T ∈ normalizationSpace M.stalkSpace, T ∈ 𝒳) →
    (∃ ϖ' : O', Irreducible ϖ' ∧ M.baseFunction pz ϖ' = ϖs) → ϖs ≠ 0 →
    (∀ x : Z, pz x ≠ IsLocalRing.closedPoint O' → IsIntegrallyClosed (M.stalkSubalgebra x)) →
    (∀ y ∈ e.support, pz y = IsLocalRing.closedPoint O') →
    ∃ (b : Z.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ Z), b ≤ e ∧ Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π b ∧
      (∀ y ∈ b.support, pz y = IsLocalRing.closedPoint O') ∧ Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsStrictlySemistable (π ≫ pz)

end Desingularization.SemistableReduction.LevelIdeals
