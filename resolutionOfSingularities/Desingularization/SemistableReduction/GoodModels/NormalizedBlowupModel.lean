import Desingularization.SemistableReduction.GoodModels.KummerBaseChange
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.BlowupStalkSpace
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.DominatingPointOfValuationRing
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.UniqueDominatingPoint
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.StalkSubalgebra
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties

open AlgebraicGeometry CategoryTheory
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero

def ExistsSeparatedModelOfIsSeparated : Prop :=
  ∀ (k : Type u) [Field k] (vk : Valuation k ℝ≥0) (O' : Type u) [CommRing O'] (κ' : O' ≃+* vk.integer)
    (Ks : Type u) [Field Ks] [Algebra k Ks] (Z : Scheme.{u}) [IsIntegral Z] (pz : Z ⟶ Spec (CommRingCat.of O'))
    (MZ : ValuedFunctionFieldModel Z vk Ks), IsSeparated pz → (∀ y : O', MZ.baseFunction pz y = algebraMap k Ks (κ' y : k)) →
    ∃ MF : Desingularization.SemistableReduction.BlowupModels.SeparatedModel Z vk Ks, MF.toValuedFunctionFieldModel = MZ

def GenericPointNotOverClosedPoint : Prop :=
  ∀ (k : Type u) [Field k] (vk : Valuation k ℝ≥0) (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    (κ' : O' ≃+* vk.integer) (Ks : Type u) [Field Ks] [Algebra k Ks] (Z : Scheme.{u}) [IsIntegral Z]
    (pz : Z ⟶ Spec (CommRingCat.of O')) (MZ : ValuedFunctionFieldModel Z vk Ks), (∀ y : O', MZ.baseFunction pz y = algebraMap k Ks (κ' y : k)) →
    pz (genericPoint Z) ≠ IsLocalRing.closedPoint O'

def IntegralOfFiniteFlatIsoOffSpecialFiber : Prop :=
  ∀ (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] (W' : Scheme.{u}) [IsIntegral W']
    (pw : W' ⟶ Spec (CommRingCat.of O')) (V' : Scheme.{u}) (ν : V' ⟶ W'),
    (∃ w : W', pw w ≠ IsLocalRing.closedPoint O') → IsFinite ν → Flat (ν ≫ pw) →
    (∀ v : V', IsDomain (V'.presheaf.stalk v)) →
    ∀ U : W'.Opens, (∀ x, x ∈ U ↔ pw x ≠ IsLocalRing.closedPoint O') → IsIso (ν ∣_ U) →
      IsIntegral V' ∧ Dense (U : Set W')

def BlowupModelSpaceOfFiniteNormal : Prop :=
  ∀ (k : Type u) [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (Ks : Type u) [Field Ks] [Algebra k Ks]
    (W' V' : Scheme.{u}) [IsIntegral W'] [IsIntegral V'] (MW : Desingularization.SemistableReduction.BlowupModels.SeparatedModel W' vk Ks) (ν : V' ⟶ W') (U : W'.Opens)
    (hU : Dense (U : Set W')) [IsIso (ν ∣_ U)] [IsProper ν],
    IsFinite ν → (∀ v : V', IsIntegrallyClosed (V'.presheaf.stalk v)) →
    (Desingularization.SemistableReduction.BlowupModels.DominatingModel.birationalModel MW ν U hU).stalkSpace = normalizationSpace MW.stalkSpace

def NormalizedBlowupEqNormalizationBlowup : Prop :=
  ∀ (k : Type u) [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (K : Type u) [Field K] [Algebra k K] (W : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace vk K)
    (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K), (∀ R ∈ W, R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec R) →
    (∀ R ∈ W, ∃ T ⊆ (R : Set K), J R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T) → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup W J = normalizationSpace (Desingularization.SemistableReduction.BlowupModels.blowup W J)

theorem normalizedBlowupModel_of (hF : ExistsSeparatedModelOfIsSeparated.{u}) (hG : GenericPointNotOverClosedPoint.{u}) (hI : IntegralOfFiniteFlatIsoOffSpecialFiber.{u}) (hN : BlowupModelSpaceOfFiniteNormal.{u}) (hE : NormalizedBlowupEqNormalizationBlowup.{u}) :
    NormalizedBlowupModelOfFinite.{u} := by
  intro k _ vk _ O' _ _ _ κ' Ks _ _ Z _ pz MZ I W' b pw V' ν hsep hlft hqc hfl hfn hvar hsupp hbl hbpw hfin hflV hnor hU
  obtain ⟨MF, rfl⟩ := hF k vk O' κ' Ks Z pz MZ hsep hfn
  have hz := hG k vk O' κ' Ks Z pz MF.toValuedFunctionFieldModel hfn
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian pz
  have hsne : (I.support : Set Z) ≠ Set.univ := fun h =>
    hz (hsupp (genericPoint Z) (by rw [← SetLike.mem_coe, h]; trivial))
  have hbl' : Desingularization.Blowup.IsBlowupAlongIdealSheaf b I := hbl
  obtain ⟨hW'int, U0, hU0, -, hiso⟩ := Desingularization.Blowup.isIntegral_and_exists_dense_isIso_restrict Z W' b I hbl' hsne
  have : IsProper b := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hbl'
  have hDU := Desingularization.SemistableReduction.BlowupModels.dominatingPointUnique k (vk := vk)
  have hPL := Desingularization.SemistableReduction.BlowupModels.localRingMemSpecSelf k (vk := vk)
  set MW := Desingularization.SemistableReduction.BlowupModels.DominatingModel.birationalModel MF b U0 hU0 with hMWdef
  have hMW : MW.stalkSpace = Desingularization.SemistableReduction.BlowupModels.blowup MF.stalkSpace (MF.idealOfIdealSheaf I) :=
    Set.Subset.antisymm (Desingularization.SemistableReduction.BlowupModels.DominatingModel.birationalModel_stalkSpace_subset_blowup MF b U0 hU0 hDU hPL I hbl') (Desingularization.SemistableReduction.BlowupModels.DominatingModel.blowup_subset_birationalModel_stalkSpace MF b U0 hU0 hDU hPL I hbl')
  have hη : genericPoint Z ∈ U0 :=
    ((genericPoint_spec Z).mem_open_set_iff U0.isOpen).2 (by simpa using hU0.nonempty)
  obtain ⟨w, -, hw⟩ := Desingularization.SemistableReduction.BlowupModels.DominatingModel.exists_preimage_of_mem b U0 (genericPoint Z) hη
  have hw' : pw w ≠ IsLocalRing.closedPoint O' := by
    rw [← hbpw, Scheme.Hom.comp_apply, hw]; exact hz
  obtain ⟨U, hUi, hUiso⟩ := hU
  obtain ⟨hV'int, hUd⟩ := hI O' W' pw V' ν ⟨w, hw'⟩ hfin hflV (fun v => (hnor v).1) U hUi hUiso
  have : IsProper ν := inferInstance
  set M' := Desingularization.SemistableReduction.BlowupModels.DominatingModel.birationalModel MW ν U hUd with hM'def
  have hM' : M'.stalkSpace = normalizationSpace MW.stalkSpace := hN k vk Ks W' V' MW ν U hUd hfin (fun v => (hnor v).2)
  refine ⟨hV'int, M'.toValuedFunctionFieldModel, ?_, fun y => ?_⟩
  · rw [hM', hMW, ← hE k vk Ks MF.stalkSpace (MF.idealOfIdealSheaf I)]
    · rintro _ ⟨x, rfl⟩; exact hPL Ks Z MF x
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, Desingularization.SemistableReduction.BlowupModels.PullbackIdeal.idealGermSet_subset MF I x, Desingularization.SemistableReduction.BlowupModels.PullbackIdeal.idealOfIdealSheaf_eq_span_idealGermSet MF (fun x y h => Desingularization.SemistableReduction.BlowupModels.PullbackIdeal.stalkSubalgebra_injective MF hPL hDU h) I x⟩
  · rw [← hbpw, baseFunctionEq_of_compatible k vk O' W' V' Ks MW.toValuedFunctionFieldModel M'.toValuedFunctionFieldModel ν (b ≫ pz) (Desingularization.SemistableReduction.BlowupModels.DominatingModel.isCompatible_birationalModel MW ν U hUd) y,
      baseFunctionEq_of_compatible k vk O' Z W' Ks MF.toValuedFunctionFieldModel MW.toValuedFunctionFieldModel b pz (Desingularization.SemistableReduction.BlowupModels.DominatingModel.isCompatible_birationalModel MF b U0 hU0) y]
    exact hfn y

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero
