import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.BaseChangeComponents
open AlgebraicGeometry CategoryTheory
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {K : Type u} [Field K] [Algebra k K]

def ValuedFunctionFieldModel.idealOfIdealSheaf {S : Scheme.{u}} [IsIntegral S] (M : ValuedFunctionFieldModel S vk K) (I : S.IdealSheafData) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K := fun R =>
  {f | ∃ x, M.stalkSubalgebra x = R ∧ f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (⋃ U : S.affineOpens, ⋃ h : x ∈ (U : S.Opens),
    (fun a => M.φ ((Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField x).hom ((S.presheaf.germ (U : S.Opens) x h).hom a))) '' (I.ideal U : Set Γ(S, U)))}

def IsCompatibleModels {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S'] (M : ValuedFunctionFieldModel S vk K) (M' : ValuedFunctionFieldModel S' vk K) (f : S' ⟶ S) : Prop :=
  ∀ (x' : S') (a : S.presheaf.stalk (f.base x')),
    M'.φ ((Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField x').hom ((f.stalkMap x').hom a)) = M.φ ((Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField (f.base x')).hom a)

theorem normalizedBlowup_subset_of_subset {W W' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace vk K} {J J' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K}
    (h : W ⊆ W') (hJ : ∀ R ∈ W, J R = J' R) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup W J ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup W' J' := by
  rintro R' ⟨R, hR, j, hj, hj0, A, hA, h1, h2⟩
  exact ⟨R, h hR, j, hJ R hR ▸ hj, hj0, A, by rw [← hJ R hR]; exact hA, h1, h2⟩

end

def NormalizationIsFinite : Prop :=
  ∀ (k : Type u) [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
    (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] (κ : O' ≃+* vk.integer)
    (Z : Scheme.{u}) [IsIntegral Z] (pz : Z ⟶ Spec (CommRingCat.of O'))
    [IsSeparated pz] [LocallyOfFiniteType pz] [QuasiCompact pz]
    (Ks : Type u) [Field Ks] [Algebra k Ks] (M : ValuedFunctionFieldModel Z vk Ks),
    IntegralClosureProperties vk Ks → (∀ y : O', M.baseFunction pz y = algebraMap k Ks (κ y : k)) →
    ∃ (Zn : Scheme.{u}) (_ : IsIntegral Zn) (Mn : ValuedFunctionFieldModel Zn vk Ks) (ν : Zn ⟶ Z),
      IsFinite ν ∧ IsCompatibleModels M Mn ν ∧ Mn.stalkSpace = normalizationSpace M.stalkSpace ∧
      (∀ x, IsIntegrallyClosed (Mn.stalkSubalgebra x)) ∧
      ∀ V : Z.Opens, (∀ x ∈ V, IsIntegrallyClosed (M.stalkSubalgebra x)) → IsIso (ν ∣_ V)

def ExistsIdealSheafOfCoherentIdeal : Prop :=
  ∀ (k : Type u) [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
    (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] (κ : O' ≃+* vk.integer)
    (Zn : Scheme.{u}) [IsIntegral Zn] (pn : Zn ⟶ Spec (CommRingCat.of O'))
    [IsSeparated pn] [LocallyOfFiniteType pn] [QuasiCompact pn]
    (Ks : Type u) [Field Ks] [Algebra k Ks] (Mn : ValuedFunctionFieldModel Zn vk Ks) (𝒳 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace vk Ks) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk Ks),
    IntegralClosureProperties vk Ks → (∀ y : O', Mn.baseFunction pn y = algebraMap k Ks (κ y : k)) → (∀ x, IsIntegrallyClosed (Mn.stalkSubalgebra x)) →
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety 𝒳 → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf 𝒳 𝔰 → (∀ x, Mn.stalkSubalgebra x ∈ 𝒳) →
    ∃ Jn : Zn.IdealSheafData, ∀ x, Mn.idealOfIdealSheaf Jn (Mn.stalkSubalgebra x) = 𝔰 (Mn.stalkSubalgebra x)

def ExistsIdealBlowupEqNormalizedBlowup : Prop :=
  ∀ (k : Type u) [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
    (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] (κ : O' ≃+* vk.integer)
    (Z : Scheme.{u}) [IsIntegral Z] (pz : Z ⟶ Spec (CommRingCat.of O'))
    [IsSeparated pz] [LocallyOfFiniteType pz] [QuasiCompact pz]
    (Ks : Type u) [Field Ks] [Algebra k Ks] (M : ValuedFunctionFieldModel Z vk Ks)
    (Zn : Scheme.{u}) [IsIntegral Zn] (Mn : ValuedFunctionFieldModel Zn vk Ks) (ν : Zn ⟶ Z) (Jn : Zn.IdealSheafData)
    (ϖ' : O') (N : ℕ) (e : Z.IdealSheafData),
    IntegralClosureProperties vk Ks → (∀ y : O', M.baseFunction pz y = algebraMap k Ks (κ y : k)) →
    IsFinite ν → IsCompatibleModels M Mn ν → Mn.stalkSpace = normalizationSpace M.stalkSpace → (∀ x, IsIntegrallyClosed (Mn.stalkSubalgebra x)) →
    Irreducible ϖ' → M.baseFunction pz ϖ' ≠ 0 → (∀ x, M.baseFunction pz ϖ' ^ N ∈ Mn.idealOfIdealSheaf Jn (Mn.stalkSubalgebra x)) →
    (∀ x : Z, pz x ≠ IsLocalRing.closedPoint O' → IsIntegrallyClosed (M.stalkSubalgebra x)) →
    (∀ y ∈ e.support, pz y = IsLocalRing.closedPoint O') →
    ∃ (b : Z.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ Z) (_ : IsIntegral W) (MW : ValuedFunctionFieldModel W vk Ks),
      b ≤ e ∧ Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π b ∧ (∀ y ∈ b.support, pz y = IsLocalRing.closedPoint O') ∧
      IsCompatibleModels M MW π ∧ ∀ w, MW.stalkSubalgebra w ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup Mn.stalkSpace (Mn.idealOfIdealSheaf Jn)

def IsStrictSemistableOfRegularSemistableStalks : Prop :=
  ∀ (k : Type u) [Field k] (vk : Valuation k ℝ≥0) (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    (W : Scheme.{u}) [IsIntegral W] (pW : W ⟶ Spec (CommRingCat.of O'))
    (Ks : Type u) [Field Ks] [Algebra k Ks] (MW : ValuedFunctionFieldModel W vk Ks) (ϖs : Ks),
    (∃ ϖ' : O', Irreducible ϖ' ∧ MW.baseFunction pW ϖ' = ϖs) → (∀ w, IsRegularAndSemistableAt ϖs (MW.stalkSubalgebra w)) → Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsStrictlySemistable pW

def BaseFunctionEqOfCompatible : Prop :=
  ∀ (k : Type u) [Field k] (vk : Valuation k ℝ≥0) (O' : Type u) [CommRing O'] (S S' : Scheme.{u}) [IsIntegral S] [IsIntegral S']
    (K : Type u) [Field K] [Algebra k K] (M : ValuedFunctionFieldModel S vk K) (M' : ValuedFunctionFieldModel S' vk K) (f : S' ⟶ S)
    (ps : S ⟶ Spec (CommRingCat.of O')), IsCompatibleModels M M' f → ∀ y : O', M'.baseFunction (f ≫ ps) y = M.baseFunction ps y

theorem existsSemistableBlowupOfIntegral_of_normalizationIsFinite (hN : NormalizationIsFinite.{u}) (hC : ExistsIdealSheafOfCoherentIdeal.{u}) (hO : ExistsIdealBlowupEqNormalizedBlowup.{u}) (hS : IsStrictSemistableOfRegularSemistableStalks.{u}) (hF : BaseFunctionEqOfCompatible.{u}) : ExistsSemistableBlowupOfIntegral.{u} := by
  intro k _ vk _ O' _ _ _ κ Z _ pz _ _ _ Ks _ _ M ϖs 𝒳 𝔰 N e hK hfn hX hI hN' _ hSS hpts ⟨ϖ', hϖ, hϖs⟩ hne hnor he
  obtain ⟨Zn, iZn, Mn, ν, hfin, hcomp, hsp, hnc, -⟩ := hN k vk O' κ Z pz Ks M hK hfn
  have hmem : ∀ x, Mn.stalkSubalgebra x ∈ 𝒳 := fun x => hpts _ (hsp ▸ ⟨x, rfl⟩)
  have hkn : ∀ y, Mn.baseFunction (ν ≫ pz) y = algebraMap k Ks (κ y : k) := fun y =>
    (hF k vk O' Z Zn Ks M Mn ν pz hcomp y).trans (hfn y)
  obtain ⟨Jn, hJn⟩ := hC k vk O' κ Zn (ν ≫ pz) Ks Mn 𝒳 𝔰 hK hkn hnc hX hI hmem
  have hNn : ∀ x, M.baseFunction pz ϖ' ^ N ∈ Mn.idealOfIdealSheaf Jn (Mn.stalkSubalgebra x) := fun x => by
    rw [hJn, hϖs]; exact hN' _ (hmem x)
  obtain ⟨b, W, π, iW, MW, hb1, hb2, hb3, hcW, hW⟩ :=
    hO k vk O' κ Z pz Ks M Zn Mn ν Jn ϖ' N e hK hfn hfin hcomp hsp hnc hϖ (hϖs ▸ hne) hNn hnor he
  have hsub : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup Mn.stalkSpace (Mn.idealOfIdealSheaf Jn) ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup 𝒳 𝔰 :=
    normalizedBlowup_subset_of_subset (by rintro _ ⟨x, rfl⟩; exact hmem x) (by rintro _ ⟨x, rfl⟩; exact hJn x)
  exact ⟨b, W, π, hb1, hb2, hb3, hS k vk O' W (π ≫ pz) Ks MW ϖs
    ⟨ϖ', hϖ, (hF k vk O' Z W Ks M MW π pz hcW ϖ').trans hϖs⟩ (fun w => hSS _ (hsub (hW w)))⟩

end Desingularization.SemistableReduction.LevelIdeals
