import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.ComponentFunctionFields
open AlgebraicGeometry CategoryTheory
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

def ModelOfFunctionField.toIdealSheaf {S : Scheme.{u}} [IsIntegral S] {k K : Type u} [Field k] [Field K] [Algebra k K]
    (M : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField S k K) (I : S.IdealSheafData) : Desingularization.LogRegularModels.IdealSheaf k K := fun R =>
  {f | ∃ x, M.stalkSubalgebra x = R ∧ f ∈ Desingularization.LogRegularModels.spanIn R (⋃ U : S.affineOpens, ⋃ h : x ∈ (U : S.Opens),
    (fun a => M.φ ((Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField x).hom ((S.presheaf.germ (U : S.Opens) x h).hom a))) '' (I.ideal U : Set Γ(S, U)))}

def IsCompatibleWithFunctionFields {k K : Type u} [Field k] [Field K] [Algebra k K] {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S']
    (M : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField S k K) (M' : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField S' k K) (f : S' ⟶ S) : Prop :=
  ∀ (x' : S') (a : S.presheaf.stalk (f.base x')),
    M'.φ ((Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField x').hom ((f.stalkMap x').hom a)) = M.φ ((Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField (f.base x')).hom a)

theorem normalizedBlowup_subset_of_subset {k K : Type u} [Field k] [Field K] [Algebra k K] {W W' : Desingularization.LogRegularModels.Model k K} {J J' : Desingularization.LogRegularModels.IdealSheaf k K}
    (h : W ⊆ W') (hJ : ∀ R ∈ W, J R = J' R) : Desingularization.LogRegularModels.normalizedBlowup W J ⊆ Desingularization.LogRegularModels.normalizedBlowup W' J' := by
  rintro R' ⟨R, hR, j, hj, hj0, A, hA, h1, h2⟩
  exact ⟨R, h hR, j, hJ R hR ▸ hj, hj0, A, by rw [← hJ R hR]; exact hA, h1, h2⟩

def ExistsFiniteNormalization : Prop :=
  ∀ (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] (κ : k →+* O')
    (Z : Scheme.{u}) [IsIntegral Z] (pz : Z ⟶ Spec (CommRingCat.of O'))
    [IsSeparated pz] [LocallyOfFiniteType pz] [QuasiCompact pz]
    (Ks : Type u) [Field Ks] [Algebra k Ks] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField Z k Ks),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EssFiniteTypeRingHom κ → (∀ c : k, M.baseFunction pz (κ c) = algebraMap k Ks c) →
    ∃ (Zn : Scheme.{u}) (_ : IsIntegral Zn) (Mn : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField Zn k Ks) (ν : Zn ⟶ Z),
      IsFinite ν ∧ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsCompatibleWithFunctionFields M Mn ν ∧ Mn.toModelSpace = Desingularization.SemistableReduction.SchemeModels.normalization M.toModelSpace ∧
      (∀ x, IsIntegrallyClosed (Mn.stalkSubalgebra x)) ∧
      ∀ V : Z.Opens, (∀ x ∈ V, IsIntegrallyClosed (M.stalkSubalgebra x)) → IsIso (ν ∣_ V)

def ExistsIdealSheafOfCoherentIdeal : Prop :=
  ∀ (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] (κ : k →+* O')
    (Zn : Scheme.{u}) [IsIntegral Zn] (pn : Zn ⟶ Spec (CommRingCat.of O'))
    [IsSeparated pn] [LocallyOfFiniteType pn] [QuasiCompact pn]
    (Ks : Type u) [Field Ks] [Algebra k Ks] (Mn : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField Zn k Ks) (𝒳 : Desingularization.LogRegularModels.Model k Ks) (𝔰 : Desingularization.LogRegularModels.IdealSheaf k Ks),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EssFiniteTypeRingHom κ → (∀ c : k, Mn.baseFunction pn (κ c) = algebraMap k Ks c) → (∀ x, IsIntegrallyClosed (Mn.stalkSubalgebra x)) →
    Desingularization.LogRegularModels.IsNormalVariety 𝒳 → Desingularization.LogRegularModels.IsCoherentIdeal 𝒳 𝔰 → (∀ x, Mn.stalkSubalgebra x ∈ 𝒳) →
    ∃ Jn : Zn.IdealSheafData, ∀ x, Mn.toIdealSheaf Jn (Mn.stalkSubalgebra x) = 𝔰 (Mn.stalkSubalgebra x)

def ExistsBlowupRealizingNormalizedBlowup : Prop :=
  ∀ (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] (κ : k →+* O')
    (Z : Scheme.{u}) [IsIntegral Z] (pz : Z ⟶ Spec (CommRingCat.of O'))
    [IsSeparated pz] [LocallyOfFiniteType pz] [QuasiCompact pz]
    (Ks : Type u) [Field Ks] [Algebra k Ks] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField Z k Ks)
    (Zn : Scheme.{u}) [IsIntegral Zn] (Mn : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField Zn k Ks) (ν : Zn ⟶ Z) (Jn : Zn.IdealSheafData)
    (ϖ' : O') (N : ℕ) (e : Z.IdealSheafData),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EssFiniteTypeRingHom κ → (∀ c : k, M.baseFunction pz (κ c) = algebraMap k Ks c) →
    IsFinite ν → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsCompatibleWithFunctionFields M Mn ν → Mn.toModelSpace = Desingularization.SemistableReduction.SchemeModels.normalization M.toModelSpace → (∀ x, IsIntegrallyClosed (Mn.stalkSubalgebra x)) →
    Irreducible ϖ' → M.baseFunction pz ϖ' ≠ 0 → (∀ x, M.baseFunction pz ϖ' ^ N ∈ Mn.toIdealSheaf Jn (Mn.stalkSubalgebra x)) →
    (∀ x : Z, pz x ≠ IsLocalRing.closedPoint O' → IsIntegrallyClosed (M.stalkSubalgebra x)) →
    (∀ y ∈ e.support, pz y = IsLocalRing.closedPoint O') →
    ∃ (b : Z.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ Z) (_ : IsIntegral W) (MW : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField W k Ks),
      b ≤ e ∧ Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π b ∧ (∀ y ∈ b.support, pz y = IsLocalRing.closedPoint O') ∧
      Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsCompatibleWithFunctionFields M MW π ∧ ∀ w, MW.stalkSubalgebra w ∈ Desingularization.LogRegularModels.normalizedBlowup Mn.toModelSpace (Mn.toIdealSheaf Jn)

def StrictlySemistableOfSemistableStalks : Prop :=
  ∀ (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    (W : Scheme.{u}) [IsIntegral W] (pW : W ⟶ Spec (CommRingCat.of O'))
    (Ks : Type u) [Field Ks] [Algebra k Ks] (MW : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField W k Ks) (ϖs : Ks) (𝒲 : Desingularization.LogRegularModels.Model k Ks),
    (∃ ϖ' : O', Irreducible ϖ' ∧ MW.baseFunction pW ϖ' = ϖs) → Desingularization.LogRegularModels.IsNormalVariety 𝒲 → (∀ w, MW.stalkSubalgebra w ∈ 𝒲) →
    (∀ w, Desingularization.SemistableReduction.LevelSubrings.IsSemistableAt ϖs (MW.stalkSubalgebra w)) → Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsStrictlySemistable pW

def BaseFunctionCompatible : Prop :=
  ∀ (k : Type u) [Field k] (O' : Type u) [CommRing O'] (S S' : Scheme.{u}) [IsIntegral S] [IsIntegral S']
    (K : Type u) [Field K] [Algebra k K] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField S k K) (M' : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField S' k K) (f : S' ⟶ S)
    (ps : S ⟶ Spec (CommRingCat.of O')), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsCompatibleWithFunctionFields M M' f → ∀ y : O', M'.baseFunction (f ≫ ps) y = M.baseFunction ps y

def NormalizedBlowupOfCoherentIdealIsVariety : Prop :=
  ∀ (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (K : Type u) [Field K] [Algebra k K] (W : Desingularization.LogRegularModels.Model k K) (J : Desingularization.LogRegularModels.IdealSheaf k K),
    Desingularization.LogRegularModels.IsNormalVariety W → Desingularization.LogRegularModels.IsCoherentIdeal W J → Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup W J)

theorem existsSemistableBlowupOfIntegral_of_normalization (hN : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsFiniteNormalization.{u}) (hC : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsIdealSheafOfCoherentIdeal.{u}) (hO : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsBlowupRealizingNormalizedBlowup.{u}) (hS : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StrictlySemistableOfSemistableStalks.{u}) (hF : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.BaseFunctionCompatible.{u})
    (hV : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupOfCoherentIdealIsVariety.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsSemistableBlowupOfIntegral.{u} := by
  intro p _ k _ _ _ O' _ _ _ κ Z _ pz _ _ _ Ks _ _ M ϖs 𝒳 𝔰 N e heft hkc hX hI hN' hSS hpts ⟨ϖ', hϖ, hϖs⟩ hne hnor he
  obtain ⟨Zn, iZn, Mn, ν, hfin, hcomp, hsp, hnc, -⟩ := hN k O' κ Z pz Ks M heft hkc
  have hmem : ∀ x, Mn.stalkSubalgebra x ∈ 𝒳 := fun x => hpts _ (hsp ▸ ⟨x, rfl⟩)
  have hkn : ∀ c, Mn.baseFunction (ν ≫ pz) (κ c) = algebraMap k Ks c := fun c =>
    (hF k O' Z Zn Ks M Mn ν pz hcomp (κ c)).trans (hkc c)
  obtain ⟨Jn, hJn⟩ := hC k O' κ Zn (ν ≫ pz) Ks Mn 𝒳 𝔰 heft hkn hnc hX hI hmem
  have hNn : ∀ x, M.baseFunction pz ϖ' ^ N ∈ Mn.toIdealSheaf Jn (Mn.stalkSubalgebra x) := fun x => by
    rw [hJn, hϖs]; exact hN' _ (hmem x)
  obtain ⟨b, W, π, iW, MW, hb1, hb2, hb3, hcW, hW⟩ :=
    hO k O' κ Z pz Ks M Zn Mn ν Jn ϖ' N e heft hkc hfin hcomp hsp hnc hϖ (hϖs ▸ hne) hNn hnor he
  have hsub : Desingularization.LogRegularModels.normalizedBlowup Mn.toModelSpace (Mn.toIdealSheaf Jn) ⊆ Desingularization.LogRegularModels.normalizedBlowup 𝒳 𝔰 :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.normalizedBlowup_subset_of_subset (by rintro _ ⟨x, rfl⟩; exact hmem x) (by rintro _ ⟨x, rfl⟩; exact hJn x)
  exact ⟨b, W, π, hb1, hb2, hb3, hS k O' W (π ≫ pz) Ks MW ϖs (Desingularization.LogRegularModels.normalizedBlowup 𝒳 𝔰)
    ⟨ϖ', hϖ, (hF k O' Z W Ks M MW π pz hcW ϖ').trans hϖs⟩ (hV k Ks 𝒳 𝔰 hX hI) (fun w => hsub (hW w))
    (fun w => hSS _ (hsub (hW w)))⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
