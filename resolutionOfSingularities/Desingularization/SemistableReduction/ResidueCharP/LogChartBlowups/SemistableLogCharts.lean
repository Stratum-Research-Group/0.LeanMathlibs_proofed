import Desingularization.SemistableReduction.ResidueCharP.SemistableReductionDefs
import Desingularization.SemistableReduction.ResidueCharP.SemistableReductionOfResidueChar
import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.GenericFiberExtension
import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.SemistableReductionImplications
import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.SemistableChartForm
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
namespace Desingularization.SemistableReduction.LevelIdeals

def IsEtaleOverStandardSemistableModel {k : Type u} [Field k] (vk : Valuation k ℝ≥0) (ϖ : vk.integer) {K : Type u} [Field K] [Algebra k K]
    (A' : Subalgebra vk.integer K) : Prop :=
  ∃ (r s : ℕ) (φ : Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing vk.integer r 0 s ϖ →ₐ[vk.integer] A'), φ.toRingHom.Etale

def IsSemistableLogChart {k : Type u} [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (K : Type u) [Field K] [Algebra k K]
    (A' : Subalgebra vk.integer K) : Prop :=
  (∃ (π : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K) (r c d : ℕ) (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K),
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart π A' e (standardSimplexMonoid vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) r) y W (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, 0)) ∨
  ∃ (π : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K) (c d : ℕ) (y : Fin c → K) (W : Fin d → K),
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart π A' (r := 0) (fun i => i.elim0) Set.univ y W (1, 0)

theorem IsSemistableLogChart.fg {k : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]
    {A' : Subalgebra vk.integer K} (h : IsSemistableLogChart vk K A') : A'.FG := by
  rcases h with ⟨_, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩
  · exact h.1.1
  · exact h.1.1

def ExistsSemistableBlowupWithLogCharts {kk : Type u} [Field kk] (g : RankOneBase kk) : Prop :=
  ∀ (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (X : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)), (∀ i, IsFunctionField g (K i)) → (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (X i)) →
    (∀ i, ∀ R ∈ X i, ¬ IsVertical g R → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g (K i)) R) → ∀ F₁ : ∀ i, FunctionFieldFormOverFracField g (K i),
    ∃ (F₀' : DiscreteSubfieldOverFracField g) (F : ∀ i, FunctionFieldFormOverFracField g (K i)) (𝔰 : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf (F i).valuation (F i).FormField) (N : ℕ), (∀ i, F₁ i ≤ F i) ∧
      (∀ i, (F i).toDiscreteSubfieldOver = F₀') ∧
      (∀ i, IsCoveredByFormCharts (F i) (X i) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety ((F i).formSpace (X i)) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf ((F i).formSpace (X i)) (𝔰 i)) ∧
      (∀ i, ∀ S ∈ (F i).formSpace (X i), (F i).uniformizerForm ^ N ∈ 𝔰 i S) ∧
      (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup ((F i).formSpace (X i)) (𝔰 i))) ∧
      (∀ i, ∀ S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup ((F i).formSpace (X i)) (𝔰 i), IsRegularAndSemistableAt (F i).uniformizerForm S) ∧
      ∀ i, ∀ S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup ((F i).formSpace (X i)) (𝔰 i), ∃ A', IsSemistableLogChart (F i).valuation (F i).FormField A' ∧ S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A'

def LogChartEtaleOverStandardModel : Prop :=
  ∀ (k : Type u) [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk], Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.E₀ vk = ⊤ →
    ∀ (h : vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ≤ 1) (K : Type u) [Field K] [Algebra k K] (A' : Subalgebra vk.integer K),
      IsSemistableLogChart vk K A' → IsEtaleOverStandardSemistableModel vk ⟨Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, h⟩ A'

def ExistsEtaleOpenOfEtaleOverStandardModel : Prop :=
  ∀ (k : Type u) [Field k] (vk : Valuation k ℝ≥0) (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    (κ : O' ≃+* vk.integer) (W : Scheme.{u}) [IsIntegral W] (pW : W ⟶ Spec (CommRingCat.of O')) [LocallyOfFiniteType pW]
    (Ks : Type u) [Field Ks] [Algebra k Ks] (MW : ValuedFunctionFieldModel W vk Ks) (ϖ' : O'),
    (∀ y : O', MW.baseFunction pW y = algebraMap k Ks (κ y : k)) →
    ∀ (w : W) (A' : Subalgebra vk.integer Ks), A'.FG → IsEtaleOverStandardSemistableModel vk (κ ϖ') A' → MW.stalkSubalgebra w ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A' →
      ∃ (V : W.Opens) (r s : ℕ) (h : (V : Scheme.{u}) ⟶ Spec (CommRingCat.of (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing O' r 0 s ϖ'))),
        w ∈ V ∧ Etale h ∧
        h ≫ Spec.map (CommRingCat.ofHom (algebraMap O' (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing O' r 0 s ϖ'))) = V.ι ≫ pW

def IntegralSemistableBlowupOfLogCharts : Prop :=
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
    Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.E₀ vk = ⊤ → ϖs = algebraMap k Ks (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) →
    (∀ S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup 𝒳 𝔰, ∃ A', IsSemistableLogChart vk Ks A' ∧ S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A') →
    ∃ (b : Z.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ Z), b ≤ e ∧ Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π b ∧
      (∀ y ∈ b.support, pz y = IsLocalRing.closedPoint O') ∧ Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsStrictlySemistable (π ≫ pz) ∧ IsLocallyEtaleOverStandardSemistableModel O' (π ≫ pz)

theorem integralSemistableBlowupOfLogCharts_of_etaleStandardModel (hN : NormalizationIsFinite.{u}) (hC : ExistsIdealSheafOfCoherentIdeal.{u}) (hO : ExistsIdealBlowupEqNormalizedBlowup.{u}) (hS : IsStrictSemistableOfRegularSemistableStalks.{u}) (hF : BaseFunctionEqOfCompatible.{u})
    (h1 : LogChartEtaleOverStandardModel.{u}) (h2 : ExistsEtaleOpenOfEtaleOverStandardModel.{u}) : IntegralSemistableBlowupOfLogCharts.{u} := by
  intro k _ vk _ O' _ _ _ κ Z _ pz _ _ _ Ks _ _ M ϖs 𝒳 𝔰 N e hK hfn hX hI hN' _ hSS hpts ⟨ϖ', hϖ, hϖs⟩ hne hnor he hE hϖ₀ hch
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
  refine ⟨b, W, π, hb1, hb2, hb3, hS k vk O' W (π ≫ pz) Ks MW ϖs
    ⟨ϖ', hϖ, (hF k vk O' Z W Ks M MW π pz hcW ϖ').trans hϖs⟩ (fun w => hSS _ (hsub (hW w))), fun w => ?_⟩
  have hLN : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian pz
  have hprop : IsProper π := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hb2
  have hle : vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ≤ 1 := (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk)).le
  have hκϖ : κ ϖ' = ⟨Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, hle⟩ := by
    apply Subtype.ext
    apply (algebraMap k Ks).injective
    rw [← hfn ϖ', hϖs, hϖ₀]
  obtain ⟨A', hA', hwA⟩ := hch _ (hsub (hW w))
  obtain ⟨V, r, s, h, hwV, het, hcomm⟩ := h2 k vk O' κ W (π ≫ pz) Ks MW ϖ'
    (fun y => (hF k vk O' Z W Ks M MW π pz hcW y).trans (hfn y)) w A' hA'.fg (hκϖ ▸ h1 k vk hE hle Ks A' hA') hwA
  exact ⟨V, r, s, ϖ', h, hwV, hϖ, het, hcomm⟩

end Desingularization.SemistableReduction.LevelIdeals
