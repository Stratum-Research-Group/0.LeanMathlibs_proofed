import Mathlib
import Desingularization.Statements
import Desingularization.HironakaResolution.Blowup.StrictTransform
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.BlowupMulCartier
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.JacobianCriterion.IdealSheafSpanSingleton
import Together.Embedded.ELeaves
import Together.Embedded.Principalization
import Together.Embedded.PLeaves.FirstBlowup
import Together.Embedded.PLeaves.Snc
import Together.Embedded.PLeaves.IdealAt
import Together.Embedded.FinalCall
import Together.Embedded.XSide.Parts
import Together.Embedded.XSide.Small
import Together.Embedded.XSide.Setting
import Together.Embedded.XSide.Components
import Together.Embedded.XSide.Division
import Together.Embedded.XSide.Charts

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace Together.Embedded.XSide

open Desingularization Together.Embedded

theorem blowupMulOfComapCartier : Division.BlowupMulOfComapCartier.{u} :=
  fun _ _ _ _ _ hb hE =>
    LogResolution.JacobianResolution.AdicCompletionResolution.isBlowupAlongIdealSheaf_mul hb hE

theorem blowupOfBlowupMulCartier : Division.BlowupOfBlowupMulCartier.{u} :=
  fun Y W _ ρ l a hl h =>
    LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.isBlowup_of_isBlowup_mul_cartier
      Y W ρ l a hl h

theorem monomialAt_of_chartAt {M Y : Scheme.{u}} {E Z : Closeds M} {Φ : M.IdealSheafData} {φ : Y ⟶ M}
    {w : Y} (hc : ChartAt E Z φ w) {h₁ : ℕ}
    (hh : idealAt ((Scheme.IdealSheafData.vanishingIdeal Z).comap φ) w ^ h₁ ≤ idealAt (Φ.comap φ) w) :
    XSideMonomialAt E Z Φ φ w := by
  obtain ⟨e, x, a, h, hx, ha, U, hy, n, f, S, b, ι, hf, hE, hb, hba, hι, hinj⟩ := hc
  unfold XSideMonomialAt
  refine ⟨e, x, a, h + h₁, hx, ha, ?_, U, hy, n, f, S, b, ι, hf, hE, hb, ?_, hι, hinj⟩
  · exact (Ideal.pow_le_pow_right (Nat.le_add_left h₁ h)).trans hh
  · intro l hl j
    refine le_trans (hba l hl j) ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right h h₁)

theorem factorExists_of (hC : ComponentsExist.{u}) (hD : DivisionOfFactor.{u}) (hCh : ChartsOfFactor.{u}) :
    FactorExists.{u} := by
  intro hSLR hBE hBC hBP M E X Z hS
  obtain ⟨Θ, r, D, hF⟩ := hC hSLR hBE hBC hBP M E X Z hS
  exact ⟨Θ, hF.1, hD hSLR hBE hBC hBP M E X Z hS Θ r D hF, hCh hSLR hBE hBC hBP M E X Z hS Θ r D hF⟩

theorem xSideResolutionExists_of (hP : LocallyMonomialPrincipalizationOfMain.{u})
    (hSet : SettingFacts.{u}) (hFac : FactorExists.{u}) (hEC : EffectiveCartierFactor.{u})
    (hIE : InvertibleAtOfEffectiveCartier.{u}) (hIso : InvertibleOverIsoLocus.{u})
    (hPow : PowerInPullback.{u}) : XSideResolutionExists.{u} := by
  intro hSLR hBE hBC hBP M E X Z hS Φ hΦX hΦZ
  obtain ⟨hQ, hRed, hZint, hEint, hgood⟩ := hSet M E X Z hS
  obtain ⟨Θ', hΘ'Z, hDiv', hCh'⟩ := hFac hSLR hBE hBC hBP M E X Z hS

  have hΘc : (Blowup.schemeImageIdeal (reducedSubschemeι X) Θ').comap (reducedSubschemeι X) = Θ' :=
    Blowup.comap_schemeImageIdeal _ _
  have hXΘ : Scheme.IdealSheafData.vanishingIdeal X ≤ Blowup.schemeImageIdeal (reducedSubschemeι X) Θ' := by
    rw [Blowup.schemeImageIdeal_eq_ker]
    calc Scheme.IdealSheafData.vanishingIdeal X = (reducedSubschemeι X).ker :=
          (Scheme.IdealSheafData.ker_subschemeι _).symm
      _ ≤ _ := Scheme.Hom.le_ker_comp _ _
  have hΘZ : ((Blowup.schemeImageIdeal (reducedSubschemeι X) Θ').support : Set M) ⊆ Z := by
    rw [Blowup.schemeImageIdeal_eq_ker, Scheme.Hom.support_ker]
    refine closure_minimal ?_ Z.isClosed
    rintro _ ⟨z, rfl⟩
    have hz : Θ'.subschemeι.base z ∈ (Θ'.support : Set (reducedSubscheme X)) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨z, rfl⟩
    simpa [preimageCloseds] using hΘ'Z hz

  have hSigsupp : ((((Scheme.IdealSheafData.vanishingIdeal Z).comap (reducedSubschemeι X)).support :
      Set (reducedSubscheme X))) = preimageCloseds (reducedSubschemeι X) Z := by
    rw [Scheme.IdealSheafData.support_comap, Closeds.coe_preimage,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hΦ'supp : ((Φ.comap (reducedSubschemeι X)).support : Set (reducedSubscheme X)) ⊆
      preimageCloseds (reducedSubschemeι X) Z := by
    intro x hx
    simp only [Scheme.IdealSheafData.support_comap, Closeds.coe_preimage, Set.mem_preimage] at hx
    exact hΦZ hx
  have ha_supp : ((Φ.comap (reducedSubschemeι X) * Θ' *
      (Scheme.IdealSheafData.vanishingIdeal Z).comap (reducedSubschemeι X)).support :
        Set (reducedSubscheme X)) = preimageCloseds (reducedSubschemeι X) Z := by
    rw [Scheme.IdealSheafData.support_mul, Scheme.IdealSheafData.support_mul, Closeds.coe_sup,
      Closeds.coe_sup, hSigsupp]
    exact Set.union_eq_right.mpr (Set.union_subset hΦ'supp hΘ'Z)

  obtain ⟨B, X₁, Y, π₁, J, π₂, hB, hπ₁, hπ₂, hJB, -, hregY, hK, hsnc, -, hP5⟩ :=
    hP hSLR hBE hBC hBP (reducedSubscheme X) hQ hRed
      (Φ.comap (reducedSubschemeι X) * Θ' * (Scheme.IdealSheafData.vanishingIdeal Z).comap (reducedSubschemeι X))
      (preimageCloseds (reducedSubschemeι X) E) (by rw [ha_supp]; exact hZint) hEint
  haveI : IsNoetherian (reducedSubscheme X) := hQ.1
  haveI : IsProper π₁ := hBP _ _ π₁ _ hπ₁
  haveI : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian π₁
  haveI : CompactSpace X₁ := QuasiCompact.compactSpace_of_compactSpace π₁
  haveI : IsNoetherian X₁ := {}
  haveI : IsProper π₂ := hBP _ _ π₂ J hπ₂
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian π₂

  have ha_inv : ∀ y ∈ complOpens (preimageCloseds (reducedSubschemeι X) Z),
      IsInvertibleAt (Φ.comap (reducedSubschemeι X) * Θ' *
        (Scheme.IdealSheafData.vanishingIdeal Z).comap (reducedSubschemeι X)) y := fun y hy =>
    isInvertibleAt_of_notMem_support _ y (by rw [ha_supp]; exact hy)
  have hiso₁ : IsIso (π₁ ∣_ complOpens (preimageCloseds (reducedSubschemeι X) Z)) :=
    blowupIsIsoOverInvertibleLocus _ _ π₁ _ hπ₁ _ ha_inv
  have hiso : IsIso ((π₂ ≫ π₁) ∣_ complOpens (preimageCloseds (reducedSubschemeι X) Z)) := by
    refine hP5 _ fun x hx => ⟨ha_inv x hx, ?_⟩
    refine sncAtOfEqOnOpen _ (preimageCloseds (reducedSubschemeι X) E) _ _ ?_ x hx (hgood x hx).2
    ext y
    simp only [Set.mem_inter_iff, Closeds.coe_sup, Set.mem_union, SetLike.mem_coe]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd (ha_supp ▸ h1) h2
      · exact ⟨h1, h2⟩
  have hiso₂ : IsIso (π₂ ∣_ (π₁ ⁻¹ᵁ complOpens (preimageCloseds (reducedSubschemeι X) Z))) := by
    have h := hiso
    rw [morphismRestrict_comp] at h
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hiso₁ h

  have hJinv : ∀ t : X₁, (π₁ ≫ reducedSubschemeι X).base t ∉ (Z : Set M) → IsInvertibleAt J t :=
    fun t ht => hIso _ _ π₂ J hπ₂ _ hiso₂ t (by simpa [complOpens, preimageCloseds] using ht)
  have hBsub : (B : Set (reducedSubscheme X)) ⊆ (reducedSubschemeι X).base ⁻¹' ((Z : Set M) ∪ E) := by
    intro x hx
    rw [hB] at hx
    rcases hx with (hx | hx) | hx
    · rw [ha_supp] at hx; exact Or.inl hx
    · exact Or.inr hx
    · by_contra hxZ
      exact hx (hgood x fun h => hxZ (Or.inl h)).1
  have hJsupp : (J.support : Set X₁) ⊆ (π₁ ≫ reducedSubschemeι X).base ⁻¹' ((Z : Set M) ∪ E) := by
    intro t ht
    simpa using hBsub (hJB ht)
  obtain ⟨L, hL, hJL⟩ := hDiv' (Φ.comap (reducedSubschemeι X)) X₁ π₁ hΦ'supp hπ₁ J hJsupp hJinv
  have hSsupp : ((((Scheme.IdealSheafData.vanishingIdeal Z).comap (reducedSubschemeι X)).comap π₁).support :
      Set X₁) = (π₁ ≫ reducedSubschemeι X).base ⁻¹' (Z : Set M) := by
    rw [Scheme.IdealSheafData.support_comap, Closeds.coe_preimage, Scheme.IdealSheafData.support_comap,
      Closeds.coe_preimage, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  obtain ⟨N, hmul, hsuppJ'⟩ := Division.exists_division_of_eq_off_support
    (((Scheme.IdealSheafData.vanishingIdeal Z).comap (reducedSubschemeι X)).comap π₁) J L hL
    (fun U hU => hJL U (by rwa [hSsupp] at hU))

  rw [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_mul] at hK
  have hSigY := (hEC _ _ _ hK).2
  have hΦY := (hEC _ _ _ (hEC _ _ _ hK).1).1
  have hScomap : IsEffectiveCartier ((((Scheme.IdealSheafData.vanishingIdeal Z).comap
      (reducedSubschemeι X)).comap π₁).comap π₂) := by
    rwa [← Scheme.IdealSheafData.comap_comp]
  have hJ' := Division.isBlowup_of_mul_eq_pow_mul blowupMulOfComapCartier blowupOfBlowupMulCartier π₂ J
    (((Scheme.IdealSheafData.vanishingIdeal Z).comap (reducedSubschemeι X)).comap π₁) L _ N hπ₂ hScomap hL hmul
  have hpre : preimageCloseds (π₂ ≫ π₁ ≫ reducedSubschemeι X) (Z ⊔ E) = preimageCloseds (π₂ ≫ π₁) B := by
    ext w
    simp only [preimageCloseds, Closeds.coe_mk, Set.mem_preimage, Closeds.coe_sup, Set.mem_union,
      Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.comp_apply]
    constructor
    · intro h
      rw [hB]
      rcases h with h | h
      · exact Or.inl (Or.inl (by rw [ha_supp]; exact h))
      · exact Or.inl (Or.inr h)
    · intro h
      exact hBsub h
  have hsnc' : IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal
      (preimageCloseds (π₂ ≫ π₁ ≫ reducedSubschemeι X) (Z ⊔ E))) := by
    rw [hpre]; exact hsnc
  have hU' : complOpens (preimageCloseds (π₁ ≫ reducedSubschemeι X) Z) =
      π₁ ⁻¹ᵁ complOpens (preimageCloseds (reducedSubschemeι X) Z) := by
    ext x
    simp [complOpens, preimageCloseds]
  refine ⟨Blowup.schemeImageIdeal (reducedSubschemeι X) Θ', X₁, Y, π₁,
    Division.idealSheafColon ((((Scheme.IdealSheafData.vanishingIdeal Z).comap (reducedSubschemeι X)).comap π₁) ^ N * J) L,
    π₂, ?_⟩
  unfold IsXSideData
  refine ⟨hXΘ, hΘZ, ?_, hJ', ?_, hregY, hsnc', hiso, ?_, ?_, ?_⟩
  · rw [hΘc]; exact hπ₁
  · intro t ht
    have := hsuppJ' ht
    rwa [hSsupp] at this
  · intro w
    have := hIE _ _ hSigY w
    simpa only [Scheme.IdealSheafData.comap_comp, Category.assoc] using this
  · intro w
    have := hIE _ _ hΦY w
    simpa only [Scheme.IdealSheafData.comap_comp, Category.assoc] using this
  · intro w hw
    have hc := hCh' (Φ.comap (reducedSubschemeι X)) X₁ π₁ hΦ'supp hπ₁ Y π₂ hregY hsnc'
      (by rw [hU']; exact hiso₂) w hw
    obtain ⟨h₁, hh₁⟩ := hPow M Y Z Φ (π₂ ≫ π₁ ≫ reducedSubschemeι X) hΦZ w
    exact monomialAt_of_chartAt hc hh₁

theorem xSideResolutionExists_of_parts (hFT : FiniteTypeQuasiExcellentTheorem.{u})
    (hG : ResidueFieldFiniteGenerationTheorem.{u}) (hFF : FFiniteFiniteGenerationTheorem.{u})
    (hC : ComponentsExist.{u}) (hD : DivisionOfFactor.{u}) (hCh : ChartsOfFactor.{u}) :
    XSideResolutionExists.{u} :=
  xSideResolutionExists_of
    (locallyMonomialPrincipalizationOfMain_of hFT hG hFF blowupIsIsoOverInvertibleLocus)
    (settingFacts_of hFT hG hFF) (factorExists_of hC hD hCh) effectiveCartierFactor
    invertibleAtOfEffectiveCartier invertibleOverIsoLocus powerInPullback

theorem xSideResolutionExists_of_charts (hFT : FiniteTypeQuasiExcellentTheorem.{u})
    (hG : ResidueFieldFiniteGenerationTheorem.{u}) (hFF : FFiniteFiniteGenerationTheorem.{u})
    (hCh : ChartsOfFactor.{u}) : XSideResolutionExists.{u} :=
  xSideResolutionExists_of_parts hFT hG hFF componentsExist divisionOfFactor hCh

theorem xSideResolutionExists_of_qe (hFT : FiniteTypeQuasiExcellentTheorem.{u})
    (hG : ResidueFieldFiniteGenerationTheorem.{u}) (hFF : FFiniteFiniteGenerationTheorem.{u}) :
    XSideResolutionExists.{u} :=
  xSideResolutionExists_of_charts hFT hG hFF chartsOfFactor

end Together.Embedded.XSide
