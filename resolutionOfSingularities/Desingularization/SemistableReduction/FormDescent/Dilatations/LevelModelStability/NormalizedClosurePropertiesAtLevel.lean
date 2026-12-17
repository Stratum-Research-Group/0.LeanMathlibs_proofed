import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.ClosureIdealCoherence
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.NormalizedClosureProperties
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullAndRankOneHypotheses
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullPropertiesAtPoints
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.ComplementOfOpenZeroLocus
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.CoherenceAtChartsAndPoints
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.CoefficientSpanFiniteness
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.EtaleFlatnessRelation
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.VerticalDimensionFormula
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.SpecialFiberDimensionFormula
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ValuedFieldFoundations
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ChartMinimalPrimes
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FiniteLevelMoves
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.DiscreteBaseNoetherian
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.FiniteNormalizationOfForm
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.RankOneValuationDomination
import Mathlib
import Desingularization.SemistableReduction.FormDescent.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.ClosureIdealCoherence
noncomputable section
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.NormalizedClosureRestrictionProperties.NormalizationPreimage
open Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.NormalizedClosureRestrictionProperties Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'}

theorem mem_spec_and_isChart_normalization_image (hV : VarietyProperties vk) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite vk K') (hρ : IsResidueMap ξ ρ) {X : ModelSpace vk K} (hX : IsSeparatedVariety X)
    (hξX : ξ ∈ X) {O : Subalgebra vk.integer K} (hO : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart O) (hOX : spec O ⊆ X) (hOξ : O ≤ ξ) :
    ξ ∈ spec O ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) := by
  have hξ := hV.chart_mem hX hOX hξX hOξ
  exact ⟨hξ, (hN (fg_residueImage hO.1 hOξ) (isFractionSubalgebra_residueImage hρ hξ)).1⟩

theorem exists_mem_spec_below_of_mem_spec_normalization (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite vk K') (hρ : IsResidueMap ξ ρ) {X : ModelSpace vk K}
    (hX : IsSeparatedVariety X) (hξX : ξ ∈ X) {O : Subalgebra vk.integer K} (hO : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart O) (hOX : spec O ⊆ X) (hOξ : O ≤ ξ)
    {R' : Subalgebra vk.integer K'} (h : R' ∈ spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O))) :
    ∃ R ∈ spec O, LiesOver X ρ R' R ∧ R' ∈ spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ R)) := by
  have hl := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 h
  have hNR : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O) ≤ R' := hl.2.1
  have hOP : O ≤ residuePreimage ρ R' := fun o ho =>
    mem_residuePreimage.2 ⟨hOξ ho, hNR (le_normalization hB _ (map_mem_residueImage ⟨o, hOξ ho⟩ ho))⟩
  obtain ⟨R, ⟨hRO, hdom⟩, -⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.existsUnique_mem_spec_dominates (isLocalSubalgebra_residuePreimage hρ hl.1) hOP
  have hRξ : R ≤ ξ := hdom.1.trans (residuePreimage_le R')
  have hRR' : residueImage ρ R ≤ R' := fun x hx => by
    obtain ⟨f, hf, rfl⟩ := mem_residueImage.1 hx
    exact (mem_residuePreimage.1 (hdom.1 hf)).2
  have hb : LiesOver X ρ R' R := by
    refine ⟨hOX hRO, hRξ, hRR', fun x hx => ?_⟩
    obtain ⟨f, hf, rfl⟩ := exists_mem_nonunitsIn_of_mem_residueImage hρ hRξ hx
    exact ⟨hRR' (map_mem_residueImage f hf.1), fun hu => (hdom.2 hf).2 (isUnitIn_residuePreimage hρ f hu)⟩
  have hnorm : IsNormal R' := (hB.pt ⟨_, (mem_spec_and_isChart_normalization_image hV hN hρ hX hξX hO hOX hOξ).2, h⟩).2.1
  exact ⟨R, hRO, hb, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_of_le_of_le h (normalization_mono hB (residueImage_mono (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hRO)))
    (normalization_le_of_isNormal hB hRR' hnorm)⟩

theorem mem_spec_normalization_iff (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite vk K') (hρ : IsResidueMap ξ ρ) {X : ModelSpace vk K}
    (hX : IsSeparatedVariety X) (hξX : ξ ∈ X) {O : Subalgebra vk.integer K} (hO : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart O) (hOX : spec O ⊆ X) (hOξ : O ≤ ξ)
    (R' : Subalgebra vk.integer K') :
    R' ∈ spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) ↔ R' ∈ restrictedSpace X ρ ∧ ∃ R ∈ spec O, LiesOver X ρ R' R := by
  constructor
  · intro h
    obtain ⟨R, hRO, hb, hs⟩ := exists_mem_spec_below_of_mem_spec_normalization hB hV hN hρ hX hξX hO hOX hOξ h
    exact ⟨⟨R, hb, hs⟩, R, hRO, hb⟩
  · rintro ⟨⟨R₀, hb₀, hs₀⟩, R, hRO, hb⟩
    have hl := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hs₀
    have e := liesOver_unique hV hρ hX hl.1 hb₀ hb
    subst e
    have hNR : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O) ≤ R' :=
      (normalization_mono hB (residueImage_mono (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hRO))).trans hl.2.1
    obtain ⟨R'', ⟨hR''N, hd⟩, -⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.existsUnique_mem_spec_dominates hl.1 hNR
    obtain ⟨R₁, -, hb₁, hs₁⟩ := exists_mem_spec_below_of_mem_spec_normalization hB hV hN hρ hX hξX hO hOX hOξ hR''N
    have hb₁' : LiesOver X ρ R' R₁ := ⟨hb₁.1, hb₁.2.1, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.dominates_trans hd hb₁.2.2⟩
    have e := liesOver_unique hV hρ hX hl.1 hb₁' hb₀
    subst e
    obtain ⟨_, -, hu⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.existsUnique_mem_spec_dominates hl.1 hl.2.1
    have e1 := hu R' ⟨hs₀, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.dominates_refl R'⟩
    have e2 := hu R'' ⟨hs₁, hd⟩
    rw [e1, ← e2]; exact hR''N

theorem isSeparatedVariety_restrictedSpace (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite vk K') (hρ : IsResidueMap ξ ρ) {X : ModelSpace vk K}
    (hX : IsSeparatedVariety X) (hξX : ξ ∈ X) : IsSeparatedVariety (restrictedSpace X ρ) := by
  obtain ⟨⟨s, hsf, -, hsc, hXe⟩, -⟩ := id hX
  have hsX : ∀ A ∈ s, spec A ⊆ X := fun A hA R hR => by
    rw [hXe]; exact Set.mem_biUnion hA hR
  have hmem : ∀ R ∈ X, ∃ A ∈ s, R ∈ spec A := fun R hR => by
    rw [hXe] at hR
    simpa using hR
  refine ⟨⟨(fun A => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ A)) '' {A | A ∈ s ∧ A ≤ ξ}, (hsf.subset (by intro A h; exact h.1)).image _,
    ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨A, hA, hξA⟩ := hmem ξ hξX
    exact ⟨_, A, ⟨hA, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hξA⟩, rfl⟩
  · rintro _ ⟨A, ⟨hA, hAξ⟩, rfl⟩
    exact (mem_spec_and_isChart_normalization_image hV hN hρ hX hξX (hsc A hA) (hsX A hA) hAξ).2
  · ext R'
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_setOf_eq, exists_prop]
    constructor
    · intro h
      obtain ⟨R, hb, -⟩ := id h
      obtain ⟨A, hA, hRA⟩ := hmem R hb.1
      have hAξ : A ≤ ξ := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hRA).trans hb.2.1
      refine ⟨_, ⟨A, ⟨hA, hAξ⟩, rfl⟩, ?_⟩
      exact (mem_spec_normalization_iff hB hV hN hρ hX hξX (hsc A hA) (hsX A hA) hAξ R').2 ⟨h, R, hRA, hb⟩
    · rintro ⟨_, ⟨A, ⟨hA, hAξ⟩, rfl⟩, h⟩
      exact ((mem_spec_normalization_iff hB hV hN hρ hX hξX (hsc A hA) (hsX A hA) hAξ R').1 h).1
  · intro R₁' h₁ R₂' h₂ O' hO' hd₁ hd₂
    obtain ⟨R₁, hb₁, hs₁⟩ := h₁
    obtain ⟨R₂, hb₂, hs₂⟩ := h₂
    have hO'l := (hB.val hO').1
    have e : R₁ = R₂ := hV.dom_eq hX hb₁.1 hb₂.1 (isLocalSubalgebra_residuePreimage hρ hO'l)
      (dominates_residuePreimage hρ hb₁.2.1 (isLocalSubalgebra_of_mem hV hX hb₁.1)
        (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.dominates_trans hd₁ hb₁.2.2))
      (dominates_residuePreimage hρ hb₂.2.1 (isLocalSubalgebra_of_mem hV hX hb₂.1)
        (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.dominates_trans hd₂ hb₂.2.2))
    subst e
    obtain ⟨_, -, hu⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.existsUnique_mem_spec_dominates hO'l (((Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hs₁).2.1).trans hd₁.1)
    rw [hu R₁' ⟨hs₁, hd₁⟩, hu R₂' ⟨hs₂, hd₂⟩]

theorem generatedOn_restrictIdeal_image (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite vk K') (hρ : IsResidueMap ξ ρ) {X : ModelSpace vk K}
    (hX : IsSeparatedVariety X) (hξX : ξ ∈ X) {O : Subalgebra vk.integer K} (hO : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart O) (hOX : spec O ⊆ X) (hOξ : O ≤ ξ)
    (J : IdealSheaf vk K) (S : Set K) (hG : IsGeneratedOn O J S) :
    IsGeneratedOn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) (restrictIdeal X ρ J) (residueImageSet ρ S) := by
  refine ⟨?_, fun R' hR' => ?_⟩
  · rintro z ⟨f, hf, rfl⟩
    exact le_normalization hB _ (map_mem_residueImage f (hG.1 hf))
  · obtain ⟨-, R, hRO, hb⟩ := (mem_spec_normalization_iff hB hV hN hρ hX hξX hO hOX hOξ R').1 hR'
    have hl := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hR').1
    rw [restrictIdeal_eq_span_residueImageSet hV hρ hX J hl hb, hG.2 R hRO]
    exact span_residueImageSet_span hb.2.1 hb.2.2.1 (fun x hx => hOξ (hG.1 hx))

theorem generatedOn_preimageIdeal (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite vk K') (hρ : IsResidueMap ξ ρ)
    {X : ModelSpace vk K} (hX : IsSeparatedVariety X) (hξX : ξ ∈ X) {O : Subalgebra vk.integer K} (hO : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart O)
    (hOX : spec O ⊆ X) (hOξ : O ≤ ξ) (J' : IdealSheaf vk K') (hJ : IsCoherentIdealSheaf (restrictedSpace X ρ) J') :
    IsGeneratedOn O (preimageIdeal X ρ J') {f | f ∈ O ∧ ∀ h : f ∈ ξ, ρ ⟨f, h⟩ ∈ sections (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) J'} := by
  have hNc := (mem_spec_and_isChart_normalization_image hV hN hρ hX hξX hO hOX hOξ).2
  have hiff := mem_spec_normalization_iff hB hV hN hρ hX hξX hO hOX hOξ
  have hNX : spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) ⊆ restrictedSpace X ρ := fun R' h => ((hiff R').1 h).1
  obtain ⟨T, -, hTN, -, hTe⟩ := hJ _ hNc hNX
  have hsec : sections (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) J' = span (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) T :=
    (hI.sec_gen ⟨hTN, hTe⟩).1
  refine ⟨fun f hf => hf.1, fun R hRO => ?_⟩
  have hRl := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hRO
  have hS0R : {f | f ∈ O ∧ ∀ h : f ∈ ξ, ρ ⟨f, h⟩ ∈ sections (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) J'} ⊆ (R : Set K) :=
    fun f hf => hRl.2.1 hf.1
  by_cases hRξ : R ≤ ξ
  swap
  · rw [preimageIdeal_eq_of_not_le hRξ]
    ext x
    constructor
    · intro hx
      obtain ⟨b, hbO, hbu, hbξ⟩ := exists_isUnitIn_not_isUnitIn_of_not_le hOξ hRl.2 hRξ
      have hbS : b ∈ {f | f ∈ O ∧ ∀ h : f ∈ ξ, ρ ⟨f, h⟩ ∈ sections (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) J'} := by
        refine ⟨hbO, fun h => ?_⟩
        have : ρ ⟨b, h⟩ = 0 := (hρ.2 _).2 hbξ
        rw [this, hsec]
        exact (Submodule.span _ T).zero_mem
      have := mul_mem_span (R.mul_mem hx hbu.2.2) (Submodule.subset_span hbS)
      rwa [mul_assoc, inv_mul_cancel₀ hbu.2.1, mul_one] at this
    · exact fun hx => span_subset_of_subset hS0R hx
  ext x
  constructor
  · rintro ⟨hxR, hx'⟩
    obtain ⟨a, haO, s, hsO, hsu, rfl⟩ := hRl.2.2 _ hxR
    let a' : ξ := ⟨a, hOξ haO⟩
    let s' : ξ := ⟨s, hOξ hsO⟩
    have hxξ : a / s ∈ ξ := hRξ hxR
    have haJ : ∀ R' ∈ spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)), LiesOver X ρ R' R → ρ a' ∈ span R' T := by
      intro R' hR'N hb
      have h1 := hx' hxξ R' ((hiff R').1 hR'N).1 hb
      rw [hTe R' hR'N] at h1
      have e : ρ a' = ρ s' * ρ ⟨a / s, hxξ⟩ := by
        rw [← map_mul]
        congr 1
        apply Subtype.ext
        show a = s * (a / s)
        field_simp [hsu.2.1]
      rw [e]
      exact mul_mem_span (hb.2.2.1 (map_mem_residueImage s' (hRl.2.1 hsO))) h1
    obtain ⟨m, hmu, hmI⟩ := exists_isUnitIn_inclusion_mem_of_isIntegral hB (le_normalization hB (residueImage ρ O)) (fun n hn => (mem_normalization_iff hB).1 hn)
      (residueImage_mem_spec hρ hRξ hRO) (colonIdeal _ T (ρ a')) (by
        intro Q hQ hd hIQ
        have hR'N : localizationAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) Q ∈ spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) := ⟨Q, hQ, rfl⟩
        have h1 := haJ _ hR'N ⟨hOX hRO, hRξ, hd⟩
        obtain ⟨b, hbN, hbu, hbm⟩ := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_span_iff_of_isLocalizationOf (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isLocalizationOf_localizationAt hQ)).1 h1
        have hbI : (⟨b, hbN⟩ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) ∈ colonIdeal _ T (ρ a') := hbm
        exact (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.isUnitIn_localizationAt_iff hQ ⟨b, hbN⟩).1 hbu (hIQ hbI))
    have hmI' : (m : K') * ρ a' ∈ span (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) T := hmI
    obtain ⟨t, c, htO, hcO, htu, hte⟩ := exists_residue_eq_mul_of_isUnitIn_residueImage hρ hRξ hRl.2 hmu
    have htS : (t : K) * a ∈ {f | f ∈ O ∧ ∀ h : f ∈ ξ, ρ ⟨f, h⟩ ∈ sections (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) J'} := by
      refine ⟨O.mul_mem htO haO, fun h => ?_⟩
      have e : ρ ⟨(t : K) * a, h⟩ = ρ t * ρ a' := by rw [← map_mul]; rfl
      have e2 : ρ t * ρ a' = ρ c * ((m : K') * ρ a') := by rw [hte]; ring
      rw [e, e2, hsec]
      exact mul_mem_span (le_normalization hB _ (map_mem_residueImage c hcO)) hmI'
    have hts : IsUnitIn R ((t : K) * s) := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.mul htu hsu
    have := mul_mem_span hts.2.2 (Submodule.subset_span htS)
    have e : ((t : K) * s)⁻¹ * ((t : K) * a) = a / s := by
      field_simp [htu.2.1, hsu.2.1]
    rwa [e] at this
  · intro hx
    refine ⟨span_subset_of_subset hS0R hx, fun h R' hR' hb => ?_⟩
    have hR'N := (hiff R').2 ⟨hR', R, hRO, hb⟩
    rw [hTe R' hR'N]
    have hsub : residueImageSet ρ {f | f ∈ O ∧ ∀ h : f ∈ ξ, ρ ⟨f, h⟩ ∈ sections (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) J'} ⊆
        span R' T := by
      rintro z ⟨f, hf, rfl⟩
      rw [← hTe R' hR'N]
      exact (hf.2 f.2).2 R' hR'N
    obtain ⟨h2, hz⟩ := residue_mem_span_of_mem_span hRξ hb.2.2.1 (by intro f hf; exact hOξ hf.1) hsub hx
    exact hz

theorem isCoherentIdealSheaf_preimageIdeal (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite vk K') (hρ : IsResidueMap ξ ρ)
    {X : ModelSpace vk K} (hX : IsSeparatedVariety X) (hξX : ξ ∈ X) (hCl : ξ ≠ ⊤ → IsCoherentIdealSheaf X (closureIdeal ξ)) (J' : IdealSheaf vk K') (hJ : IsCoherentIdealSheaf (restrictedSpace X ρ) J') :
    IsCoherentIdealSheaf X (preimageIdeal X ρ J') := by
  apply hI.loc
  intro R hR
  by_cases hRξ : R ≤ ξ
  · obtain ⟨O, hO, hRO, hOX⟩ := hV.pt hX hR
    have hOξ : O ≤ ξ := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hRO).trans hRξ
    have hG := generatedOn_preimageIdeal hB hV hI hN hρ hX hξX hO hOX hOξ J' hJ
    have hcN := mem_spec_and_isChart_normalization_image hV hN hρ hX hξX hO hOX hOξ
    have hiff := mem_spec_normalization_iff hB hV hN hρ hX hξX hO hOX hOξ
    have hNX : spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) ⊆ restrictedSpace X ρ := fun R' h => ((hiff R').1 h).1
    obtain ⟨T, hTf, hTN, ⟨t, htT, ht0⟩, hTe⟩ := hJ _ hcN.2 hNX
    have hsec : sections (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) J' = span (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) T :=
      (hI.sec_gen ⟨hTN, hTe⟩).1
    have hfr := isFractionSubalgebra_residueImage hρ hcN.1
    obtain ⟨U, hUf, hU⟩ := (hN (fg_residueImage hO.1 hOξ) hfr).2
    obtain ⟨P, hPf, hPO, hP, hP'⟩ := exists_finite_span_nonunits_of_mem_spec hB hCl hO hOX hcN.1
    obtain ⟨S, hSf, hSO, hS⟩ := exists_finite_span_eq_preimage_span hB hρ hO hOξ hfr hPf hPO hP hP' (hUf.image2 (fun u t => u * t) hTf)
    rw [← span_eq_span_mul_of_eq_span (le_normalization hB _) hU T, ← hsec] at hS
    have hSe : {f | f ∈ O ∧ ∀ h : f ∈ ξ, ρ ⟨f, h⟩ ∈ sections (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) J'} = span O S := by
      ext f
      constructor
      · intro hf
        exact (hS f hf.1).1 (hf.2 _)
      · intro hf
        have hfO : f ∈ O := span_subset_of_subset hSO hf
        exact ⟨hfO, fun _ => (hS f hfO).2 hf⟩
    refine ⟨O, S, hO, hRO, hSf, ⟨hSO, fun R₁ hR₁ => ?_⟩, ?_⟩
    · rw [hG.2 R₁ hR₁, hSe, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheaves.span_span_of_le (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hR₁)]
    obtain ⟨a', ha', b', hb', hb0, hab⟩ := isFractionSubalgebra_residueImage hρ hcN.1 t
    have ha'S : a' ∈ span (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) T := by
      have := mul_mem_span (le_normalization hB _ hb') (Submodule.subset_span htT : t ∈ span _ T)
      rwa [hab, mul_div_cancel₀ _ hb0] at this
    obtain ⟨f, hfO, rfl⟩ := mem_residueImage.1 ha'
    have hfS : (f : K) ∈ span O S := by
      rw [← hSe]
      refine ⟨hfO, fun h => ?_⟩
      rw [hsec]; exact ha'S
    have hf0 : (f : K) ≠ 0 := fun hf0 => by
      have : f = 0 := Subtype.ext hf0
      rw [this, map_zero, zero_div] at hab
      exact ht0 hab
    by_contra hall
    have h0 : ∀ s ∈ S, s = 0 := fun s hs => by
      by_contra hs0
      exact hall ⟨s, hs, hs0⟩
    have hle : Submodule.span O S ≤ ⊥ := Submodule.span_le.2 (fun x hx => by simp [h0 x hx])
    exact hf0 (by simpa using hle hfS)
  · have hne : ξ ≠ ⊤ := fun h => hRξ (h ▸ le_top)
    obtain ⟨-, hop⟩ := hI.closure hX hξX hne
    obtain ⟨A, hA, hRA, hAsub⟩ := hop.2 R ⟨hR, hRξ⟩
    refine ⟨A, {1}, hA, hRA, Set.finite_singleton _, ⟨Set.singleton_subset_iff.2 A.one_mem, fun R₁ hR₁ => ?_⟩, 1, rfl, one_ne_zero⟩
    rw [preimageIdeal_eq_of_not_le (hAsub hR₁).2, span_one]

theorem normalizedClosureProperties_of_normalizationFinite (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk)
    (hI : IdealSheafProperties vk) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite vk K') (hCl : IsCoherentClosureOfHorizontal vk) (hϖ : ∃ c : k, ((vk c : NNReal) : ℝ) = Real.exp (-1)) :
    Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.NormalizedClosureProperties vk K K' := by
  intro X ξ ρ hX hξX hρ
  refine ⟨isSeparatedVariety_restrictedSpace hB hV hN hρ hX hξX, fun R' R₁ R₂ hR' h1 h2 => liesOver_unique hV hρ hX hR' h1 h2,
    fun R hR hRξ => isLocalSubalgebra_and_isEssentiallyFiniteType_residueImage hB hV hρ hX hξX R hR hRξ, fun O hO hOX hOξ => ?_,
    fun J R' R hR' hb => restrictIdeal_eq_span_residueImageSet hV hρ hX J hR' hb,
    fun J' hJ => ⟨isCoherentIdealSheaf_preimageIdeal hB hV hI hN hρ hX hξX (isCoherentIdealSheaf_closureIdeal hCl hϖ hX hξX hρ) J' hJ,
      fun O hO hOX hOξ => generatedOn_preimageIdeal hB hV hI hN hρ hX hξX hO hOX hOξ J' hJ⟩⟩
  have hc := mem_spec_and_isChart_normalization_image hV hN hρ hX hξX hO hOX hOξ
  exact ⟨hc.1, hc.2, mem_spec_normalization_iff hB hV hN hρ hX hξX hO hOX hOξ,
    fun J S hG => generatedOn_restrictIdeal_image hB hV hN hρ hX hξX hO hOX hOξ J S hG⟩

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.NormalizedClosureRestrictionProperties.NormalizationPreimage

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

theorem normalizedClosurePropertiesAtLevel {kk : Type u} [Field kk] (g : RankOneBase kk) : NormalizedClosurePropertiesAtLevel g :=
  fun L₀ _ _ _ _ _ _ hN => Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.NormalizedClosureRestrictionProperties.NormalizationPreimage.normalizedClosureProperties_of_normalizationFinite (specLocalization_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L₀)) (varietyProperties_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L₀)) (idealSheafProperties_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L₀)) hN
    (fun _ _ _ _ _ hW hξ hne _ => isCoherentIdealSheaf_closureIdeal_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L₀) hW hξ hne) ⟨L₀.groundConstant, g.nrm⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
