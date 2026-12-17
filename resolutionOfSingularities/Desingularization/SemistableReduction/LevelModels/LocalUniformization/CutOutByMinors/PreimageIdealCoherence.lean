import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.ColonIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.PreimageSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LocallyGeneratedIdeals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.NormalizedClosureRestrictionProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'}

theorem isGeneratedOn_preimageIdeal (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hN : NormalizationFinite vk) (hρ : IsResidueMap ξ ρ)
    {X : ModelSpace vk K} (hX : IsSeparatedVariety X) (hξX : ξ ∈ X) {O : Subalgebra vk.integer K} (hO : GlobalPrincipalization.IsAffineChart O)
    (hOX : spec O ⊆ X) (hOξ : O ≤ ξ) (J' : IdealSheaf vk K') (hJ : IsCoherentIdealSheaf (restrictedSpace X ρ) J') :
    IsGeneratedOn O (preimageIdeal X ρ J') {f | f ∈ O ∧ ∀ h : f ∈ ξ, ρ ⟨f, h⟩ ∈ sections (GlobalPrincipalization.normalization (residueImage ρ O)) J'} := by
  have hNc := (mem_spec_and_isAffineChart_normalization hV hN hρ hX hξX hO hOX hOξ).2
  have hiff := mem_spec_normalization_residueImage_iff hB hV hN hρ hX hξX hO hOX hOξ
  have hNX : spec (GlobalPrincipalization.normalization (residueImage ρ O)) ⊆ restrictedSpace X ρ := fun R' h => ((hiff R').1 h).1
  obtain ⟨T, -, hTNoether, -, hTe⟩ := hJ _ hNc hNX
  have hsec : sections (GlobalPrincipalization.normalization (residueImage ρ O)) J' = span (GlobalPrincipalization.normalization (residueImage ρ O)) T :=
    (hI.sec_gen ⟨hTNoether, hTe⟩).1
  refine ⟨fun f hf => hf.1, fun R hRO => ?_⟩
  have hRl := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hRO
  have hS0R : {f | f ∈ O ∧ ∀ h : f ∈ ξ, ρ ⟨f, h⟩ ∈ sections (GlobalPrincipalization.normalization (residueImage ρ O)) J'} ⊆ (R : Set K) :=
    fun f hf => hRl.2.1 hf.1
  by_cases hRξ : R ≤ ξ
  swap
  · rw [preimageIdeal_eq_of_not_le hRξ]
    ext x
    constructor
    · intro hx
      obtain ⟨b, hbO, hbu, hbξ⟩ := exists_isUnitIn_not_isUnitIn_of_not_le hOξ hRl.2 hRξ
      have hbS : b ∈ {f | f ∈ O ∧ ∀ h : f ∈ ξ, ρ ⟨f, h⟩ ∈ sections (GlobalPrincipalization.normalization (residueImage ρ O)) J'} := by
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
    have haJ : ∀ R' ∈ spec (GlobalPrincipalization.normalization (residueImage ρ O)), LiesOver X ρ R' R → ρ a' ∈ span R' T := by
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
        have hR'N : localizationAt (GlobalPrincipalization.normalization (residueImage ρ O)) Q ∈ spec (GlobalPrincipalization.normalization (residueImage ρ O)) := ⟨Q, hQ, rfl⟩
        have h1 := haJ _ hR'N ⟨hOX hRO, hRξ, hd⟩
        obtain ⟨b, hbN, hbu, hbm⟩ := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_span_iff_of_isLocalizationOf (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isLocalizationOf_localizationAt hQ)).1 h1
        have hbI : (⟨b, hbN⟩ : GlobalPrincipalization.normalization (residueImage ρ O)) ∈ colonIdeal _ T (ρ a') := hbm
        exact (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.isUnitIn_localizationAt_iff hQ ⟨b, hbN⟩).1 hbu (hIQ hbI))
    have hmI' : (m : K') * ρ a' ∈ span (GlobalPrincipalization.normalization (residueImage ρ O)) T := hmI
    obtain ⟨t, c, htO, hcO, htu, hte⟩ := exists_residue_eq_mul_of_isUnitIn_residueImage hρ hRξ hRl.2 hmu
    have htS : (t : K) * a ∈ {f | f ∈ O ∧ ∀ h : f ∈ ξ, ρ ⟨f, h⟩ ∈ sections (GlobalPrincipalization.normalization (residueImage ρ O)) J'} := by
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
    have hsub : residueImageSet ρ {f | f ∈ O ∧ ∀ h : f ∈ ξ, ρ ⟨f, h⟩ ∈ sections (GlobalPrincipalization.normalization (residueImage ρ O)) J'} ⊆
        span R' T := by
      rintro z ⟨f, hf, rfl⟩
      rw [← hTe R' hR'N]
      exact (hf.2 f.2).2 R' hR'N
    obtain ⟨h2, hz⟩ := residue_mem_span_of_mem_span hRξ hb.2.2.1 (S := {f | f ∈ O ∧ ∀ h : f ∈ ξ, ρ ⟨f, h⟩ ∈ sections (GlobalPrincipalization.normalization (residueImage ρ O)) J'})
      (fun f hf => hOξ hf.1) hsub hx
    exact hz

theorem exists_finite_span_nonunits_of_mem_spec (hB : SpecLocalizationProperties vk) {X : ModelSpace vk K} (hCl : ξ ≠ ⊤ → IsCoherentIdealSheaf X (closureIdeal ξ)) {O : Subalgebra vk.integer K} (hO : GlobalPrincipalization.IsAffineChart O)
    (hOX : spec O ⊆ X) (hξO : ξ ∈ spec O) :
    ∃ P : Set K, P.Finite ∧ P ⊆ O ∧ (∀ f ∈ O, ¬ IsUnitIn ξ f → f ∈ span O P) ∧ ∀ f ∈ P, ¬ IsUnitIn ξ f := by
  by_cases hne : ξ = ⊤
  · refine ⟨∅, Set.finite_empty, Set.empty_subset _, fun f _ hf => ?_, fun f hf => absurd hf (Set.notMem_empty f)⟩
    have hf0 : f = 0 := by
      by_contra h0
      exact hf (hne ▸ ⟨Algebra.mem_top, h0, Algebra.mem_top⟩)
    rw [hf0]
    exact (Submodule.span O (∅ : Set K)).zero_mem
  · obtain ⟨P, hPf, hPO, -, hP⟩ := hCl hne O hO hOX
    refine ⟨P, hPf, hPO, fun f hfO hf => ?_, fun f hfP => ?_⟩
    · refine hB.span_local.2 fun R hR => ?_
      rw [← hP R hR]
      exact ⟨Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hR hfO, fun _ => ⟨Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hξO hfO, hf⟩⟩
    · have h1 : f ∈ closureIdeal ξ ξ := by
        rw [hP ξ hξO]
        exact Submodule.subset_span hfP
      exact (h1.2 le_rfl).2

theorem isCoherentIdealSheaf_preimageIdeal (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hN : NormalizationFinite vk) (hρ : IsResidueMap ξ ρ)
    {X : ModelSpace vk K} (hX : IsSeparatedVariety X) (hξX : ξ ∈ X) (hCl : ξ ≠ ⊤ → IsCoherentIdealSheaf X (closureIdeal ξ)) (J' : IdealSheaf vk K') (hJ : IsCoherentIdealSheaf (restrictedSpace X ρ) J') :
    IsCoherentIdealSheaf X (preimageIdeal X ρ J') := by
  apply hI.loc
  intro R hR
  by_cases hRξ : R ≤ ξ
  · obtain ⟨O, hO, hRO, hOX⟩ := hV.pt hX hR
    have hOξ : O ≤ ξ := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hRO).trans hRξ
    have hG := isGeneratedOn_preimageIdeal hB hV hI hN hρ hX hξX hO hOX hOξ J' hJ
    have hcN := mem_spec_and_isAffineChart_normalization hV hN hρ hX hξX hO hOX hOξ
    have hiff := mem_spec_normalization_residueImage_iff hB hV hN hρ hX hξX hO hOX hOξ
    have hNX : spec (GlobalPrincipalization.normalization (residueImage ρ O)) ⊆ restrictedSpace X ρ := fun R' h => ((hiff R').1 h).1
    obtain ⟨T, hTf, hTNoether, ⟨t, htT, ht0⟩, hTe⟩ := hJ _ hcN.2 hNX
    have hsec : sections (GlobalPrincipalization.normalization (residueImage ρ O)) J' = span (GlobalPrincipalization.normalization (residueImage ρ O)) T :=
      (hI.sec_gen ⟨hTNoether, hTe⟩).1
    have hfr := isFractionSubalgebra_residueImage hρ hcN.1
    obtain ⟨U, hUf, hU⟩ := (hN (fg_residueImage hO.1 hOξ) hfr).2
    obtain ⟨P, hPf, hPO, hP, hP'⟩ := exists_finite_span_nonunits_of_mem_spec hB hCl hO hOX hcN.1
    obtain ⟨S, hSf, hSO, hS⟩ := exists_finite_span_eq_preimage_span hB hρ hO hOξ hfr hPf hPO hP hP' (hUf.image2 (fun u t => u * t) hTf)
    rw [← span_eq_span_mul_of_eq_span (le_normalization hB _) hU T, ← hsec] at hS
    have hSe : {f | f ∈ O ∧ ∀ h : f ∈ ξ, ρ ⟨f, h⟩ ∈ sections (GlobalPrincipalization.normalization (residueImage ρ O)) J'} = span O S := by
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
    have ha'S : a' ∈ span (GlobalPrincipalization.normalization (residueImage ρ O)) T := by
      have := mul_mem_span (le_normalization hB _ hb') (Submodule.subset_span htT : t ∈ span _ T)
      rwa [hab, mul_div_cancel₀ _ hb0] at this
    obtain ⟨f, hfO, rfl⟩ := mem_residueImage.1 ha'
    have hfS : (f : K) ∈ span O S := by
      rw [← hSe]
      refine ⟨hfO, fun h => ?_⟩
      rw [hsec]
      exact ha'S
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

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.NormalizedClosureRestrictionProperties
