import Desingularization.SemistableReduction.SncBlowups.ColonIdeal
namespace Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra

universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

theorem isGeneratedOn_preimageIdeal (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizationFinite k) (hρ : IsResidueMap ξ ρ)
    {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hξX : ξ ∈ X) {O : Subalgebra k K} (hO : Desingularization.LogRegularModels.IsAffineChart O)
    (hOX : Desingularization.LogRegularModels.spec O ⊆ X) (hOξ : O ≤ ξ) (J' : Desingularization.LogRegularModels.IdealSheaf k K') (hJ : Desingularization.LogRegularModels.IsCoherentIdeal (restrictSpace X ρ) J') :
    IsGeneratedOn O (preimageIdeal X ρ J') {f | f ∈ O ∧ ∀ h : f ∈ ξ, ρ ⟨f, h⟩ ∈ sections (Desingularization.LogRegularModels.normalization (residueImage ρ O)) J'} := by
  have hNc := (isAffineChart_normalization_residueImage hV hN hρ hX hξX hO hOX hOξ).2
  have hiff := mem_spec_normalization_residueImage_iff hB hV hN hρ hX hξX hO hOX hOξ
  have hNX : Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (residueImage ρ O)) ⊆ restrictSpace X ρ := fun R' h => ((hiff R').1 h).1
  obtain ⟨T, -, hTN, -, hTe⟩ := hJ _ hNc hNX
  have hsec : sections (Desingularization.LogRegularModels.normalization (residueImage ρ O)) J' = Desingularization.LogRegularModels.spanIn (Desingularization.LogRegularModels.normalization (residueImage ρ O)) T :=
    (hI.sec_gen ⟨hTN, hTe⟩).1
  refine ⟨fun f hf => hf.1, fun R hRO => ?_⟩
  have hRl := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hRO
  have hS0R : {f | f ∈ O ∧ ∀ h : f ∈ ξ, ρ ⟨f, h⟩ ∈ sections (Desingularization.LogRegularModels.normalization (residueImage ρ O)) J'} ⊆ (R : Set K) :=
    fun f hf => hRl.2.1 hf.1
  by_cases hRξ : R ≤ ξ
  swap
  · rw [preimageIdeal_of_not_le hRξ]
    ext x
    constructor
    · intro hx
      obtain ⟨b, hbO, hbu, hbξ⟩ := exists_isUnitIn_not_isUnitIn_of_not_le hOξ hRl.2 hRξ
      have hbS : b ∈ {f | f ∈ O ∧ ∀ h : f ∈ ξ, ρ ⟨f, h⟩ ∈ sections (Desingularization.LogRegularModels.normalization (residueImage ρ O)) J'} := by
        refine ⟨hbO, fun h => ?_⟩
        have : ρ ⟨b, h⟩ = 0 := (hρ.2 _).2 hbξ
        rw [this, hsec]
        exact (Submodule.span _ T).zero_mem
      have := mul_mem_spanIn (R.mul_mem hx hbu.2.2) (Submodule.subset_span hbS)
      rwa [mul_assoc, inv_mul_cancel₀ hbu.2.1, mul_one] at this
    · exact fun hx => spanIn_subset hS0R hx
  ext x
  constructor
  · rintro ⟨hxR, hx'⟩
    obtain ⟨a, haO, s, hsO, hsu, rfl⟩ := hRl.2.2 _ hxR
    let a' : ξ := ⟨a, hOξ haO⟩
    let s' : ξ := ⟨s, hOξ hsO⟩
    have hxξ : a / s ∈ ξ := hRξ hxR
    have haJ : ∀ R' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (residueImage ρ O)), LiesOverPoint X ρ R' R → ρ a' ∈ Desingularization.LogRegularModels.spanIn R' T := by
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
      exact mul_mem_spanIn (hb.2.2.1 (apply_mem_residueImage s' (hRl.2.1 hsO))) h1
    obtain ⟨m, hmu, hmI⟩ := exists_isUnitIn_inclusion_mem_of_forall_prime hB (le_normalization hB (residueImage ρ O)) (fun n hn => (mem_normalization hB).1 hn)
      (residueImage_mem_spec hρ hRξ hRO) (colonIdeal _ T (ρ a')) (by
        intro Q hQ hd hIQ
        have hR'N : Desingularization.LogRegularModels.localizationAt (Desingularization.LogRegularModels.normalization (residueImage ρ O)) Q ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (residueImage ρ O)) := ⟨Q, hQ, rfl⟩
        have h1 := haJ _ hR'N ⟨hOX hRO, hRξ, hd⟩
        obtain ⟨b, hbN, hbu, hbm⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spanIn_iff_exists_isUnitIn_mul (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalizationOf_localizationAt hQ)).1 h1
        have hbI : (⟨b, hbN⟩ : Desingularization.LogRegularModels.normalization (residueImage ρ O)) ∈ colonIdeal _ T (ρ a') := hbm
        exact (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff hQ ⟨b, hbN⟩).1 hbu (hIQ hbI))
    have hmI' : (m : K') * ρ a' ∈ Desingularization.LogRegularModels.spanIn (Desingularization.LogRegularModels.normalization (residueImage ρ O)) T := hmI
    obtain ⟨t, c, htO, hcO, htu, hte⟩ := exists_apply_eq_mul_of_isUnitIn_residueImage hρ hRξ hRl.2 hmu
    have htS : (t : K) * a ∈ {f | f ∈ O ∧ ∀ h : f ∈ ξ, ρ ⟨f, h⟩ ∈ sections (Desingularization.LogRegularModels.normalization (residueImage ρ O)) J'} := by
      refine ⟨O.mul_mem htO haO, fun h => ?_⟩
      have e : ρ ⟨(t : K) * a, h⟩ = ρ t * ρ a' := by rw [← map_mul]; rfl
      have e2 : ρ t * ρ a' = ρ c * ((m : K') * ρ a') := by rw [hte]; ring
      rw [e, e2, hsec]
      exact mul_mem_spanIn (le_normalization hB _ (apply_mem_residueImage c hcO)) hmI'
    have hts : Desingularization.LogRegularModels.IsUnitIn R ((t : K) * s) := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul htu hsu
    have := mul_mem_spanIn hts.2.2 (Submodule.subset_span htS)
    have e : ((t : K) * s)⁻¹ * ((t : K) * a) = a / s := by
      field_simp [htu.2.1, hsu.2.1]
    rwa [e] at this
  · intro hx
    refine ⟨spanIn_subset hS0R hx, fun h R' hR' hb => ?_⟩
    have hR'N := (hiff R').2 ⟨hR', R, hRO, hb⟩
    rw [hTe R' hR'N]
    have hsub : residueImageSet ρ {f | f ∈ O ∧ ∀ h : f ∈ ξ, ρ ⟨f, h⟩ ∈ sections (Desingularization.LogRegularModels.normalization (residueImage ρ O)) J'} ⊆
        Desingularization.LogRegularModels.spanIn R' T := by
      rintro z ⟨f, hf, rfl⟩
      rw [← hTe R' hR'N]
      exact (hf.2 f.2).2 R' hR'N
    obtain ⟨h2, hz⟩ := exists_apply_mem_spanIn_of_mem_spanIn hRξ hb.2.2.1 (by intro f hf; exact hOξ hf.1) hsub hx
    exact hz

theorem isCoherentIdeal_preimageIdeal (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizationFinite k) (hρ : IsResidueMap ξ ρ)
    {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hξX : ξ ∈ X) (J' : Desingularization.LogRegularModels.IdealSheaf k K') (hJ : Desingularization.LogRegularModels.IsCoherentIdeal (restrictSpace X ρ) J') :
    Desingularization.LogRegularModels.IsCoherentIdeal X (preimageIdeal X ρ J') := by
  apply hI.loc
  intro R hR
  by_cases hRξ : R ≤ ξ
  · obtain ⟨O, hO, hRO, hOX⟩ := hV.pt hX hR
    have hOξ : O ≤ ξ := (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hRO).trans hRξ
    refine ⟨O, _, hO, hRO, isGeneratedOn_preimageIdeal hB hV hI hN hρ hX hξX hO hOX hOξ J' hJ, ?_⟩
    have hcN := isAffineChart_normalization_residueImage hV hN hρ hX hξX hO hOX hOξ
    have hiff := mem_spec_normalization_residueImage_iff hB hV hN hρ hX hξX hO hOX hOξ
    have hNX : Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (residueImage ρ O)) ⊆ restrictSpace X ρ := fun R' h => ((hiff R').1 h).1
    obtain ⟨T, -, hTN, ⟨t, htT, ht0⟩, hTe⟩ := hJ _ hcN.2 hNX
    have hsec : sections (Desingularization.LogRegularModels.normalization (residueImage ρ O)) J' = Desingularization.LogRegularModels.spanIn (Desingularization.LogRegularModels.normalization (residueImage ρ O)) T :=
      (hI.sec_gen ⟨hTN, hTe⟩).1
    obtain ⟨a', ha', b', hb', hb0, hab⟩ := spansFractionField_residueImage hρ hcN.1 t
    have ha'S : a' ∈ Desingularization.LogRegularModels.spanIn (Desingularization.LogRegularModels.normalization (residueImage ρ O)) T := by
      have := mul_mem_spanIn (le_normalization hB _ hb') (Submodule.subset_span htT : t ∈ Desingularization.LogRegularModels.spanIn _ T)
      rwa [hab, mul_div_cancel₀ _ hb0] at this
    obtain ⟨f, hfO, rfl⟩ := mem_residueImage.1 ha'
    refine ⟨f, ⟨hfO, fun h => ?_⟩, fun hf0 => ?_⟩
    · rw [hsec]
      exact ha'S
    · have : f = 0 := Subtype.ext hf0
      rw [this, map_zero, zero_div] at hab
      exact ht0 hab
  · have hne : ξ ≠ ⊤ := fun h => hRξ (h ▸ le_top)
    obtain ⟨-, hop⟩ := hI.closure hX hξX hne
    obtain ⟨A, hA, hRA, hAsub⟩ := hop.2 R ⟨hR, hRξ⟩
    refine ⟨A, {1}, hA, hRA, ⟨Set.singleton_subset_iff.2 A.one_mem, fun R₁ hR₁ => ?_⟩, 1, rfl, one_ne_zero⟩
    rw [preimageIdeal_of_not_le (hAsub hR₁).2, spanIn_one]

end Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties
