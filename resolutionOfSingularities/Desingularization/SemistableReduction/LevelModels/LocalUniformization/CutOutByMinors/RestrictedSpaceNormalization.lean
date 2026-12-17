import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.ResidueImagePreimage
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.NormalizedClosureRestrictionProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'}

section
variable {L : Type u} [Field L] [Algebra k L]
theorem normalization_le_of_isValuationSubalgebra (hB : SpecLocalizationProperties vk) {A O : Subalgebra vk.integer L} (hO : IsValuationSubalgebra O) (hAO : A ≤ O) :
    GlobalPrincipalization.normalization A ≤ O :=
  Algebra.adjoin_le (fun _ hy => (hB.normal_val.1 hy) O hO hAO)

theorem mem_normalization_iff (hB : SpecLocalizationProperties vk) {A : Subalgebra vk.integer L} {x : L} : x ∈ GlobalPrincipalization.normalization A ↔ IsIntegral A x :=
  ⟨fun hx => hB.normal_val.2 (fun O hO hAO => normalization_le_of_isValuationSubalgebra hB hO hAO hx),
    fun hx => Algebra.subset_adjoin hx⟩

theorem le_normalization (hB : SpecLocalizationProperties vk) (A : Subalgebra vk.integer L) : A ≤ GlobalPrincipalization.normalization A := fun x hx =>
  (mem_normalization_iff hB).2 (hB.normal_val.2 (fun _ _ hAO => hAO hx))

theorem normalization_mono (hB : SpecLocalizationProperties vk) {A B : Subalgebra vk.integer L} (h : A ≤ B) : GlobalPrincipalization.normalization A ≤ GlobalPrincipalization.normalization B :=
  fun x hx => (mem_normalization_iff hB).2 (hB.normal_val.2 (fun O hO hBO =>
    (hB.normal_val.1 ((mem_normalization_iff hB).1 hx)) O hO (h.trans hBO)))

theorem normalization_le_of_isNormal (hB : SpecLocalizationProperties vk) {A R : Subalgebra vk.integer L} (h : A ≤ R) (hR : IsNormal R) :
    GlobalPrincipalization.normalization A ≤ R := fun x hx => hR x (hB.normal_val.2 (fun O hO hRO =>
    (hB.normal_val.1 ((mem_normalization_iff hB).1 hx)) O hO (h.trans hRO)))

theorem normalization_eq_self_of_isNormal (hB : SpecLocalizationProperties vk) {A : Subalgebra vk.integer L} (hA : IsNormal A) : GlobalPrincipalization.normalization A = A :=
  le_antisymm (normalization_le_of_isNormal hB le_rfl hA) (le_normalization hB A)
end

theorem fg_residueImage {O : Subalgebra vk.integer K} (hO : O.FG) (hOξ : O ≤ ξ) : (residueImage ρ O).FG := by
  unfold residueImage
  apply Subalgebra.FG.map
  apply Subalgebra.fg_of_fg_map _ ξ.val Subtype.val_injective
  have : (O.comap ξ.val).map ξ.val = O := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, hOξ hx⟩, hx, rfl⟩
  rw [this]; exact hO

theorem isFractionSubalgebra_residueImage (hρ : IsResidueMap ξ ρ) {O : Subalgebra vk.integer K} (hξ : ξ ∈ spec O) : IsFractionSubalgebra (residueImage ρ O) := by
  have hl := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hξ).2
  have h := isLocalizationOf_residueImage hρ le_rfl hl
  intro x
  obtain ⟨f, rfl⟩ := hρ.1 x
  obtain ⟨a, ha, b, hb, hbu, e⟩ := h.2 _ (map_mem_residueImage f f.2)
  exact ⟨a, ha, b, hb, hbu.2.1, e⟩

theorem mem_spec_and_isAffineChart_normalization (hV : VarietyProperties vk) (hN : NormalizationFinite vk) (hρ : IsResidueMap ξ ρ) {X : ModelSpace vk K} (hX : IsSeparatedVariety X)
    (hξX : ξ ∈ X) {O : Subalgebra vk.integer K} (hO : GlobalPrincipalization.IsAffineChart O) (hOX : spec O ⊆ X) (hOξ : O ≤ ξ) :
    ξ ∈ spec O ∧ GlobalPrincipalization.IsAffineChart (GlobalPrincipalization.normalization (residueImage ρ O)) := by
  have hξ := hV.chart_mem hX hOX hξX hOξ
  exact ⟨hξ, (hN (fg_residueImage hO.1 hOξ) (isFractionSubalgebra_residueImage hρ hξ)).1⟩

theorem exists_liesOver_of_mem_spec_normalization (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hN : NormalizationFinite vk) (hρ : IsResidueMap ξ ρ) {X : ModelSpace vk K}
    (hX : IsSeparatedVariety X) (hξX : ξ ∈ X) {O : Subalgebra vk.integer K} (hO : GlobalPrincipalization.IsAffineChart O) (hOX : spec O ⊆ X) (hOξ : O ≤ ξ)
    {R' : Subalgebra vk.integer K'} (h : R' ∈ spec (GlobalPrincipalization.normalization (residueImage ρ O))) :
    ∃ R ∈ spec O, LiesOver X ρ R' R ∧ R' ∈ spec (GlobalPrincipalization.normalization (residueImage ρ R)) := by
  have hl := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 h
  have hNR : GlobalPrincipalization.normalization (residueImage ρ O) ≤ R' := hl.2.1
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
  have hnorm : IsNormal R' := (hB.pt ⟨_, (mem_spec_and_isAffineChart_normalization hV hN hρ hX hξX hO hOX hOξ).2, h⟩).2.1
  exact ⟨R, hRO, hb, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_of_le_of_le h (normalization_mono hB (residueImage_mono (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hRO)))
    (normalization_le_of_isNormal hB hRR' hnorm)⟩

theorem mem_spec_normalization_residueImage_iff (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hN : NormalizationFinite vk) (hρ : IsResidueMap ξ ρ) {X : ModelSpace vk K}
    (hX : IsSeparatedVariety X) (hξX : ξ ∈ X) {O : Subalgebra vk.integer K} (hO : GlobalPrincipalization.IsAffineChart O) (hOX : spec O ⊆ X) (hOξ : O ≤ ξ)
    (R' : Subalgebra vk.integer K') :
    R' ∈ spec (GlobalPrincipalization.normalization (residueImage ρ O)) ↔ R' ∈ restrictedSpace X ρ ∧ ∃ R ∈ spec O, LiesOver X ρ R' R := by
  constructor
  · intro h
    obtain ⟨R, hRO, hb, hs⟩ := exists_liesOver_of_mem_spec_normalization hB hV hN hρ hX hξX hO hOX hOξ h
    exact ⟨⟨R, hb, hs⟩, R, hRO, hb⟩
  · rintro ⟨⟨R₀, hb₀, hs₀⟩, R, hRO, hb⟩
    have hl := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hs₀
    have e := liesOver_unique hV hρ hX hl.1 hb₀ hb
    subst e
    have hNR : GlobalPrincipalization.normalization (residueImage ρ O) ≤ R' :=
      (normalization_mono hB (residueImage_mono (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hRO))).trans hl.2.1
    obtain ⟨R'', ⟨hR''N, hd⟩, -⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.existsUnique_mem_spec_dominates hl.1 hNR
    obtain ⟨R₁, -, hb₁, hs₁⟩ := exists_liesOver_of_mem_spec_normalization hB hV hN hρ hX hξX hO hOX hOξ hR''N
    have hb₁' : LiesOver X ρ R' R₁ := ⟨hb₁.1, hb₁.2.1, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.dominates_trans hd hb₁.2.2⟩
    have e := liesOver_unique hV hρ hX hl.1 hb₁' hb₀
    subst e
    obtain ⟨_, -, hu⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.existsUnique_mem_spec_dominates hl.1 hl.2.1
    have e1 := hu R' ⟨hs₀, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.dominates_refl R'⟩
    have e2 := hu R'' ⟨hs₁, hd⟩
    rw [e1, ← e2]; exact hR''N

theorem isSeparatedVariety_restrictedSpace (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hN : NormalizationFinite vk) (hρ : IsResidueMap ξ ρ) {X : ModelSpace vk K}
    (hX : IsSeparatedVariety X) (hξX : ξ ∈ X) : IsSeparatedVariety (restrictedSpace X ρ) := by
  obtain ⟨⟨s, hsf, -, hsc, hXe⟩, -⟩ := id hX
  have hsX : ∀ A ∈ s, spec A ⊆ X := fun A hA R hR => by
    rw [hXe]; exact Set.mem_biUnion hA hR
  have hmem : ∀ R ∈ X, ∃ A ∈ s, R ∈ spec A := fun R hR => by
    rw [hXe] at hR
    simpa using hR
  refine ⟨⟨(fun A => GlobalPrincipalization.normalization (residueImage ρ A)) '' {A | A ∈ s ∧ A ≤ ξ}, (hsf.subset (fun A (h : A ∈ {A | A ∈ s ∧ A ≤ ξ}) => h.1)).image _,
    ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨A, hA, hξA⟩ := hmem ξ hξX
    exact ⟨_, A, ⟨hA, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hξA⟩, rfl⟩
  · rintro _ ⟨A, ⟨hA, hAξ⟩, rfl⟩
    exact (mem_spec_and_isAffineChart_normalization hV hN hρ hX hξX (hsc A hA) (hsX A hA) hAξ).2
  · ext R'
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_setOf_eq, exists_prop]
    constructor
    · intro h
      obtain ⟨R, hb, -⟩ := id h
      obtain ⟨A, hA, hRA⟩ := hmem R hb.1
      have hAξ : A ≤ ξ := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hRA).trans hb.2.1
      refine ⟨_, ⟨A, ⟨hA, hAξ⟩, rfl⟩, ?_⟩
      exact (mem_spec_normalization_residueImage_iff hB hV hN hρ hX hξX (hsc A hA) (hsX A hA) hAξ R').2 ⟨h, R, hRA, hb⟩
    · rintro ⟨_, ⟨A, ⟨hA, hAξ⟩, rfl⟩, h⟩
      exact ((mem_spec_normalization_residueImage_iff hB hV hN hρ hX hξX (hsc A hA) (hsX A hA) hAξ R').1 h).1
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

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.NormalizedClosureRestrictionProperties
