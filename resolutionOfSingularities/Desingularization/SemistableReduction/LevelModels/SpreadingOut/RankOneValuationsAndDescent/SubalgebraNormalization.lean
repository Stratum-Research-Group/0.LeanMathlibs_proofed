import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ResidueImage
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.NormalizationAndDomination
noncomputable section
namespace Desingularization.SemistableReduction.LevelSubrings.ResidueImage
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'}

section
variable {L : Type u} [Field L] [Algebra k L]
theorem normalization_le_of_isValuationSubalgebra (hB : SpecLocalizationProperties vk) {A O : Subalgebra vk.integer L} (hO : IsValuationSubalgebra O) (hAO : A ≤ O) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A ≤ O :=
  Algebra.adjoin_le (fun _ hy => (hB.normal_val.1 hy) O hO hAO)

theorem mem_normalization (hB : SpecLocalizationProperties vk) {A : Subalgebra vk.integer L} {x : L} : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A ↔ IsIntegral A x :=
  ⟨fun hx => hB.normal_val.2 (fun O hO hAO => normalization_le_of_isValuationSubalgebra hB hO hAO hx),
    fun hx => Algebra.subset_adjoin hx⟩

theorem le_normalization (hB : SpecLocalizationProperties vk) (A : Subalgebra vk.integer L) : A ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A := fun x hx =>
  (mem_normalization hB).2 (hB.normal_val.2 (fun _ _ hAO => hAO hx))

theorem normalization_mono (hB : SpecLocalizationProperties vk) {A B : Subalgebra vk.integer L} (h : A ≤ B) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization B :=
  fun x hx => (mem_normalization hB).2 (hB.normal_val.2 (fun O hO hBO =>
    (hB.normal_val.1 ((mem_normalization hB).1 hx)) O hO (h.trans hBO)))

theorem normalization_le_of_isNormal (hB : SpecLocalizationProperties vk) {A R : Subalgebra vk.integer L} (h : A ≤ R) (hR : IsNormal R) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A ≤ R := fun x hx => hR x (hB.normal_val.2 (fun O hO hRO =>
    (hB.normal_val.1 ((mem_normalization hB).1 hx)) O hO (h.trans hRO)))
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

theorem exists_liesOver_of_mem_spec_normalization (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hρ : IsResidueMap ξ ρ) {X : ModelSpace vk K}
    (hX : IsSeparatedVariety X) (hξX : ξ ∈ X) {O : Subalgebra vk.integer K} (hO : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart O) (hOX : spec O ⊆ X) (hOξ : O ≤ ξ)
    {R' : Subalgebra vk.integer K'} (h : R' ∈ spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O))) :
    ∃ R ∈ spec O, LiesOver X ρ R' R ∧ R' ∈ spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ R)) := by
  have hl := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 h
  have hNR : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O) ≤ R' := hl.2.1
  have hOP : O ≤ preimage ρ R' := fun o ho =>
    mem_preimage.2 ⟨hOξ ho, hNR (le_normalization hB _ (apply_mem_residueImage ⟨o, hOξ ho⟩ ho))⟩
  obtain ⟨R, ⟨hRO, hdom⟩, -⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.existsUnique_mem_spec_dominates (isLocalSubalgebra_preimage hρ hl.1) hOP
  have hRξ : R ≤ ξ := hdom.1.trans (preimage_le R')
  have hRR' : residueImage ρ R ≤ R' := fun x hx => by
    obtain ⟨f, hf, rfl⟩ := mem_residueImage.1 hx
    exact (mem_preimage.1 (hdom.1 hf)).2
  have hb : LiesOver X ρ R' R := by
    refine ⟨hOX hRO, hRξ, hRR', fun x hx => ?_⟩
    obtain ⟨f, hf, rfl⟩ := exists_mem_nonunitsIn_of_mem_nonunitsIn_residueImage hρ hRξ hx
    exact ⟨hRR' (apply_mem_residueImage f hf.1), fun hu => (hdom.2 hf).2 (isUnitIn_preimage hρ f hu)⟩
  have hnorm : IsNormal R' := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.isNormal_of_mem_spec (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.isNormal_normalization hB _) h
  exact ⟨R, hRO, hb, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_of_le_of_le h (normalization_mono hB (residueImage_mono (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hRO)))
    (normalization_le_of_isNormal hB hRR' hnorm)⟩

theorem mem_spec_normalization_iff (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hρ : IsResidueMap ξ ρ) {X : ModelSpace vk K}
    (hX : IsSeparatedVariety X) (hξX : ξ ∈ X) {O : Subalgebra vk.integer K} (hO : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart O) (hOX : spec O ⊆ X) (hOξ : O ≤ ξ)
    (R' : Subalgebra vk.integer K') :
    R' ∈ spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) ↔ R' ∈ restrictedSpace X ρ ∧ ∃ R ∈ spec O, LiesOver X ρ R' R := by
  constructor
  · intro h
    obtain ⟨R, hRO, hb, hs⟩ := exists_liesOver_of_mem_spec_normalization hB hV hρ hX hξX hO hOX hOξ h
    exact ⟨⟨R, hb, hs⟩, R, hRO, hb⟩
  · rintro ⟨⟨R₀, hb₀, hs₀⟩, R, hRO, hb⟩
    have hl := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hs₀
    have e := eq_of_liesOver hV hρ hX hl.1 hb₀ hb
    subst e
    have hNR : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O) ≤ R' :=
      (normalization_mono hB (residueImage_mono (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hRO))).trans hl.2.1
    obtain ⟨R'', ⟨hR''N, hd⟩, -⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.existsUnique_mem_spec_dominates hl.1 hNR
    obtain ⟨R₁, -, hb₁, hs₁⟩ := exists_liesOver_of_mem_spec_normalization hB hV hρ hX hξX hO hOX hOξ hR''N
    have hb₁' : LiesOver X ρ R' R₁ := ⟨hb₁.1, hb₁.2.1, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.dominates_trans hd hb₁.2.2⟩
    have e := eq_of_liesOver hV hρ hX hl.1 hb₁' hb₀
    subst e
    obtain ⟨_, -, hu⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.existsUnique_mem_spec_dominates hl.1 hl.2.1
    have e1 := hu R' ⟨hs₀, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.dominates_refl R'⟩
    have e2 := hu R'' ⟨hs₁, hd⟩
    rw [e1, ← e2]; exact hR''N

end Desingularization.SemistableReduction.LevelSubrings.ResidueImage
