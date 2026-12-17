import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.ResidueMapRestriction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.CutOutProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.SemistableOfSemistableStratum
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {R ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'}

theorem isLocalSubalgebra_image (hR : IsLocalSubalgebra R) (hρ : IsResidueMap ξ ρ) (h : R ≤ ξ) : IsLocalSubalgebra (residueImage ρ R) := by
  intro x hx
  obtain ⟨b, rfl⟩ := (mem_residueImage_iff h).1 hx
  rcases hR _ b.2 with hb | hb
  · exact Or.inl (isUnitIn_residueMapRestrict hρ h b hb)
  · right
    have := isUnitIn_residueMapRestrict hρ h (1 - b) (by simpa using hb)
    simpa using this

theorem image_eq_map {A : Subalgebra vk.integer K} (h : A ≤ ξ) : residueImage ρ A = (⊤ : Subalgebra vk.integer A).map (residueMapRestrict ρ h) := by
  ext z; rw [mem_residueImage_iff h, Subalgebra.mem_map]
  constructor
  · rintro ⟨b, rfl⟩; exact ⟨b, trivial, rfl⟩
  · rintro ⟨b, _, rfl⟩; exact ⟨b, rfl⟩

theorem residueMap_ne_zero_of_isUnitIn (hρ : IsResidueMap ξ ρ) (f : ξ) (hf : IsUnitIn ξ (f : K)) : ρ f ≠ 0 := fun h0 => (hρ.2 f).1 h0 hf

theorem residueMap_div (hρ : IsResidueMap ξ ρ) (f a b : ξ) (hb : IsUnitIn ξ (b : K)) (hf : (f : K) = a / b) :
    ρ f = ρ a / ρ b := by
  have hb0 := residueMap_ne_zero_of_isUnitIn hρ b hb
  rw [eq_div_iff hb0, ← map_mul]; congr 1; apply Subtype.ext
  show (f : K) * b = a
  rw [hf, div_mul_cancel₀ _ hb.2.1]

theorem essentialPoint_image_of_isResidueMap (hR : IsEssentiallyFiniteType R) (hξ : ξ ∈ spec R) (hρ : IsResidueMap ξ ρ) : IsEssentiallyFiniteType (residueImage ρ R) := by
  obtain ⟨A, hfg, hfr, hA⟩ := hR
  have hAR : A ≤ R := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hA
  have hRξ : R ≤ ξ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hξ
  have hAξ : A ≤ ξ := hAR.trans hRξ
  have hξA : ξ ∈ spec A := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_trans hA hξ
  have hRloc := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hA
  refine ⟨residueImage ρ A, ?_, ?_, ?_⟩
  · rw [image_eq_map hAξ]
    exact Subalgebra.FG.map _ (Subalgebra.fg_top A |>.2 hfg)
  · intro x
    obtain ⟨f, rfl⟩ := hρ.1 x
    obtain ⟨a, ha, b, hb, hbu, hf⟩ := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hξA).2.2 f f.2
    refine ⟨residueMapRestrict ρ hAξ ⟨a, ha⟩, residueMapRestrict_mem_residueImage hAξ _, residueMapRestrict ρ hAξ ⟨b, hb⟩, residueMapRestrict_mem_residueImage hAξ _, residueMap_ne_zero_of_isUnitIn hρ _ hbu, ?_⟩
    exact residueMap_div hρ f _ _ hbu hf
  · refine Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.2 ⟨isLocalSubalgebra_image hRloc.1 hρ hRξ, ?_, ?_⟩
    · intro z hz
      obtain ⟨a, rfl⟩ := (mem_residueImage_iff hAξ).1 hz
      exact (mem_residueImage_iff hRξ).2 ⟨⟨a, hAR a.2⟩, rfl⟩
    · intro z hz
      obtain ⟨f, rfl⟩ := (mem_residueImage_iff hRξ).1 hz
      obtain ⟨a, ha, b, hb, hbu, hf⟩ := hRloc.2.2 f f.2
      refine ⟨residueMapRestrict ρ hAξ ⟨a, ha⟩, residueMapRestrict_mem_residueImage hAξ _, residueMapRestrict ρ hAξ ⟨b, hb⟩, residueMapRestrict_mem_residueImage hAξ _, ?_, ?_⟩
      · exact isUnitIn_residueMapRestrict hρ hRξ ⟨b, hAR hb⟩ hbu
      · exact residueMap_div hρ _ _ _ (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.mono hRξ hbu) hf

theorem le_of_closureIdeal_subset {ξ' : Subalgebra vk.integer K} (hξ : ξ ∈ spec R) (hξ' : ξ' ∈ spec R) (hcl : closureIdeal ξ' R ⊆ closureIdeal ξ R) : ξ ≤ ξ' := by
  have hRξ' : R ≤ ξ' := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hξ'
  have hRξ : R ≤ ξ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hξ
  intro x hx
  obtain ⟨a, ha, s, hs, hsu, rfl⟩ := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hξ).2.2 x hx
  have hsu' : IsUnitIn ξ' s := by
    by_contra hn
    have : s ∈ closureIdeal ξ' R := ⟨hs, fun _ => ⟨hRξ' hs, hn⟩⟩
    exact ((hcl this).2 hRξ).2 hsu
  rw [div_eq_mul_inv]; exact mul_mem (hRξ' ha) hsu'.2.2

theorem eq_of_closureIdeal_eq {ξ' : Subalgebra vk.integer K} (hξ : ξ ∈ spec R) (hξ' : ξ' ∈ spec R) (hcl : closureIdeal ξ' R = closureIdeal ξ R) : ξ = ξ' :=
  le_antisymm (le_of_closureIdeal_subset hξ hξ' hcl.le) (le_of_closureIdeal_subset hξ' hξ hcl.ge)

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.CutOutProperties
