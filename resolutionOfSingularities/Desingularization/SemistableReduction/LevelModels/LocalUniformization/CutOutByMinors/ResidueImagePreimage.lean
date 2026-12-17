import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.RestrictedFrames
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Basic
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.NormalizedClosureRestrictionProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'}

theorem mem_residueImage {R : Subalgebra vk.integer K} {x : K'} : x ∈ residueImage ρ R ↔ ∃ f : ξ, (f : K) ∈ R ∧ ρ f = x := by
  exact Iff.rfl

theorem map_mem_residueImage {R : Subalgebra vk.integer K} (f : ξ) (hf : (f : K) ∈ R) : ρ f ∈ residueImage ρ R := by
  exact mem_residueImage.2 ⟨f, hf, rfl⟩

theorem residueImage_mono {R S : Subalgebra vk.integer K} (h : R ≤ S) : residueImage ρ R ≤ residueImage ρ S := by
  intro x hx
  obtain ⟨f, hf, rfl⟩ := mem_residueImage.1 hx
  exact map_mem_residueImage f (h hf)

theorem map_ne_zero_iff_isUnitIn (hρ : IsResidueMap ξ ρ) (f : ξ) : ρ f ≠ 0 ↔ IsUnitIn ξ (f : K) := by
  rw [Ne, hρ.2 f, not_not]

theorem isUnitIn_of_le {R : Subalgebra vk.integer K} (h : R ≤ ξ) {x : K} (hx : IsUnitIn R x) : IsUnitIn ξ x := by
  exact ⟨h hx.1, hx.2.1, h hx.2.2⟩

def unitInv (f : ξ) (h : IsUnitIn ξ (f : K)) : ξ := ⟨(f : K)⁻¹, h.2.2⟩

theorem mul_unitInv (f : ξ) (h : IsUnitIn ξ (f : K)) : f * unitInv f h = 1 := by
  apply Subtype.ext
  show (f : K) * (f : K)⁻¹ = 1
  exact mul_inv_cancel₀ h.2.1

theorem map_unitInv (f : ξ) (h : IsUnitIn ξ (f : K)) : ρ (unitInv f h) = (ρ f)⁻¹ := by
  have e := congrArg ρ (mul_unitInv f h)
  rw [map_mul, map_one] at e
  exact eq_inv_of_mul_eq_one_right e

theorem isUnitIn_residueImage (hρ : IsResidueMap ξ ρ) {R : Subalgebra vk.integer K} (hRξ : R ≤ ξ) (f : ξ) (hf : IsUnitIn R (f : K)) :
    IsUnitIn (residueImage ρ R) (ρ f) := by
  have hξ : IsUnitIn ξ (f : K) := isUnitIn_of_le hRξ hf
  refine ⟨map_mem_residueImage f hf.1, (map_ne_zero_iff_isUnitIn hρ f).2 hξ, ?_⟩
  rw [← map_unitInv f hξ]
  exact map_mem_residueImage _ hf.2.2

theorem isLocalSubalgebra_residueImage (hρ : IsResidueMap ξ ρ) {R : Subalgebra vk.integer K} (hRξ : R ≤ ξ) (hR : IsLocalSubalgebra R) :
    IsLocalSubalgebra (residueImage ρ R) := by
  intro x hx
  obtain ⟨f, hf, rfl⟩ := mem_residueImage.1 hx
  rcases hR _ hf with h | h
  · exact Or.inl (isUnitIn_residueImage hρ hRξ f h)
  · right
    have e : (1 : K') - ρ f = ρ (1 - f) := by rw [map_sub, map_one]
    rw [e]
    exact isUnitIn_residueImage hρ hRξ (1 - f) h

theorem mem_nonunitsIn_residueImage (hρ : IsResidueMap ξ ρ) {R : Subalgebra vk.integer K} (hRξ : R ≤ ξ) (hR : IsLocalSubalgebra R) (f : ξ)
    (hf : (f : K) ∈ nonunitsIn R) : ρ f ∈ nonunitsIn (residueImage ρ R) := by
  refine ⟨map_mem_residueImage f hf.1, fun hu => ?_⟩
  obtain ⟨g, hgR, hg⟩ := mem_residueImage.1 hu.2.2
  have hfg : ρ (1 - f * g) = 0 := by
    rw [map_sub, map_one, map_mul, hg, mul_inv_cancel₀ hu.2.1, sub_self]
  have hmem : ((f * g : ξ) : K) ∈ R := R.mul_mem hf.1 hgR
  rcases hR _ hmem with h | h
  · exact hf.2 (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.of_mul_left h hf.1 hgR)
  · exact (hρ.2 _).1 hfg (isUnitIn_of_le hRξ h)

theorem exists_mem_nonunitsIn_of_mem_residueImage (hρ : IsResidueMap ξ ρ) {R : Subalgebra vk.integer K} (hRξ : R ≤ ξ) {x : K'}
    (hx : x ∈ nonunitsIn (residueImage ρ R)) : ∃ f : ξ, (f : K) ∈ nonunitsIn R ∧ ρ f = x := by
  obtain ⟨f, hfR, rfl⟩ := mem_residueImage.1 hx.1
  exact ⟨f, ⟨hfR, fun hu => hx.2 (isUnitIn_residueImage hρ hRξ f hu)⟩, rfl⟩

theorem isLocalizationOf_residueImage (hρ : IsResidueMap ξ ρ) {A R : Subalgebra vk.integer K} (hRξ : R ≤ ξ) (h : IsLocalizationOf A R) :
    IsLocalizationOf (residueImage ρ A) (residueImage ρ R) := by
  refine ⟨residueImage_mono h.1, fun x hx => ?_⟩
  obtain ⟨f, hfR, rfl⟩ := mem_residueImage.1 hx
  obtain ⟨a, haA, b, hbA, hb, hfab⟩ := h.2 _ hfR
  have hAξ : A ≤ ξ := h.1.trans hRξ
  have hbu := isUnitIn_residueImage hρ hRξ ⟨b, hAξ hbA⟩ hb
  refine ⟨ρ ⟨a, hAξ haA⟩, map_mem_residueImage _ haA, ρ ⟨b, hAξ hbA⟩, map_mem_residueImage _ hbA, hbu, ?_⟩
  have hmul : f * ⟨b, hAξ hbA⟩ = ⟨a, hAξ haA⟩ := by
    apply Subtype.ext
    show (f : K) * b = a
    rw [hfab, div_mul_cancel₀ a hb.2.1]
  rw [eq_div_iff hbu.2.1, ← map_mul, hmul]

theorem residueImage_mem_spec (hρ : IsResidueMap ξ ρ) {A R : Subalgebra vk.integer K} (hRξ : R ≤ ξ) (h : R ∈ spec A) :
    residueImage ρ R ∈ spec (residueImage ρ A) := by
  obtain ⟨hl, hloc⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 h
  exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.2
    ⟨isLocalSubalgebra_residueImage hρ hRξ hl, isLocalizationOf_residueImage hρ hRξ hloc⟩

def residuePreimage (ρ : ξ →ₐ[vk.integer] K') (R' : Subalgebra vk.integer K') : Subalgebra vk.integer K := (R'.comap ρ).map ξ.val

theorem mem_residuePreimage {R' : Subalgebra vk.integer K'} {x : K} : x ∈ residuePreimage ρ R' ↔ ∃ h : x ∈ ξ, ρ ⟨x, h⟩ ∈ R' := by
  rw [residuePreimage, Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨h, hx⟩
    exact ⟨⟨x, h⟩, hx, rfl⟩

theorem residuePreimage_le (R' : Subalgebra vk.integer K') : residuePreimage ρ R' ≤ ξ := by
  intro x hx
  exact (mem_residuePreimage.1 hx).1

theorem isUnitIn_residuePreimage (hρ : IsResidueMap ξ ρ) {R' : Subalgebra vk.integer K'} (f : ξ) (hf : IsUnitIn R' (ρ f)) :
    IsUnitIn (residuePreimage ρ R') (f : K) := by
  have hξ := (map_ne_zero_iff_isUnitIn hρ f).1 hf.2.1
  refine ⟨mem_residuePreimage.2 ⟨f.2, hf.1⟩, hξ.2.1, mem_residuePreimage.2 ⟨hξ.2.2, ?_⟩⟩
  show ρ (unitInv f hξ) ∈ R'
  rw [map_unitInv]
  exact hf.2.2

theorem isUnitIn_of_residuePreimage (hρ : IsResidueMap ξ ρ) {R' : Subalgebra vk.integer K'} (f : ξ) (hf : IsUnitIn (residuePreimage ρ R') (f : K)) :
    IsUnitIn R' (ρ f) := by
  obtain ⟨_, h1⟩ := mem_residuePreimage.1 hf.1
  obtain ⟨h2, h3⟩ := mem_residuePreimage.1 hf.2.2
  have hξ : IsUnitIn ξ (f : K) := ⟨f.2, hf.2.1, h2⟩
  refine ⟨h1, (map_ne_zero_iff_isUnitIn hρ f).2 hξ, ?_⟩
  rw [← map_unitInv f hξ]
  exact h3

theorem isLocalSubalgebra_residuePreimage (hρ : IsResidueMap ξ ρ) {R' : Subalgebra vk.integer K'} (hR' : IsLocalSubalgebra R') : IsLocalSubalgebra (residuePreimage ρ R') := by
  intro x hx
  obtain ⟨h, hy⟩ := mem_residuePreimage.1 hx
  rcases hR' _ hy with hu | hu
  · exact Or.inl (isUnitIn_residuePreimage hρ ⟨x, h⟩ hu)
  · right
    have hu' : IsUnitIn R' (ρ (1 - ⟨x, h⟩ : ξ)) := by rw [map_sub, map_one]; exact hu
    have := isUnitIn_residuePreimage hρ (1 - ⟨x, h⟩ : ξ) hu'
    exact this

theorem dominates_residuePreimage (hρ : IsResidueMap ξ ρ) {R : Subalgebra vk.integer K} {R' : Subalgebra vk.integer K'} (hRξ : R ≤ ξ) (hR : IsLocalSubalgebra R)
    (hd : Dominates R' (residueImage ρ R)) : Dominates (residuePreimage ρ R') R := by
  have hle : R ≤ residuePreimage ρ R' := fun x hx =>
    mem_residuePreimage.2 ⟨hRξ hx, hd.1 (map_mem_residueImage ⟨x, hRξ hx⟩ hx)⟩
  refine ⟨hle, fun x hx => ⟨hle hx.1, fun hu => ?_⟩⟩
  have h1 := hd.2 (mem_nonunitsIn_residueImage hρ hRξ hR ⟨x, hRξ hx.1⟩ hx)
  exact h1.2 (isUnitIn_of_residuePreimage hρ ⟨x, hRξ hx.1⟩ hu)

theorem isLocalSubalgebra_of_mem (hV : VarietyProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {R : Subalgebra vk.integer K} (hR : R ∈ X) :
    IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hV.pt hX hR
  exact (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hRA).1

theorem liesOver_unique (hV : VarietyProperties vk) (hρ : IsResidueMap ξ ρ) {X : ModelSpace vk K} (hX : IsSeparatedVariety X)
    {R' : Subalgebra vk.integer K'} {R₁ R₂ : Subalgebra vk.integer K} (hR' : IsLocalSubalgebra R') (h1 : LiesOver X ρ R' R₁)
    (h2 : LiesOver X ρ R' R₂) : R₁ = R₂ := by
  have hl1 := isLocalSubalgebra_of_mem hV hX h1.1
  have hl2 := isLocalSubalgebra_of_mem hV hX h2.1
  exact hV.dom_eq hX h1.1 h2.1 (isLocalSubalgebra_residuePreimage hρ hR')
    (dominates_residuePreimage hρ h1.2.1 hl1 h1.2.2) (dominates_residuePreimage hρ h2.2.1 hl2 h2.2.2)

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.NormalizedClosureRestrictionProperties
