import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.RestrictedFrames
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Basic
noncomputable section
namespace Desingularization.SemistableReduction.LevelSubrings.ResidueImage
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'}

theorem mem_residueImage {R : Subalgebra vk.integer K} {x : K'} : x ∈ residueImage ρ R ↔ ∃ f : ξ, (f : K) ∈ R ∧ ρ f = x := by
  unfold residueImage
  simp only [Subalgebra.mem_map, Subalgebra.mem_comap, Subalgebra.coe_val]

theorem apply_mem_residueImage {R : Subalgebra vk.integer K} (f : ξ) (hf : (f : K) ∈ R) : ρ f ∈ residueImage ρ R := by
  exact mem_residueImage.2 ⟨f, hf, rfl⟩

theorem residueImage_mono {R S : Subalgebra vk.integer K} (h : R ≤ S) : residueImage ρ R ≤ residueImage ρ S := by
  intro x hx
  obtain ⟨f, hf, rfl⟩ := mem_residueImage.1 hx
  exact apply_mem_residueImage f (h hf)

theorem apply_ne_zero_iff_isUnitIn (hρ : IsResidueMap ξ ρ) (f : ξ) : ρ f ≠ 0 ↔ IsUnitIn ξ (f : K) := by
  rw [Ne, hρ.2 f, not_not]

theorem isUnitIn_of_le {R : Subalgebra vk.integer K} (h : R ≤ ξ) {x : K} (hx : IsUnitIn R x) : IsUnitIn ξ x := by
  exact ⟨h hx.1, hx.2.1, h hx.2.2⟩

def unitInv (f : ξ) (h : IsUnitIn ξ (f : K)) : ξ := ⟨(f : K)⁻¹, h.2.2⟩

theorem mul_unitInv (f : ξ) (h : IsUnitIn ξ (f : K)) : f * unitInv f h = 1 := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul, Subalgebra.coe_one]
  exact mul_inv_cancel₀ h.2.1

theorem map_unitInv (f : ξ) (h : IsUnitIn ξ (f : K)) : ρ (unitInv f h) = (ρ f)⁻¹ := by
  have hm : ρ f * ρ (unitInv f h) = 1 := by rw [← map_mul, mul_unitInv, map_one]
  exact eq_inv_of_mul_eq_one_right hm

theorem isUnitIn_residueImage (hρ : IsResidueMap ξ ρ) {R : Subalgebra vk.integer K} (hRξ : R ≤ ξ) (f : ξ) (hf : IsUnitIn R (f : K)) :
    IsUnitIn (residueImage ρ R) (ρ f) := by
  have hξ : IsUnitIn ξ (f : K) := isUnitIn_of_le hRξ hf
  refine ⟨apply_mem_residueImage f hf.1, (apply_ne_zero_iff_isUnitIn hρ f).2 hξ, ?_⟩
  rw [← map_unitInv f hξ]
  exact apply_mem_residueImage _ hf.2.2

theorem mem_nonunitsIn_residueImage (hρ : IsResidueMap ξ ρ) {R : Subalgebra vk.integer K} (hRξ : R ≤ ξ) (hR : IsLocalSubalgebra R) (f : ξ)
    (hf : (f : K) ∈ nonunitsIn R) : ρ f ∈ nonunitsIn (residueImage ρ R) := by
  refine ⟨apply_mem_residueImage f hf.1, fun hu => hf.2 ?_⟩
  obtain ⟨g, hgR, hg⟩ := mem_residueImage.1 hu.2.2
  have hfg : ρ (1 - f * g) = 0 := by
    rw [map_sub, map_one, map_mul, hg, mul_inv_cancel₀ hu.2.1, sub_self]
  have hnu : ¬ IsUnitIn ξ ((1 - f * g : ξ) : K) := (hρ.2 _).1 hfg
  have hcoe : ((1 - f * g : ξ) : K) = 1 - (f : K) * (g : K) := by simp
  rw [hcoe] at hnu
  rcases hR _ (R.mul_mem hf.1 hgR) with h1 | h1
  · have hg0 : (g : K) ≠ 0 := fun h0 => h1.2.1 (by rw [h0, mul_zero])
    refine ⟨hf.1, fun h0 => h1.2.1 (by rw [h0, zero_mul]), ?_⟩
    have hinv : (f : K)⁻¹ = (g : K) * ((f : K) * (g : K))⁻¹ := by
      rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hg0, mul_one]
    rw [hinv]
    exact R.mul_mem hgR h1.2.2
  · exact absurd (isUnitIn_of_le hRξ h1) hnu

theorem exists_mem_nonunitsIn_of_mem_nonunitsIn_residueImage (hρ : IsResidueMap ξ ρ) {R : Subalgebra vk.integer K} (hRξ : R ≤ ξ) {x : K'}
    (hx : x ∈ nonunitsIn (residueImage ρ R)) : ∃ f : ξ, (f : K) ∈ nonunitsIn R ∧ ρ f = x := by
  obtain ⟨f, hfR, rfl⟩ := mem_residueImage.1 hx.1
  exact ⟨f, ⟨hfR, fun hu => hx.2 (isUnitIn_residueImage hρ hRξ f hu)⟩, rfl⟩

def preimage (ρ : ξ →ₐ[vk.integer] K') (R' : Subalgebra vk.integer K') : Subalgebra vk.integer K := (R'.comap ρ).map ξ.val

theorem mem_preimage {R' : Subalgebra vk.integer K'} {x : K} : x ∈ preimage ρ R' ↔ ∃ h : x ∈ ξ, ρ ⟨x, h⟩ ∈ R' := by
  unfold preimage
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨h, hx⟩
    exact ⟨⟨x, h⟩, hx, rfl⟩

theorem preimage_le (R' : Subalgebra vk.integer K') : preimage ρ R' ≤ ξ := by
  intro x hx
  exact (mem_preimage.1 hx).1

theorem isUnitIn_preimage (hρ : IsResidueMap ξ ρ) {R' : Subalgebra vk.integer K'} (f : ξ) (hf : IsUnitIn R' (ρ f)) :
    IsUnitIn (preimage ρ R') (f : K) := by
  have hu : IsUnitIn ξ (f : K) := (apply_ne_zero_iff_isUnitIn hρ f).1 hf.2.1
  refine ⟨mem_preimage.2 ⟨f.2, hf.1⟩, hu.2.1, mem_preimage.2 ⟨hu.2.2, ?_⟩⟩
  show ρ (unitInv f hu) ∈ R'
  rw [map_unitInv]
  exact hf.2.2

theorem isUnitIn_of_isUnitIn_preimage (hρ : IsResidueMap ξ ρ) {R' : Subalgebra vk.integer K'} (f : ξ) (hf : IsUnitIn (preimage ρ R') (f : K)) :
    IsUnitIn R' (ρ f) := by
  have hu : IsUnitIn ξ (f : K) := isUnitIn_of_le (preimage_le R') hf
  obtain ⟨_, h1'⟩ := mem_preimage.1 hf.1
  obtain ⟨_, h2'⟩ := mem_preimage.1 hf.2.2
  refine ⟨h1', (apply_ne_zero_iff_isUnitIn hρ f).2 hu, ?_⟩
  rw [← map_unitInv f hu]
  exact h2'

theorem isLocalSubalgebra_preimage (hρ : IsResidueMap ξ ρ) {R' : Subalgebra vk.integer K'} (hR' : IsLocalSubalgebra R') : IsLocalSubalgebra (preimage ρ R') := by
  intro x hx
  obtain ⟨h, hxR⟩ := mem_preimage.1 hx
  rcases hR' _ hxR with h1 | h1
  · exact Or.inl (isUnitIn_preimage hρ ⟨x, h⟩ h1)
  · right
    have h2 : IsUnitIn R' (ρ (1 - (⟨x, h⟩ : ξ))) := by rwa [map_sub, map_one]
    have h3 := isUnitIn_preimage hρ (1 - (⟨x, h⟩ : ξ)) h2
    have hc : ((1 - (⟨x, h⟩ : ξ) : ξ) : K) = 1 - x := by simp
    rwa [hc] at h3

theorem dominates_preimage (hρ : IsResidueMap ξ ρ) {R : Subalgebra vk.integer K} {R' : Subalgebra vk.integer K'} (hRξ : R ≤ ξ) (hR : IsLocalSubalgebra R)
    (hd : Dominates R' (residueImage ρ R)) : Dominates (preimage ρ R') R := by
  refine ⟨fun x hx => mem_preimage.2 ⟨hRξ hx, hd.1 (apply_mem_residueImage ⟨x, hRξ hx⟩ hx)⟩, ?_⟩
  rintro x ⟨hx, hnu⟩
  have hn := hd.2 (mem_nonunitsIn_residueImage hρ hRξ hR ⟨x, hRξ hx⟩ ⟨hx, hnu⟩)
  exact ⟨mem_preimage.2 ⟨hRξ hx, hn.1⟩, fun hu => hn.2 (isUnitIn_of_isUnitIn_preimage hρ ⟨x, hRξ hx⟩ hu)⟩

theorem isLocalSubalgebra_of_mem (hV : VarietyProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {R : Subalgebra vk.integer K} (hR : R ∈ X) :
    IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hV.pt hX hR
  exact (LocalSubalgebras.mem_spec_iff.1 hRA).1

theorem eq_of_liesOver (hV : VarietyProperties vk) (hρ : IsResidueMap ξ ρ) {X : ModelSpace vk K} (hX : IsSeparatedVariety X)
    {R' : Subalgebra vk.integer K'} {R₁ R₂ : Subalgebra vk.integer K} (hR' : IsLocalSubalgebra R') (h1 : LiesOver X ρ R' R₁)
    (h2 : LiesOver X ρ R' R₂) : R₁ = R₂ := by
  obtain ⟨hm1, hle1, hd1⟩ := h1
  obtain ⟨hm2, hle2, hd2⟩ := h2
  exact hV.dom_eq hX hm1 hm2 (isLocalSubalgebra_preimage hρ hR')
    (dominates_preimage hρ hle1 (isLocalSubalgebra_of_mem hV hX hm1) hd1)
    (dominates_preimage hρ hle2 (isLocalSubalgebra_of_mem hV hX hm2) hd2)

end Desingularization.SemistableReduction.LevelSubrings.ResidueImage
