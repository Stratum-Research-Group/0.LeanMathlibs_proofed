import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.RestrictionToStratumClosure
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ChartLocalization
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ClosureNormalizationProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

theorem mem_map {R : Subalgebra k K} {x : K'} : x ∈ residueImage ρ R ↔ ∃ f : ξ, (f : K) ∈ R ∧ ρ f = x := by
  unfold residueImage
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, hf, rfl⟩

theorem apply_mem_map {R : Subalgebra k K} (f : ξ) (hf : (f : K) ∈ R) : ρ f ∈ residueImage ρ R := by
  exact mem_map.2 ⟨f, hf, rfl⟩

theorem map_mono {R S : Subalgebra k K} (h : R ≤ S) : residueImage ρ R ≤ residueImage ρ S := by
  intro x hx
  obtain ⟨f, hf, rfl⟩ := mem_map.1 hx
  exact mem_map.2 ⟨f, h hf, rfl⟩

theorem apply_ne_zero_iff_isUnit (hρ : IsResidueMap ξ ρ) (f : ξ) : ρ f ≠ 0 ↔ IsUnitIn ξ (f : K) := by
  rw [Ne, hρ.2 f, not_not]

theorem isUnit_of_le {R : Subalgebra k K} (h : R ≤ ξ) {x : K} (hx : IsUnitIn R x) : IsUnitIn ξ x := by
  exact ⟨h hx.1, hx.2.1, h hx.2.2⟩

def unitInv (f : ξ) (h : IsUnitIn ξ (f : K)) : ξ := ⟨(f : K)⁻¹, h.2.2⟩

theorem mul_inverse_eq_one (f : ξ) (h : IsUnitIn ξ (f : K)) : f * unitInv f h = 1 := by
  apply Subtype.ext
  show (f : K) * (f : K)⁻¹ = 1
  exact mul_inv_cancel₀ h.2.1

theorem apply_inverse_eq_inv (f : ξ) (h : IsUnitIn ξ (f : K)) : ρ (unitInv f h) = (ρ f)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← map_mul, mul_inverse_eq_one, map_one]

theorem isUnit_map_apply (hρ : IsResidueMap ξ ρ) {R : Subalgebra k K} (hRξ : R ≤ ξ) (f : ξ) (hf : IsUnitIn R (f : K)) :
    IsUnitIn (residueImage ρ R) (ρ f) := by
  have hu : IsUnitIn ξ (f : K) := isUnit_of_le hRξ hf
  refine ⟨apply_mem_map f hf.1, (apply_ne_zero_iff_isUnit hρ f).2 hu, ?_⟩
  rw [← apply_inverse_eq_inv f hu]
  exact apply_mem_map (unitInv f hu) hf.2.2

theorem isLocalSubalgebra_map (hρ : IsResidueMap ξ ρ) {R : Subalgebra k K} (hRξ : R ≤ ξ) (hR : IsLocalSubalgebra R) :
    IsLocalSubalgebra (residueImage ρ R) := by
  intro x hx
  obtain ⟨f, hf, rfl⟩ := mem_map.1 hx
  rcases hR _ hf with h | h
  · exact Or.inl (isUnit_map_apply hρ hRξ f h)
  · right
    have h' : IsUnitIn R ((1 - f : ξ) : K) := by simpa using h
    have := isUnit_map_apply hρ hRξ (1 - f) h'
    simpa [map_sub, map_one] using this

theorem apply_mem_nonUnits_map (hρ : IsResidueMap ξ ρ) {R : Subalgebra k K} (hRξ : R ≤ ξ) (hR : IsLocalSubalgebra R) (f : ξ)
    (hf : (f : K) ∈ nonUnitsIn R) : ρ f ∈ nonUnitsIn (residueImage ρ R) := by
  obtain ⟨hfR, hfn⟩ := hf
  refine ⟨apply_mem_map f hfR, fun hu => ?_⟩
  obtain ⟨g, hg, hge⟩ := mem_map.1 hu.2.2
  have hfg : ρ (f * g) = 1 := by
    rw [map_mul, hge, mul_inv_cancel₀ hu.2.1]
  have hmem : (f : K) * g ∈ R := R.mul_mem hfR hg
  rcases hR _ hmem with h | h
  · exact hfn (BirationalSubalgebras.LocalSubalgebras.IsUnitIn.of_mul_left h hfR hg)
  · have h1 : IsUnitIn ξ ((1 - f * g : ξ) : K) := by
      have := isUnit_of_le hRξ h
      simpa using this
    have h0 : ρ (1 - f * g) = 0 := by rw [map_sub, map_one, hfg, sub_self]
    exact (hρ.2 _).1 h0 h1

theorem exists_mem_nonUnits_of_mem_nonUnits_map (hρ : IsResidueMap ξ ρ) {R : Subalgebra k K} (hRξ : R ≤ ξ) {x : K'}
    (hx : x ∈ nonUnitsIn (residueImage ρ R)) : ∃ f : ξ, (f : K) ∈ nonUnitsIn R ∧ ρ f = x := by
  obtain ⟨hxm, hxn⟩ := hx
  obtain ⟨f, hf, rfl⟩ := mem_map.1 hxm
  exact ⟨f, ⟨hf, fun hu => hxn (isUnit_map_apply hρ hRξ f hu)⟩, rfl⟩

theorem isLocalizationOf_map (hρ : IsResidueMap ξ ρ) {A R : Subalgebra k K} (hRξ : R ≤ ξ) (h : IsLocalizationOf A R) :
    IsLocalizationOf (residueImage ρ A) (residueImage ρ R) := by
  obtain ⟨hAR, hloc⟩ := h
  refine ⟨map_mono hAR, ?_⟩
  intro y hy
  obtain ⟨f, hf, rfl⟩ := mem_map.1 hy
  obtain ⟨a, ha, b, hb, hbu, hfab⟩ := hloc _ hf
  have haξ : a ∈ ξ := hRξ (hAR ha)
  have hbξ : b ∈ ξ := hRξ (hAR hb)
  have hbu' : IsUnitIn R ((⟨b, hbξ⟩ : ξ) : K) := hbu
  refine ⟨ρ ⟨a, haξ⟩, apply_mem_map (⟨a, haξ⟩ : ξ) ha, ρ ⟨b, hbξ⟩, apply_mem_map (⟨b, hbξ⟩ : ξ) hb,
    isUnit_map_apply hρ hRξ _ hbu', ?_⟩
  have hb0 : ρ ⟨b, hbξ⟩ ≠ 0 := (apply_ne_zero_iff_isUnit hρ _).2 (isUnit_of_le hRξ hbu')
  rw [eq_div_iff hb0, ← map_mul]
  congr 1
  apply Subtype.ext
  show (f : K) * b = a
  rw [hfab, div_mul_cancel₀ a hbu.2.1]

theorem map_mem_spec_map (hρ : IsResidueMap ξ ρ) {A R : Subalgebra k K} (hRξ : R ≤ ξ) (h : R ∈ spec A) :
    residueImage ρ R ∈ spec (residueImage ρ A) := by
  obtain ⟨hloc, hL⟩ := BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 h
  exact BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.2
    ⟨isLocalSubalgebra_map hρ hRξ hloc, isLocalizationOf_map hρ hRξ hL⟩

def preimageSubalgebra (ρ : ξ →ₐ[k] K') (R' : Subalgebra k K') : Subalgebra k K := (R'.comap ρ).map ξ.val

theorem mem_comap {R' : Subalgebra k K'} {x : K} : x ∈ preimageSubalgebra ρ R' ↔ ∃ h : x ∈ ξ, ρ ⟨x, h⟩ ∈ R' := by
  unfold preimageSubalgebra
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨h, hx⟩
    exact ⟨⟨x, h⟩, hx, rfl⟩

theorem comap_le (R' : Subalgebra k K') : preimageSubalgebra ρ R' ≤ ξ := by
  intro x hx
  exact (mem_comap.1 hx).1

theorem isUnit_comap_of_isUnit_apply (hρ : IsResidueMap ξ ρ) {R' : Subalgebra k K'} (f : ξ) (hf : IsUnitIn R' (ρ f)) :
    IsUnitIn (preimageSubalgebra ρ R') (f : K) := by
  have hu : IsUnitIn ξ (f : K) := (apply_ne_zero_iff_isUnit hρ f).1 hf.2.1
  refine ⟨mem_comap.2 ⟨f.2, hf.1⟩, hu.2.1, mem_comap.2 ⟨hu.2.2, ?_⟩⟩
  show ρ (unitInv f hu) ∈ R'
  rw [apply_inverse_eq_inv]
  exact hf.2.2

theorem isUnit_apply_of_isUnit_comap (hρ : IsResidueMap ξ ρ) {R' : Subalgebra k K'} (f : ξ) (hf : IsUnitIn (preimageSubalgebra ρ R') (f : K)) :
    IsUnitIn R' (ρ f) := by
  obtain ⟨h1, h0, hinv⟩ := hf
  obtain ⟨hf1, hfR⟩ := mem_comap.1 h1
  obtain ⟨hi, hiR⟩ := mem_comap.1 hinv
  have hu : IsUnitIn ξ (f : K) := ⟨f.2, h0, hi⟩
  refine ⟨hfR, (apply_ne_zero_iff_isUnit hρ f).2 hu, ?_⟩
  rw [← apply_inverse_eq_inv f hu]
  exact hiR

theorem isLocalSubalgebra_comap (hρ : IsResidueMap ξ ρ) {R' : Subalgebra k K'} (hR' : IsLocalSubalgebra R') : IsLocalSubalgebra (preimageSubalgebra ρ R') := by
  intro x hx
  obtain ⟨h, hxR⟩ := mem_comap.1 hx
  rcases hR' _ hxR with hu | hu
  · exact Or.inl (isUnit_comap_of_isUnit_apply hρ ⟨x, h⟩ hu)
  · right
    have hu' : IsUnitIn R' (ρ (1 - ⟨x, h⟩ : ξ)) := by
      rw [map_sub, map_one]
      exact hu
    have := isUnit_comap_of_isUnit_apply hρ (1 - ⟨x, h⟩ : ξ) hu'
    simpa using this

theorem dominates_comap_of_dominates_map (hρ : IsResidueMap ξ ρ) {R : Subalgebra k K} {R' : Subalgebra k K'} (hRξ : R ≤ ξ) (hR : IsLocalSubalgebra R)
    (hd : Dominates R' (residueImage ρ R)) : Dominates (preimageSubalgebra ρ R') R := by
  obtain ⟨hle, hnu⟩ := hd
  have hsub : R ≤ preimageSubalgebra ρ R' := by
    intro x hx
    exact mem_comap.2 ⟨hRξ hx, hle (apply_mem_map (⟨x, hRξ hx⟩ : ξ) hx)⟩
  refine ⟨hsub, ?_⟩
  rintro x ⟨hxR, hxn⟩
  refine ⟨hsub hxR, fun hu => ?_⟩
  have hn := hnu (apply_mem_nonUnits_map hρ hRξ hR ⟨x, hRξ hxR⟩ ⟨hxR, hxn⟩)
  exact hn.2 (isUnit_apply_of_isUnit_comap hρ ⟨x, hRξ hxR⟩ hu)

theorem isLocalSubalgebra_of_mem (hV : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R : Subalgebra k K} (hR : R ∈ X) :
    IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hV.pt hX hR
  exact (BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 hRA).1

theorem liesOverInClosure_unique (hV : VarietyProperties k) (hρ : IsResidueMap ξ ρ) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X)
    {R' : Subalgebra k K'} {R₁ R₂ : Subalgebra k K} (hR' : IsLocalSubalgebra R') (h1 : LiesOverInClosure X ρ R' R₁)
    (h2 : LiesOverInClosure X ρ R' R₂) : R₁ = R₂ := by
  have hl1 := isLocalSubalgebra_of_mem hV hX h1.1
  have hl2 := isLocalSubalgebra_of_mem hV hX h2.1
  exact hV.dom_eq hX h1.1 h2.1 (isLocalSubalgebra_comap hρ hR')
    (dominates_comap_of_dominates_map hρ h1.2.1 hl1 h1.2.2)
    (dominates_comap_of_dominates_map hρ h2.2.1 hl2 h2.2.2)

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ClosureNormalizationProperties
