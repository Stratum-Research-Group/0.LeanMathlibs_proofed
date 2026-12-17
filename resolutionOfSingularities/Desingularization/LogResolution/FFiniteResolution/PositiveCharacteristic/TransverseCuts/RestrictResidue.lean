import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.NonnegOrthant
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ChartLocalization
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LiftsSncCoordinatesFromClosure
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {B ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

def restrictResidue (ρ : ξ →ₐ[k] K') (h : B ≤ ξ) : B →ₐ[k] K' := ρ.comp (Subalgebra.inclusion h)

theorem restrictResidue_apply (h : B ≤ ξ) (b : B) : restrictResidue ρ h b = ρ ⟨b, h b.2⟩ := rfl

theorem mem_residueImage_iff (h : B ≤ ξ) {z : K'} : z ∈ residueImage ρ B ↔ ∃ b : B, restrictResidue ρ h b = z := by
  unfold residueImage
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨⟨f, hf⟩, rfl⟩
  · rintro ⟨b, rfl⟩
    exact ⟨Subalgebra.inclusion h b, b.2, rfl⟩

theorem restrictResidue_mem_residueImage (h : B ≤ ξ) (b : B) : restrictResidue ρ h b ∈ residueImage ρ B := (mem_residueImage_iff h).2 ⟨b, rfl⟩

theorem restrictResidue_eq_zero_iff (hρ : IsResidueMap ξ ρ) (h : B ≤ ξ) (b : B) : restrictResidue ρ h b = 0 ↔ (b : K) ∈ nonUnitsIn ξ := by
  rw [restrictResidue_apply, hρ.2]
  exact ⟨fun hn => ⟨h b.2, hn⟩, fun hn => hn.2⟩

theorem mem_closureIdeal_iff (h : B ≤ ξ) {f : K} : f ∈ closureIdeal ξ B ↔ f ∈ B ∧ f ∈ nonUnitsIn ξ :=
  ⟨fun hf => ⟨hf.1, hf.2 h⟩, fun hf => ⟨hf.1, fun _ => hf.2⟩⟩

theorem closureIdeal_subset_nonUnitsIn (h : B ≤ ξ) : closureIdeal ξ B ⊆ nonUnitsIn B := fun _ hf =>
  ⟨hf.1, fun hu => (hf.2 h).2 (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.mono h hu)⟩

theorem isUnitIn_of_isUnitIn_restrictResidue (hB : IsLocalSubalgebra B) (hρ : IsResidueMap ξ ρ) (h : B ≤ ξ) (b : B)
    (hu : IsUnitIn (residueImage ρ B) (restrictResidue ρ h b)) : IsUnitIn B b := by
  obtain ⟨g, hg⟩ := (mem_residueImage_iff h).1 hu.2.2
  have h1 : restrictResidue ρ h (1 - b * g) = 0 := by
    rw [map_sub, map_mul, hg, map_one, mul_inv_cancel₀ hu.2.1, sub_self]
  have h2 : ((1 - b * g : B) : K) ∈ nonUnitsIn B :=
    closureIdeal_subset_nonUnitsIn h ((mem_closureIdeal_iff h).2 ⟨(1 - b * g).2, (restrictResidue_eq_zero_iff hρ h _).1 h1⟩)
  have h3 : IsUnitIn B ((b : K) * g) := by
    rcases hB _ h2.1 with h4 | h4
    · exact absurd h4 h2.2
    · simpa using h4
  exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.of_mul_left h3 b.2 g.2

theorem isUnitIn_restrictResidue (hρ : IsResidueMap ξ ρ) (h : B ≤ ξ) (b : B) (hu : IsUnitIn B b) :
    IsUnitIn (residueImage ρ B) (restrictResidue ρ h b) := by
  have hb' : (⟨(b : K)⁻¹, hu.2.2⟩ : B) * b = 1 := Subtype.ext (inv_mul_cancel₀ hu.2.1)
  have e : restrictResidue ρ h ⟨(b : K)⁻¹, hu.2.2⟩ * restrictResidue ρ h b = 1 := by rw [← map_mul, hb', map_one]
  refine ⟨restrictResidue_mem_residueImage h b, fun h0 => ?_, ?_⟩
  · rw [h0, mul_zero] at e
    exact zero_ne_one e
  · rw [inv_eq_of_mul_eq_one_left e]
    exact restrictResidue_mem_residueImage h _

theorem mem_nonUnitsIn_of_restrictResidue_mem (hρ : IsResidueMap ξ ρ) (h : B ≤ ξ) (b : B) (hn : restrictResidue ρ h b ∈ nonUnitsIn (residueImage ρ B)) :
    (b : K) ∈ nonUnitsIn B := ⟨b.2, fun hu => hn.2 (isUnitIn_restrictResidue hρ h b hu)⟩

theorem restrictResidue_mem_nonUnitsIn (hB : IsLocalSubalgebra B) (hρ : IsResidueMap ξ ρ) (h : B ≤ ξ) (b : B) (hn : (b : K) ∈ nonUnitsIn B) :
    restrictResidue ρ h b ∈ nonUnitsIn (residueImage ρ B) := ⟨restrictResidue_mem_residueImage h b, fun hu => hn.2 (isUnitIn_of_isUnitIn_restrictResidue hB hρ h b hu)⟩

theorem exists_mem_spanIn_restrictResidue_eq (h : B ≤ ξ) (T : Set B) {z : K'} (hz : z ∈ spanIn (residueImage ρ B) (restrictResidue ρ h '' T)) :
    ∃ g : B, (g : K) ∈ spanIn B ((↑) '' T) ∧ restrictResidue ρ h g = z := by
  unfold spanIn at hz ⊢
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, ht, rfl⟩ := hx
    exact ⟨t, Submodule.subset_span ⟨t, ht, rfl⟩, rfl⟩
  | zero => exact ⟨0, by simp, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨g1, h1, e1⟩ := hx
    obtain ⟨g2, h2, e2⟩ := hy
    refine ⟨g1 + g2, ?_, by rw [map_add, e1, e2]⟩
    have := Submodule.add_mem _ h1 h2
    push_cast
    exact this
  | smul s x _ hx =>
    obtain ⟨g1, h1, e1⟩ := hx
    obtain ⟨b, hb⟩ := (mem_residueImage_iff h).1 s.2
    refine ⟨b * g1, ?_, ?_⟩
    · have := Submodule.smul_mem _ b h1
      rw [Subalgebra.smul_def] at this
      push_cast
      exact this
    · rw [map_mul, hb, e1]
      rfl

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LiftsSncCoordinatesFromClosure
