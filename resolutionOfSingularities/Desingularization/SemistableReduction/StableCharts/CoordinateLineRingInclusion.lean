import Desingularization.SemistableReduction.StableCharts.CoordinateLineSeriesRingHom
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.CoefficientChartSeries
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (A : FormalFlow L)

def generatorsImage : Set Ω := insert ((A.θ : L) : Ω) (Set.range fun i => ((A.tt i : L) : Ω))

theorem localSubalgebra_eq_localizationAtCenter : (A.Sg : Set Ω) = localizationSetAtCenter (normValuation Ω) (Algebra.adjoin k (generatorsImage A)) := A.Sg_std

theorem mem_localSubalgebra_of_mem_adjoin {x : Ω} (hx : x ∈ Algebra.adjoin k (generatorsImage A)) : x ∈ A.Sg := by
  have : x ∈ (A.Sg : Set Ω) := by
    rw [localSubalgebra_eq_localizationAtCenter]; exact ⟨x, hx, 1, one_mem _, by simp, by simp⟩
  exact this

theorem inv_mem_localSubalgebra_of_norm_eq_one {x : Ω} (hx : x ∈ A.Sg) (h1 : ‖x‖ = 1) : x⁻¹ ∈ A.Sg := by
  have hx' : x ∈ (A.Sg : Set Ω) := hx
  rw [localSubalgebra_eq_localizationAtCenter] at hx'
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hx'
  have hh1' : ‖h‖ = 1 := by
    have : ‖h‖₊ = 1 := hh1
    rw [← coe_nnnorm, this, NNReal.coe_one]
  have hg1 : ‖g‖ = 1 := by rw [norm_div, hh1', div_one] at h1; exact h1
  have : (g / h)⁻¹ ∈ (A.Sg : Set Ω) := by
    rw [localSubalgebra_eq_localizationAtCenter]
    refine ⟨h, hh, g, hg, ?_, by rw [inv_div]⟩
    show ‖g‖₊ = 1
    exact NNReal.eq (by simpa using hg1)
  exact this

theorem coord_mem_axisRing (i : Fin A.D) : A.tt i ∈ axisRing A := A.tt_mem i

theorem etaleGen_mem_axisRing : A.θ ∈ axisRing A := mem_localSubalgebra_of_mem_adjoin A (Algebra.subset_adjoin (Set.mem_insert _ _))

def axisCoordinate (i : Fin A.D) : axisRing A := ⟨A.tt i, coord_mem_axisRing A i⟩
def axisPrimitiveElement : axisRing A := ⟨A.θ, etaleGen_mem_axisRing A⟩
def axisRingGenerators : Set (axisRing A) := insert (axisPrimitiveElement A) (Set.range (axisCoordinate A))

def axisRingInclusion : axisRing A →ₐ[k] Ω := L.val.comp (axisRing A).val

theorem axisRingInclusion_apply (f : axisRing A) : axisRingInclusion A f = ((f : L) : Ω) := rfl

theorem axisRingInclusion_injective : Function.Injective (axisRingInclusion A) := fun _ _ h => Subtype.ext (Subtype.ext h)

theorem image_axisRingGenerators : axisRingInclusion A '' axisRingGenerators A = generatorsImage A := by
  rw [axisRingGenerators, Set.image_insert_eq, ← Set.range_comp]
  rfl

theorem exists_axisRingInclusion_eq_of_mem_adjoin {x : Ω} (hx : x ∈ Algebra.adjoin k (generatorsImage A)) :
    ∃ x' ∈ Algebra.adjoin k (axisRingGenerators A), axisRingInclusion A x' = x := by
  rw [← image_axisRingGenerators, ← AlgHom.map_adjoin] at hx
  obtain ⟨x', hx', rfl⟩ := hx
  exact ⟨x', hx', rfl⟩

variable {A}

theorem eqOn_adjoin_of_eqOn (ψ₁ ψ₂ : axisRing A →+* Ω) (hk : ∀ c : k, ψ₁ (algebraMap k _ c) = ψ₂ (algebraMap k _ c))
    {s : Set (axisRing A)} (hs : ∀ x ∈ s, ψ₁ x = ψ₂ x) : ∀ x ∈ Algebra.adjoin k s, ψ₁ x = ψ₂ x := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x h => exact hs x h
  | algebraMap c => exact hk c
  | add x y _ _ h1 h2 => rw [map_add, map_add, h1, h2]
  | mul x y _ _ h1 h2 => rw [map_mul, map_mul, h1, h2]

theorem axisRing_ringHom_ext (ψ₁ ψ₂ : axisRing A →+* Ω) (hk : ∀ c : k, ψ₁ (algebraMap k _ c) = ψ₂ (algebraMap k _ c))
    (ht : ∀ i, ψ₁ (axisCoordinate A i) = ψ₂ (axisCoordinate A i)) (hθ : ψ₁ (axisPrimitiveElement A) = ψ₂ (axisPrimitiveElement A)) : ∀ f, ψ₁ f = ψ₂ f := by
  have hg : ∀ x ∈ Algebra.adjoin k (axisRingGenerators A), ψ₁ x = ψ₂ x := eqOn_adjoin_of_eqOn ψ₁ ψ₂ hk (by
    rintro x (rfl | ⟨i, rfl⟩)
    · exact hθ
    · exact ht i)
  intro f
  have hf : ((f : L) : Ω) ∈ (A.Sg : Set Ω) := f.2
  rw [localSubalgebra_eq_localizationAtCenter] at hf
  obtain ⟨g, hgm, h, hhm, hh1, he⟩ := hf
  obtain ⟨g', hg', rfl⟩ := exists_axisRingInclusion_eq_of_mem_adjoin A hgm
  obtain ⟨h', hh', rfl⟩ := exists_axisRingInclusion_eq_of_mem_adjoin A hhm
  have hh0 : axisRingInclusion A h' ≠ 0 := by intro h0; rw [h0, map_zero] at hh1; exact zero_ne_one hh1
  have hn1 : ‖axisRingInclusion A h'‖ = 1 := by
    have : ‖axisRingInclusion A h'‖₊ = 1 := hh1
    rw [← coe_nnnorm, this, NNReal.coe_one]
  have hinv : (axisRingInclusion A h')⁻¹ ∈ A.Sg := inv_mem_localSubalgebra_of_norm_eq_one A (mem_localSubalgebra_of_mem_adjoin A hhm) hn1
  let hi : axisRing A := ⟨(h' : L)⁻¹, by
    show (((h' : L)⁻¹ : L) : Ω) ∈ A.Sg
    rw [IntermediateField.coe_inv]; exact hinv⟩
  have hhi : h' * hi = 1 := by
    apply axisRingInclusion_injective A
    rw [map_mul, map_one]
    show axisRingInclusion A h' * (axisRingInclusion A h')⁻¹ = 1
    exact mul_inv_cancel₀ hh0
  have hfg : f * h' = g' := by
    apply axisRingInclusion_injective A
    rw [map_mul, axisRingInclusion_apply A f, he]
    exact div_mul_cancel₀ _ hh0
  have hu : ∀ ψ : axisRing A →+* Ω, ψ h' ≠ 0 := fun ψ h0 => by
    have := congrArg ψ hhi
    rw [map_mul, map_one, h0, zero_mul] at this
    exact zero_ne_one this
  have e1 := congrArg ψ₁ hfg
  have e2 := congrArg ψ₂ hfg
  rw [map_mul] at e1 e2
  rw [hg g' hg', ← e2, hg h' hh'] at e1
  exact mul_right_cancel₀ (hu ψ₂) e1

end Desingularization.SemistableReduction.FormalFlows.CoefficientChartSeries
