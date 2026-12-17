import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CoordinateSeriesRingHom
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.RatioSeriesCoefficients
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (A : FormalFlow L)

def generatorsImage : Set Ω := insert ((A.θ : L) : Ω) (insert ((A.x0 : L) : Ω) (Set.range fun i => ((A.tt i : L) : Ω)))

theorem coe_axisRing_eq_localizationAtCenter : (A.Sg : Set Ω) = localizationAtCenter (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (generatorsImage A)) := A.Sg_std

theorem mem_axisRing_of_mem_adjoin {x : Ω} (hx : x ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (generatorsImage A)) : x ∈ A.Sg := by
  have hmem : x ∈ (A.Sg : Set Ω) := by
    rw [coe_axisRing_eq_localizationAtCenter]
    exact ⟨x, hx, 1, one_mem _, by simp, by simp⟩
  exact hmem

theorem inv_mem_axisRing_of_norm_eq_one {x : Ω} (hx : x ∈ A.Sg) (h1 : ‖x‖ = 1) : x⁻¹ ∈ A.Sg := by
  have hx' : x ∈ (A.Sg : Set Ω) := hx
  rw [coe_axisRing_eq_localizationAtCenter] at hx'
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hx'
  have hh1' : ‖h‖ = 1 := by
    have e : ‖h‖₊ = 1 := hh1
    rw [← coe_nnnorm, e, NNReal.coe_one]
  have hg1 : ‖g‖ = 1 := by
    rw [norm_div, hh1', div_one] at h1
    exact h1
  have hmem : (g / h)⁻¹ ∈ (A.Sg : Set Ω) := by
    rw [coe_axisRing_eq_localizationAtCenter]
    refine ⟨h, hh, g, hg, ?_, by rw [inv_div]⟩
    show ‖g‖₊ = 1
    exact NNReal.eq (by simpa using hg1)
  exact hmem

theorem coord_mem_axisSubalgebra (i : Fin A.D) : A.tt i ∈ axisSubalgebra A := A.tt_mem i

theorem complementCoord_mem_axisSubalgebra : A.x0 ∈ axisSubalgebra A := A.x0_mem

theorem etaleGenerator_mem_axisSubalgebra : A.θ ∈ axisSubalgebra A := mem_axisRing_of_mem_adjoin A (Algebra.subset_adjoin (Set.mem_insert _ _))

def coordinate (i : Fin A.D) : axisSubalgebra A := ⟨A.tt i, coord_mem_axisSubalgebra A i⟩
def xZero : axisSubalgebra A := ⟨A.x0, complementCoord_mem_axisSubalgebra A⟩
def theta : axisSubalgebra A := ⟨A.θ, etaleGenerator_mem_axisSubalgebra A⟩
def generators : Set (axisSubalgebra A) := insert (theta A) (insert (xZero A) (Set.range (coordinate A)))

def axisRingInclusion : axisSubalgebra A →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω := (L.val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).comp (axisSubalgebra A).val

theorem axisRingInclusion_apply (f : axisSubalgebra A) : axisRingInclusion A f = ((f : L) : Ω) := rfl

theorem axisRingInclusion_injective : Function.Injective (axisRingInclusion A) := fun _ _ h => Subtype.ext (Subtype.ext h)

theorem axisRingInclusion_image_generators : axisRingInclusion A '' generators A = generatorsImage A := by
  rw [generators, Set.image_insert_eq, Set.image_insert_eq, ← Set.range_comp]
  rfl

theorem exists_mem_adjoin_generators_axisRingInclusion_eq {x : Ω} (hx : x ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (generatorsImage A)) :
    ∃ x' ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (generators A), axisRingInclusion A x' = x := by
  rw [← axisRingInclusion_image_generators, ← AlgHom.map_adjoin] at hx
  obtain ⟨x', hx', rfl⟩ := hx
  exact ⟨x', hx', rfl⟩

variable {A}

theorem eq_on_adjoin_of_eq_on (ψ₁ ψ₂ : axisSubalgebra A →+* Ω) (hk : ∀ c : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω), ψ₁ (algebraMap _ _ c) = ψ₂ (algebraMap _ _ c))
    {s : Set (axisSubalgebra A)} (hs : ∀ x ∈ s, ψ₁ x = ψ₂ x) : ∀ x ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) s, ψ₁ x = ψ₂ x := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x h => exact hs x h
  | algebraMap c => exact hk c
  | add x y _ _ h1 h2 => rw [RingHom.map_add, RingHom.map_add, h1, h2]
  | mul x y _ _ h1 h2 => rw [map_mul, map_mul, h1, h2]

theorem ringHom_eq_of_eq_on_generators (ψ₁ ψ₂ : axisSubalgebra A →+* Ω) (hk : ∀ c : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω), ψ₁ (algebraMap _ _ c) = ψ₂ (algebraMap _ _ c))
    (hx : ψ₁ (xZero A) = ψ₂ (xZero A)) (ht : ∀ i, ψ₁ (coordinate A i) = ψ₂ (coordinate A i)) (hθ : ψ₁ (theta A) = ψ₂ (theta A)) : ∀ f, ψ₁ f = ψ₂ f := by
  have hg : ∀ x ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (generators A), ψ₁ x = ψ₂ x := eq_on_adjoin_of_eq_on ψ₁ ψ₂ hk (by
    rintro x (rfl | rfl | ⟨i, rfl⟩)
    · exact hθ
    · exact hx
    · exact ht i)
  intro f
  have hf : ((f : L) : Ω) ∈ (A.Sg : Set Ω) := f.2
  rw [coe_axisRing_eq_localizationAtCenter] at hf
  obtain ⟨g, hgm, h, hhm, hh1, he⟩ := hf
  obtain ⟨g', hg', rfl⟩ := exists_mem_adjoin_generators_axisRingInclusion_eq A hgm
  obtain ⟨h', hh', rfl⟩ := exists_mem_adjoin_generators_axisRingInclusion_eq A hhm
  have hh0 : axisRingInclusion A h' ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hh1
    exact zero_ne_one hh1
  have hn1 : ‖axisRingInclusion A h'‖ = 1 := by
    have e : ‖axisRingInclusion A h'‖₊ = 1 := hh1
    rw [← coe_nnnorm, e, NNReal.coe_one]
  have hinv : (axisRingInclusion A h')⁻¹ ∈ A.Sg := inv_mem_axisRing_of_norm_eq_one A (mem_axisRing_of_mem_adjoin A hhm) hn1
  let hi : axisSubalgebra A := ⟨(h' : L)⁻¹, by
    show (((h' : L)⁻¹ : L) : Ω) ∈ A.Sg
    rw [IntermediateField.coe_inv]
    exact hinv⟩
  have hhi : h' * hi = 1 := by
    apply axisRingInclusion_injective A
    rw [map_mul, map_one]
    show axisRingInclusion A h' * (axisRingInclusion A h')⁻¹ = 1
    exact mul_inv_cancel₀ hh0
  have hfg : f * h' = g' := by
    apply axisRingInclusion_injective A
    rw [map_mul, axisRingInclusion_apply A f, he]
    exact div_mul_cancel₀ _ hh0
  have hu : ∀ ψ : axisSubalgebra A →+* Ω, ψ h' ≠ 0 := fun ψ h0 => by
    have e := congrArg ψ hhi
    rw [map_mul, map_one, h0, zero_mul] at e
    exact zero_ne_one e
  have e1 := congrArg ψ₁ hfg
  have e2 := congrArg ψ₂ hfg
  rw [map_mul] at e1 e2
  rw [hg g' hg', ← e2, hg h' hh'] at e1
  exact mul_right_cancel₀ (hu ψ₂) e1

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.RatioSeriesCoefficients
