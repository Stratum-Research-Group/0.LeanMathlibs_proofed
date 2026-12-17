import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.HomogeneousSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {j : ℕ}

theorem mapsCoeffsInto_span (hS : CoeffSpanProperties vk) {G : TorusGrading vk K j} {p : LocalPresentation vk K} (hp : IsTorusPresentation G p)
    {R : Subalgebra vk.integer K} {S : Set K} (hkR : MapsCoeffsInto p.τ (R : Set K)) (hSh : ∀ f ∈ S, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G f) :
    MapsCoeffsInto p.τ (span R S) := by
  obtain ⟨h, hτ⟩ := expansion_eq_C_mul_character_of_isTorusPresentation hp
  intro f hf
  unfold span at hf
  refine Submodule.span_induction (p := fun x _ => HasCoeffsIn (span R S) (p.τ x)) ?_ ?_ ?_ ?_ hf
  · intro x hx d
    obtain ⟨l, hl⟩ := hSh x hx
    rw [hτ l x hl, coeff_C_mul, coeff_character, mul_comm, ← zsmul_eq_mul]
    exact zsmul_mem (Submodule.subset_span hx) _
  · intro d
    simp only [map_zero, map_zero]
    exact zero_mem (Submodule.span R S)
  · intro x y _ _ hx hy d
    rw [map_add, map_add]
    exact add_mem (hx d) (hy d)
  · intro a x _ hx
    rw [Algebra.smul_def, map_mul]
    exact hS.coefIn_mul (hkR _ a.2) hx

theorem isHomogeneousIdeal_iff_forall_mapsCoeffsInto (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hG : CommutativeAlgebra.GradedSubalgebraProperties vk) (hI : CommutativeAlgebra.IdealSheafProperties vk) (hS : CoeffSpanProperties vk)
    {G : TorusGrading vk K j} {p : LocalPresentation vk K} {V : ModelSpace vk K} {J : IdealSheaf vk K} (hp : IsTorusPresentation G p)
    (hV : G.IsCoveredByHomogeneousCharts V) (hJ : IsCoherentIdealSheaf V J) : G.IsHomogeneousIdeal V J ↔ ∀ R ∈ V, MapsCoeffsInto p.τ (J R) := by
  constructor
  · intro hJi R hR
    obtain ⟨A, hAc, hA, hRA, hAV⟩ := hV R hR
    obtain ⟨S, -, hSh, hJS⟩ := hJi A hAc hA hAV
    rw [hJS R hRA]
    exact mapsCoeffsInto_span hS hp (mapsCoeffsInto_of_isLocalizationOf hG hS hp hA (hB.spec_iff.mp hRA).2) hSh
  · intro hk A hAc hA hAV
    obtain ⟨S0, -, hS0A, -, hJS0⟩ := hJ A hAc hAV
    obtain ⟨hsec, hgen2⟩ := hI.sec_gen (J := J) ⟨hS0A, hJS0⟩
    have hIA : sections A J ⊆ A := fun f hf => hf.1
    have hIspan : span A (sections A J) = sections A J := by
      rw [hsec]
      exact congrArg SetLike.coe (Submodule.span_eq _)
    have hkeepI : MapsCoeffsInto p.τ (sections A J) := fun f hf d =>
      ⟨hasCoeffsIn_expansion_of_isHomogeneousSubalgebra hG hp hA f hf.1 d, fun R hR => hk R (hAV hR) f (hf.2 R hR) d⟩
    have hh := eq_span_isHomogeneous_of_mapsCoeffsInto hG hp hA hIA hIspan hkeepI
    refine ⟨{f ∈ sections A J | Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G f}, fun f hf => hf.1.1, fun f hf => hf.2, fun R hR => ?_⟩
    rw [hgen2.2 R hR]
    conv_lhs => rw [hh]
    exact span_span_of_le (hB.spec_iff.mp hR).2.1 _

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties
