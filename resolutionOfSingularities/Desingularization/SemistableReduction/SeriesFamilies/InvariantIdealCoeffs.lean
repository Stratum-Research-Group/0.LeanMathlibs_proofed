import Desingularization.SemistableReduction.SeriesFamilies.HomogeneousSpan
import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureAndIdealSheaves
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ}

theorem preservesCoeffs_spanIn_of_isHomogeneous (hS : CoeffSpanProperties k) {G : Desingularization.LogRegularModels.TorusGrading k K j} {p : LocalPresentation k K} (hp : IsTorusPresentation G p)
    {R : Subalgebra k K} {S : Set K} (hkR : PreservesCoeffs p.τ (R : Set K)) (hSh : ∀ f ∈ S, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G f) :
    PreservesCoeffs p.τ (Desingularization.LogRegularModels.spanIn R S) := by
  obtain ⟨h, hτ⟩ := exists_expand_eq_of_isTorusPresentation hp
  intro f hf
  unfold Desingularization.LogRegularModels.spanIn at hf
  refine Submodule.span_induction (p := fun x _ => HasCoeffsIn (Desingularization.LogRegularModels.spanIn R S) (p.τ x)) ?_ ?_ ?_ ?_ hf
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

theorem invariantIdeal_iff_forall_preservesCoeffs (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hG : BirationalAlgebra.GradingProperties k) (hI : BirationalAlgebra.CoherentIdealProperties k) (hS : CoeffSpanProperties k)
    {G : Desingularization.LogRegularModels.TorusGrading k K j} {p : LocalPresentation k K} {V : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} (hp : IsTorusPresentation G p)
    (hV : G.IsCoveredByInvariantCharts V) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal V J) : G.IsInvariantIdeal V J ↔ ∀ R ∈ V, PreservesCoeffs p.τ (J R) := by
  constructor
  · intro hJi R hR
    obtain ⟨A, hAc, hA, hRA, hAV⟩ := hV R hR
    obtain ⟨S, -, hSh, hJS⟩ := hJi A hAc hA hAV
    rw [hJS R hRA]
    exact preservesCoeffs_spanIn_of_isHomogeneous hS hp (preservesCoeffs_of_isLocalizationOf hG hS hp hA (hB.spec_iff.mp hRA).2) hSh
  · intro hk A hAc hA hAV
    obtain ⟨S0, -, hS0A, -, hJS0⟩ := hJ A hAc hAV
    obtain ⟨hsec, hgen2⟩ := hI.sec_gen (J := J) ⟨hS0A, hJS0⟩
    have hIA : sections A J ⊆ A := fun f hf => hf.1
    have hIspan : Desingularization.LogRegularModels.spanIn A (sections A J) = sections A J := by
      rw [hsec]
      simp [Desingularization.LogRegularModels.spanIn]
    have hkeepI : PreservesCoeffs p.τ (sections A J) := fun f hf d =>
      ⟨hasCoeffsIn_expand_of_isInvariant hG hp hA f hf.1 d, fun R hR => hk R (hAV hR) f (hf.2 R hR) d⟩
    have hh := eq_spanIn_isHomogeneous_of_preservesCoeffs hG hp hA hIA hIspan hkeepI
    refine ⟨{f ∈ sections A J | Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G f}, fun f hf => hf.1.1, fun f hf => hf.2, fun R hR => ?_⟩
    rw [hgen2.2 R hR]
    conv_lhs => rw [hh]
    exact spanIn_spanIn (hB.spec_iff.mp hR).2.1 _

end
end Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations
