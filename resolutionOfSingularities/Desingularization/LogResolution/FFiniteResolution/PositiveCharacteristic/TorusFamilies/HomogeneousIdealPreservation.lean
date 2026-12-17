import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.HomogeneousSpanOfPreserved
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealSheafAndIntegralClosureProperties
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusPresentationProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ}

theorem preserves_spanIn_of_isHomogeneous (hS : PowerSeriesMapProperties k) {G : TorusGrading k K j} {p : LocalPresentation k K} (hp : IsTorusPresentation G p)
    {R : Subalgebra k K} {S : Set K} (hkR : Preserves p.τ (R : Set K)) (hSh : ∀ f ∈ S, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G f) :
    Preserves p.τ (spanIn R S) := by
  obtain ⟨h, hτ⟩ := expansion_eq_of_isTorusPresentation hp
  intro f hf
  unfold spanIn at hf
  refine Submodule.span_induction (p := fun x _ => HasCoeffsIn (spanIn R S) (p.τ x)) ?_ ?_ ?_ ?_ hf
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

theorem isHomogeneousIdeal_iff_preserves (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hG : BirationalSubalgebras.GradedSubalgebraProperties k) (hI : BirationalSubalgebras.IdealSheafProperties k) (hS : PowerSeriesMapProperties k)
    {G : TorusGrading k K j} {p : LocalPresentation k K} {V : BirationalSpace k K} {J : IdealSheaf k K} (hp : IsTorusPresentation G p)
    (hV : G.IsCoveredByGradedCharts V) (hJ : IsCoherentIdeal V J) : G.IsHomogeneousIdeal V J ↔ ∀ R ∈ V, Preserves p.τ (J R) := by
  constructor
  · intro hJi R hR
    obtain ⟨A, hAc, hA, hRA, hAV⟩ := hV R hR
    obtain ⟨S, -, hSh, hJS⟩ := hJi A hAc hA hAV
    rw [hJS R hRA]
    exact preserves_spanIn_of_isHomogeneous hS hp (preserves_localization_of_isTorusPresentation hG hS hp hA (hB.spec_iff.mp hRA).2) hSh
  · intro hk A hAc hA hAV
    obtain ⟨S0, -, hS0A, -, hJS0⟩ := hJ A hAc hAV
    obtain ⟨hsec, hgen2⟩ := hI.sec_gen (J := J) ⟨hS0A, hJS0⟩
    have hIA : sectionsOnChart A J ⊆ A := fun f hf => hf.1
    have hIspan : spanIn A (sectionsOnChart A J) = sectionsOnChart A J := by
      rw [hsec]; simp [spanIn]
    have hkeepI : Preserves p.τ (sectionsOnChart A J) := fun f hf d =>
      ⟨hasCoeffsIn_expansion_of_isTorusPresentation hG hp hA f hf.1 d, fun R hR => hk R (hAV hR) f (hf.2 R hR) d⟩
    have hh := eq_spanIn_isHomogeneous_of_preserves hG hp hA hIA hIspan hkeepI
    refine ⟨{f ∈ sectionsOnChart A J | Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G f}, fun f hf => hf.1.1, fun f hf => hf.2, fun R hR => ?_⟩
    rw [hgen2.2 R hR]
    conv_lhs => rw [hh]
    exact spanIn_spanIn (hB.spec_iff.mp hR).2.1 _

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusPresentationProperties
