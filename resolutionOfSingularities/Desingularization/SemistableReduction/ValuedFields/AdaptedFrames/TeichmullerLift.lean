import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.SubstitutionStabilizer
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GaussNormEstimates

attribute [local instance] ReductionSetup.nf ReductionSetup.um ReductionSetup.alg ReductionSetup.chp

theorem exists_teichmullerLift {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hLift : ExistsLift.{u} p) : ExistsSemistableReduction k p := by
  intro K _ _ v _ _ hS
  obtain ⟨S⟩ := hS
  have : CompleteSpace S.P := completeSpace_of_sphericallyComplete S.big.sph
  obtain ⟨φ₀, hφ⟩ := hLift S.P S.P₀ S.K' S.N S.comparisonConstant S.r S.gen S.j S.u S.D S.scal S.le₁ S.closedK
    S.closedN S.le₂ S.opb S.aff S.ga
  refine ⟨S.P, S.nf, S.um, S.alg, inferInstance, S.chp, S.η, comparisonMap φ₀ (smul_scalar_eq_self hφ), ‖S.lam‖,
    S.η.fieldRange, S.N, 0, S.big, S.iso, isArc hφ, ne_zero hφ, stabilizer_isSubgroup hφ, le_rfl, ?_, ?_, S.tens,
    ?_, ?_, fun h hiso => mem_stabilizer hφ h hiso⟩
  · intro x hx
    obtain ⟨g, rfl⟩ := AlgHom.mem_fieldRange.1 hx
    exact S.le₂ (S.hL g)
  · rintro x ⟨y, hy, rfl⟩
    simpa [iterateFrobenius_def] using hy
  · refine ⟨0, zero_lt_one, fun g m _ => ⟨PowerSeries.coeff m (comparisonMap φ₀ (smul_scalar_eq_self hφ) g), ?_, by simp⟩⟩
    refine (le_sup_right : power p 0 S.N ≤ _)
      ⟨PowerSeries.coeff m (comparisonMap φ₀ (smul_scalar_eq_self hφ) g), ?_, by simp⟩
    rw [map_apply, coeff_mapRing]
    exact mul_mem (pow_mem (inv_mem (lambda_mem_kernel S)) _) (((hφ.1 _).1).1 m).1
  · refine ⟨S.small.1, lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset ?_) S.small.2⟩
    rintro x (hx | ⟨⟨g, m⟩, rfl⟩)
    · obtain ⟨g, rfl⟩ := AlgHom.mem_fieldRange.1 hx
      exact S.le₂ (S.hL g)
    · show PowerSeries.coeff m (comparisonMap φ₀ (smul_scalar_eq_self hφ) g) ∈ S.N
      rw [map_apply, coeff_mapRing]
      exact mul_mem (pow_mem (inv_mem (lambda_mem_kernel S)) _) (((hφ.1 _).1).1 m).1

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
