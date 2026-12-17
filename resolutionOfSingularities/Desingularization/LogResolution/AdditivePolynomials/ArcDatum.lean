import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AdditivePolynomials.ArcGroupLaw
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.GaussPointExtension

attribute [local instance] ValuedFieldEmbeddingSetting.nf ValuedFieldEmbeddingSetting.um ValuedFieldEmbeddingSetting.alg ValuedFieldEmbeddingSetting.chp

theorem arcDatumOfPFiniteOfBoundedDerivations_of_existsPowerSeriesLift {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hLift : ExistsPowerSeriesLift.{u} p) : ArcDatumOfPFiniteOfBoundedDerivations k p := by
  intro K _ _ v _ _ hS
  obtain ⟨S⟩ := hS
  have : CompleteSpace S.P := completeSpace_of_sphericallyComplete S.big.sph
  obtain ⟨φ₀, hφ⟩ := hLift S.P S.P₀ S.K' S.N S.affinoidRing S.r S.gen S.j S.u S.D S.scal S.le₁ S.closedK
    S.closedN S.le₂ S.opb S.aff S.ga
  refine ⟨S.P, S.nf, S.um, S.alg, inferInstance, S.chp, S.η, arc φ₀ (lift_algebraMap_eq_C hφ), ‖S.lam‖,
    S.η.fieldRange, S.N, 0, S.big, S.iso, isConvergentArc hφ, isNonNullArc hφ, arcGroupLawAt hφ, le_rfl, ?_, ?_, S.tens,
    ?_, ?_, fun h hiso => exists_isStabilizedWithin hφ h hiso⟩
  · intro x hx
    obtain ⟨g, rfl⟩ := AlgHom.mem_fieldRange.1 hx
    exact S.le₂ (S.hL g)
  · rintro x ⟨y, hy, rfl⟩
    simpa [iterateFrobenius_def] using hy
  · refine ⟨0, zero_lt_one, fun g m _ => ⟨PowerSeries.coeff m (arc φ₀ (lift_algebraMap_eq_C hφ) g), ?_, by simp⟩⟩
    refine (le_sup_right : frobeniusPowImage p 0 S.N ≤ _)
      ⟨PowerSeries.coeff m (arc φ₀ (lift_algebraMap_eq_C hφ) g), ?_, by simp⟩
    rw [arc_apply, coeff_arcRingHom]
    exact mul_mem (pow_mem (inv_mem (scalar_mem_ambientSubfield S)) _) (((hφ.1 _).1).1 m).1
  · refine ⟨S.small.1, lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset ?_) S.small.2⟩
    rintro x (hx | ⟨⟨g, m⟩, rfl⟩)
    · obtain ⟨g, rfl⟩ := AlgHom.mem_fieldRange.1 hx
      exact S.le₂ (S.hL g)
    · show PowerSeries.coeff m (arc φ₀ (lift_algebraMap_eq_C hφ) g) ∈ S.N
      rw [arc_apply, coeff_arcRingHom]
      exact mul_mem (pow_mem (inv_mem (scalar_mem_ambientSubfield S)) _) (((hφ.1 _).1).1 m).1

end Desingularization.LogResolution.AnalyticFrames
