import Desingularization.SemistableReduction.PolydiscInvariance.MonomialElements
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfInvariantBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations.ExtendedPresentation
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem hasCoeffsIn_radical_of_mapsToUnitMultiple {R : Subalgebra k K} {τ : K → MvPowerSeries σ K} {p : K} (hp : p ∈ R)
    (h : MapsToUnitMultiple (R : Set K) τ p) : HasCoeffsIn (Desingularization.LogRegularModels.radical R {p}) (τ p) := by
  obtain ⟨u, hu, -, hup⟩ := h
  intro d
  rw [hup, coeff_C_mul]
  refine ⟨R.mul_mem hp (hu d), 1, ?_⟩
  rw [pow_one]
  show _ ∈ (Submodule.span R {p} : Set K)
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  exact ⟨⟨_, hu d⟩, by rw [mul_comm]; rfl⟩

theorem mapsToUnitMultiple_of_mem_monomials_principalIdeal (hK : CoeffPreservationProperties k) {R : Subalgebra k K} (hRpt : IsPoint R) {p : K} (hpR : p ∈ R) (hp0 : p ≠ 0)
    (q : LocalPresentation k K) (hq : PreservesCoeffs q.τ (R : Set K) ∧ MapsToUnitMultiple (R : Set K) q.τ p) {a : K} (ha : a ∈ Desingularization.LogRegularModels.monomials (principalIdeal p) R) :
    MapsToUnitMultiple (R : Set K) q.τ a := by
  refine hK.kmono q.τ (πR := {p}) q.id0 hRpt hq.1 (by simpa using hpR) ⟨p, rfl, hp0⟩ ?_ ha.1 ha.2.1 ?_
  · intro f hf
    rw [Set.mem_singleton_iff.1 hf]
    exact hasCoeffsIn_radical_of_mapsToUnitMultiple hpR hq.2
  · intro f hf
    rw [Set.mem_singleton_iff.1 hf]
    exact ha.2.2 (Submodule.subset_span rfl)

end Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfInvariantBall
