import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.SpanInMembership
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BlowupChainLifting
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

section
open scoped Pointwise
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def CoeffsInIntegralClosure {σ : Type} (R : Subalgebra k K) (τ : K → MvPowerSeries σ K) (M : Submodule R K) : Prop :=
  ∀ f ∈ M, HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (M : Set K)) (τ f)

theorem spanIn_integralClosureIdeal (hIcl : IntegralClosureProperties k) {R : Subalgebra k K} {S : Set K} : spanIn R (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R S) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R S :=
  hIcl.span.1

theorem coeffsInIntegralClosure_span (hIcl : IntegralClosureProperties k) (hKeep : PreservationProperties k) {σ : Type} {R : Subalgebra k K} {τ : PowerSeriesHom k K σ} {S : Set K}
    (hK : Preserves τ R) (h : ∀ f ∈ S, HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R S) (τ f)) : CoeffsInIntegralClosure R τ (Submodule.span R S) := by
  intro f hf
  have e : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R ((Submodule.span R S : Submodule R K) : Set K) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R S := hIcl.span.2.1
  rw [e]
  have := hKeep.kspan τ hK (T := Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R S) (fun g hg => by rw [spanIn_integralClosureIdeal hIcl]; exact h g hg) f hf
  rwa [spanIn_integralClosureIdeal hIcl] at this

theorem coeffsInIntegralClosure_mul (hIcl : IntegralClosureProperties k) (hKeep : PreservationProperties k) {σ : Type} {R : Subalgebra k K} {τ : PowerSeriesHom k K σ} {M N : Submodule R K}
    (hK : Preserves τ R) (hM : CoeffsInIntegralClosure R τ M) (hN : CoeffsInIntegralClosure R τ N) : CoeffsInIntegralClosure R τ (M * N) := by
  classical
  have hMN : M * N = Submodule.span R ((M : Set K) * (N : Set K)) := by
    rw [← Submodule.span_mul_span, Submodule.span_eq, Submodule.span_eq]
  intro f hf
  rw [hMN] at hf
  have := hKeep.kspan τ hK (T := Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R ((M * N : Submodule R K) : Set K))
    (S := (M : Set K) * (N : Set K)) ?_ f hf
  · rwa [spanIn_integralClosureIdeal hIcl] at this
  intro g hg d
  obtain ⟨a, ha, b, hb, rfl⟩ := hg
  rw [spanIn_integralClosureIdeal hIcl, map_mul, MvPowerSeries.coeff_mul]
  have e2 : ((Submodule.span R (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R ((M * N : Submodule R K) : Set K)) : Submodule R K) : Set K)
      = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R ((M * N : Submodule R K) : Set K) := spanIn_integralClosureIdeal hIcl
  rw [← e2]
  refine Submodule.sum_mem _ (fun p _ => Submodule.subset_span ?_)
  have h1 := hIcl.mul (hM a ha p.1) (hN b hb p.2)
  rwa [Submodule.span_eq, Submodule.span_eq] at h1

theorem coeffsInIntegralClosure_one (hIcl : IntegralClosureProperties k) {σ : Type} {R : Subalgebra k K} {τ : PowerSeriesHom k K σ} (hK : Preserves τ R) :
    CoeffsInIntegralClosure R τ 1 := by
  intro f hf d
  obtain ⟨y, rfl⟩ := Submodule.mem_one.mp hf
  have h1 : coeff d (τ (algebraMap R K y)) ∈ R := hK _ y.2 d
  have h2 : ((Submodule.span R ((1 : Submodule R K) : Set K) : Submodule R K) : Set K)
      ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R ((1 : Submodule R K) : Set K) := hIcl.span.2.2.1
  rw [Submodule.span_eq] at h2
  exact h2 (Submodule.mem_one.mpr ⟨⟨_, h1⟩, rfl⟩)

theorem coeffsInIntegralClosure_pow (hIcl : IntegralClosureProperties k) (hKeep : PreservationProperties k) {σ : Type} {R : Subalgebra k K} {τ : PowerSeriesHom k K σ} {M : Submodule R K}
    (hK : Preserves τ R) (hM : CoeffsInIntegralClosure R τ M) : ∀ n : ℕ, CoeffsInIntegralClosure R τ (M ^ n)
  | 0 => by rw [pow_zero]; exact coeffsInIntegralClosure_one hIcl hK
  | n + 1 => by rw [pow_succ]; exact coeffsInIntegralClosure_mul hIcl hKeep hK (coeffsInIntegralClosure_pow hIcl hKeep hK hM n) hM

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BlowupChainLifting
