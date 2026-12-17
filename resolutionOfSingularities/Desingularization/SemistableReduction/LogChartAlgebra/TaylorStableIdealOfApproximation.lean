import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LogChartAlgebra.TaylorSystem
import Desingularization.SemistableReduction.LogChartAlgebra.TaylorMapAtPoint
open scoped BigOperators
open MvPowerSeries IsLocalRing
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorApproximation
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones
universe u

theorem laurentMonomial_of_parameterVar_eq_zero {k K : Type u} [Field k] [Field K] [Algebra k K] (Q : TaylorChartData k K) {p : Q.TaylorVars → ℤ}
    (hp : ∀ i, Q.isParameterVar i = true → p i = 0) : Q.laurentMonomial p = laurentMonomial Q.L.e (fun i => p (Sum.inl i)) := by
  rw [TaylorChartData.laurentMonomial_eq_mul_prod]
  have : ∀ j, p (Sum.inr (Sum.inl j)) = 0 := fun j => hp _ rfl
  simp [this]

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorApproximation

namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorApproximation Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX
universe u

theorem taylorStableIdealMonomial_of_taylorApproximationProperty (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hG : ExistsLogChartNearPoint k)
    (hT : LogChartTaylorExistsUnique k) (hS : LogCoordSeparatingTranscendenceBasis k) (hA : TaylorApproximationProperty k) : TaylorStableIdealMonomial k := by
  intro K _ _ π R hR C τ I h0 hTay hIdealSubsetRing hspan hIst
  obtain ⟨hex, huniq⟩ := existsUniqueTaylorMapAtPoint_of_logChart k hB hG hT K π R hR C
  obtain ⟨τ1, h01, hT1, hkeep⟩ := hex 1
  have hτ : τ = τ1 := huniq τ τ1 h0 h01 (fun i => by rw [hTay.1, hT1.1]) (fun i => by rw [hTay.2.1, hT1.2.1])
    (fun i => by rw [hTay.2.2, hT1.2.2])
  have hK : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f) := by rw [hτ]; exact hkeep R.one_mem
  have hy : ∀ j, C.y j ≠ 0 := fun j => by
    have := (hS K π R hR C).1.ne_zero (Sum.inr (Sum.inl j))
    simpa using this
  let Q : TaylorChartData k K := ⟨R, π R, C, τ, h0, hTay, hK, hy, fun x => hB.isU_iff x⟩
  have hpt := hB.pt hR
  haveI : IsLocalRing R := hB.loc_iff.1 hpt.1
  haveI : IsNoetherianRing R := hpt.2.2.2.1
  let J : Ideal R := (Submodule.span R I).comap (Algebra.linearMap R K)
  have hJ : ∀ x : R, x ∈ J ↔ (x : K) ∈ I := by
    intro x
    show (x : K) ∈ (Submodule.span R I : Set K) ↔ _
    rw [show ((Submodule.span R I : Submodule R K) : Set K) = I from hspan]
  have hstab : ∀ N, ∀ f ∈ J, Q.taylorSystem.D N f ∈ J := by
    intro N f hf
    rw [hJ] at hf ⊢
    exact hIst f hf N
  have hEqSpanYFreeMonomial := Q.taylorSystem.eq_span_yFree_monomial_of_hasseDeriv_mem (hA K Q) J hstab
  apply Set.Subset.antisymm
  · intro f hf
    have hfJ : (⟨f, hIdealSubsetRing hf⟩ : R) ∈ J := (hJ _).2 hf
    rw [hEqSpanYFreeMonomial] at hfJ
    have key : ∀ x ∈ Ideal.span {x | ∃ p, Q.taylorSystem.Valid p ∧ (∀ i, Q.taylorSystem.isY i = true → p i = 0) ∧ Q.taylorSystem.mon p ∈ J ∧
        x = Q.taylorSystem.mon p}, (x : K) ∈ Submodule.span R (I ∩ {m | ∃ a ∈ C.Q, m = laurentMonomial C.e a}) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨p, hp, hpy, hpJ, rfl⟩ := hx
        refine Submodule.subset_span ⟨(hJ _).1 hpJ, fun i => p (Sum.inl i), hp.1, ?_⟩
        show ((Q.monomial p : R) : K) = _
        rw [TaylorChartData.coe_monomial _ hp, laurentMonomial_of_parameterVar_eq_zero Q hpy]
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul r x _ hx => exact Submodule.smul_mem _ r hx
    exact key _ hfJ
  · intro f hf
    have : f ∈ (Submodule.span R I : Set K) :=
      Submodule.span_mono Set.inter_subset_left hf
    rwa [show ((Submodule.span R I : Submodule R K) : Set K) = I from hspan] at this

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
