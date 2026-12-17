import Foliation.Curves.GlobalStep.ValuationChartDataAndLocalProps
import Foliation.Curves.GlobalStep.UpperBoundAtDivisorialCore

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Statement.CompleteModels GlobalStep

universe u

section alg
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem nsmul_le_valuation_of_mem_pow' (μ : AddValuation L (WithTop ℤ)) (A' : Subalgebra k L) (hA : ∀ x ∈ A', 0 ≤ μ x)
    (P : Submodule A' L) (b : WithTop ℤ) (hP : ∀ x ∈ P, b ≤ μ x) : ∀ m : ℕ, ∀ x ∈ P ^ m, m • b ≤ μ x := by
  intro m
  induction m with
  | zero =>
    intro x hx
    rw [pow_zero, Submodule.mem_one] at hx
    obtain ⟨a, rfl⟩ := hx
    rw [zero_nsmul]
    exact hA _ a.2
  | succ m ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun y hy z hz => ?_) (fun y z hy hz => ?_)
    · rw [AddValuation.map_mul, succ_nsmul]
      exact add_le_add (ih y hy) (hP z hz)
    · exact le_trans (le_min hy hz) (AddValuation.map_add μ _ _)

theorem valuation_le_of_mem_span_singleton' (μ : AddValuation L (WithTop ℤ)) (A' : Subalgebra k L) (hA : ∀ x ∈ A', 0 ≤ μ x)
    (y : L) : ∀ x ∈ Submodule.span A' {y}, μ y ≤ μ x := by
  intro x hx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  show μ y ≤ μ ((a : L) * y)
  rw [AddValuation.map_mul]
  exact le_add_of_nonneg_left (hA _ a.2)

end alg

section loc
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {D : Derivation k K K} {X W : Model k K}
  {β : IdealSheaf k K} {G : GluingSecondBlowupData D X W β} {ν : AddValuation K (WithTop ℤ)} {R₀ : Subalgebra k K}
  {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (d : ValuationChartData G ν R₀ L)

theorem gen_pow_mem_firstTauIdeal (i : Fin d.numFirstGens) : (algebraMap K L (d.firstGens i)) ^ G.divisorData.tauMult ∈ d.firstTauIdeal := by
  show _ ∈ ((Submodule.span d.chart.A' (tauBracketGenerators d.chart.δ d.tauRoot (fun i => algebraMap K L (d.firstGens i)))) ^ G.divisorData.tauMult ⊔
    Submodule.span d.chart.A' {algebraMap K L (d.chart.T d.boundaryIndex)} : Submodule d.chart.A' L)
  apply Submodule.mem_sup_left
  apply Submodule.pow_mem_pow
  apply Submodule.subset_span
  have := mem_tauBracketGenerators d.chart.δ d.tauRoot (fun i => algebraMap K L (d.firstGens i)) 0 i
  simpa using this

theorem boundaryEquation_mem_firstTauIdeal : algebraMap K L (d.chart.T d.boundaryIndex) ∈ d.firstTauIdeal := by
  show _ ∈ ((Submodule.span d.chart.A' (tauBracketGenerators d.chart.δ d.tauRoot (fun i => algebraMap K L (d.firstGens i)))) ^ G.divisorData.tauMult ⊔
    Submodule.span d.chart.A' {algebraMap K L (d.chart.T d.boundaryIndex)} : Submodule d.chart.A' L)
  exact Submodule.mem_sup_right (Submodule.subset_span rfl)

theorem min_le_valuation_of_mem_secondTauIdeal (hA : ∀ x ∈ d.chart.A', 0 ≤ d.μ x) (T : ℤ) (hT : d.μ d.tauRoot = T)
    (hstrict : ∀ g : L, g ≠ 0 → d.μ g < d.μ (d.chart.δ g) + T) (B : WithTop ℤ)
    (hB : ∀ i, B ≤ d.μ (algebraMap K L (d.secondGens i))) :
    ∀ x ∈ d.secondTauIdeal, min (G.divisorData.tauMult • B) (G.divisorData.twistExp • d.μ (algebraMap K L (d.chart.T d.boundaryIndex))) ≤ d.μ x := by
  intro x hx
  change x ∈ ((Submodule.span d.chart.A' (tauBracketGenerators d.chart.δ d.tauRoot (fun i => algebraMap K L (d.secondGens i)))) ^ G.divisorData.tauMult ⊔
    Submodule.span d.chart.A' {algebraMap K L (d.chart.T d.boundaryIndex) ^ G.divisorData.twistExp} : Submodule d.chart.A' L) at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  have h1 : ∀ w ∈ Submodule.span d.chart.A' (tauBracketGenerators d.chart.δ d.tauRoot (fun i => algebraMap K L (d.secondGens i))), B ≤ d.μ w :=
    min_le_valuation_of_mem_span_tauBracketGenerators d.μ d.chart.δ d.chart.A' hA d.tauRoot T hT hstrict _ B hB
  have hy' := nsmul_le_valuation_of_mem_pow' d.μ d.chart.A' hA _ B h1 G.divisorData.tauMult y hy
  have hz' := valuation_le_of_mem_span_singleton' d.μ d.chart.A' hA _ z hz
  rw [AddValuation.map_pow] at hz'
  exact le_trans (min_le_min hy' hz') (AddValuation.map_add d.μ _ _)

end loc

end Foliation.Curves.GlobalStep
