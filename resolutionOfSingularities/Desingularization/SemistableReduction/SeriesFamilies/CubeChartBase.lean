import Desingularization.SemistableReduction.SeriesFamilies.MonomialsLinearIndependence
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def cubeChartBase (i : K →ₐ[k] K') (A1 : Subalgebra k K) {m : ℕ} (v : Fin m → K') : Subalgebra k K' :=
  Algebra.adjoin k ((A1.map i : Set K') ∪ Set.range v)

theorem isEtaleLogChart_cubeChartBase (hB : SubalgebraSpectrumProperties k) (i : K →ₐ[k] K') {m : ℕ} (v : Fin m → K') (hv : AlgebraicIndependent i.fieldRange v)
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) (hv0 : ∀ b, v b ≠ 0)
    {π₀ : Desingularization.LogRegularModels.IdealSheaf k K} {A1 : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)}
    {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ} (h : IsEtaleLogChart π₀ A1 e Q y W a₀) :
    IsEtaleLogChart (fun _ => {laurentMonomial (extendUnitsByVars i e v hv0) (Fin.append a₀ 1)}) (cubeChartBase i A1 v) (extendUnitsByVars i e v hv0) (prodNatSubmonoid m Q)
      (i ∘ y) (i ∘ W) (Fin.append a₀ 1) := by
  obtain ⟨hch, hfg, hsat, hgen', ⟨hPA, hEt⟩, hind, ha₀, hord, -⟩ := h
  refine ⟨isChart_adjoinVars i hch v hv hgen, prodNatSubmonoid_fg hfg, mem_prodNatSubmonoid_of_nsmul_mem hsat, closure_prodNatSubmonoid_eq_top hgen', ?_,
    monomialsLinearIndependent_extendUnitsByVars i v hv hv0 e Q y W hind,
    (exists_nsmul_append_one_sub_mem_prodNatSubmonoid ha₀ hord).1, (exists_nsmul_append_one_sub_mem_prodNatSubmonoid ha₀ hord).2, fun _ _ => rfl⟩
  rw [monomialSubalgebra_extendUnitsByVars_eq_adjoinVars]
  exact exists_isEtaleInclusion_adjoinVars i v hv hPA hEt
end
end Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood
