import Desingularization.SemistableReduction.LocalDominatingModels.LaurentMonomials
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.HomogeneousMonomialLocalization
import Desingularization.FunctorialResolution.BlockChains.Patching.Dominance
open scoped BigOperators
namespace Desingularization.SemistableReduction.Cubes.TorusWeightIsMonomial
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TorusWeightIsMonomial.exists_isUnitIn_div_laurentMonomial (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {π : Desingularization.LogRegularModels.IdealSheaf k K} {A3 y' : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ}
    {Q : AddSubmonoid (Fin r → ℤ)} {yy : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}
    (hLC : IsEtaleLogChart π A3 e Q yy W a₀) (hy' : y' ∈ Desingularization.LogRegularModels.spec A3) :
    ∀ m ∈ Desingularization.LogRegularModels.monomials π y', ∃ q ∈ Q, Desingularization.LogRegularModels.IsUnitIn y' (m / laurentMonomial e q) := by
  have hy'pt : IsPoint y' := ⟨A3, hLC.1, hy'⟩
  obtain ⟨C', φ, -, hCQ, -, hφu, -⟩ := L.chartGood K π A3 r c d e Q yy W a₀ hLC y' hy'
  intro m hm
  obtain ⟨b, hb, hbu⟩ := L.monoForm K π y' hy'pt C' m hm
  rw [hCQ] at hb
  obtain ⟨q, hq, rfl⟩ := AddSubmonoid.mem_map.1 hb
  refine ⟨q, hq, ?_⟩
  have h1 := hφu q
  have hsplit : m / laurentMonomial e q = (m / laurentMonomial C'.e (φ q)) * (laurentMonomial e q / laurentMonomial C'.e (φ q))⁻¹ := by
    have := laurentMonomial_ne_zero e q
    have := laurentMonomial_ne_zero C'.e (φ q)
    field_simp
  rw [hsplit]
  exact LogBlowupPoint.isUnitIn_mul hbu (LogBlowupPoint.isUnitIn_inv h1)

end Desingularization.SemistableReduction.Cubes.TorusWeightIsMonomial
