import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RelativeRadical
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeWeightIdealMonomial
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointGoodOfGood
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {K : Type u} [Field K] [Algebra k K]

theorem exists_isUnitIn_div_laurentMonomial (L : CommutativeAlgebraHypotheses k) {π : IdealSheaf k K} {A3 y' : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ}
    {Q : AddSubmonoid (Fin r → ℤ)} {yy : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}
    (hLC : IsLogChart π A3 e Q yy W a₀) (hy' : y' ∈ spec A3) :
    ∀ m ∈ monomials π y', ∃ q ∈ Q, IsUnitIn y' (m / laurentMonomial e q) := by
  have hy'pt : IsPoint y' := ⟨A3, hLC.1, hy'⟩
  obtain ⟨C', φ, -, hCQ, -, hφu, -⟩ := L.chartGood K π A3 r c d e Q yy W a₀ hLC y' hy'
  intro m hm
  obtain ⟨b, hb, hbu⟩ := L.monoForm K π y' hy'pt C' m hm
  rw [hCQ] at hb
  obtain ⟨q, hq, rfl⟩ := AddSubmonoid.mem_map.1 hb
  refine ⟨q, hq, ?_⟩
  have h1 := hφu q
  have key : m / laurentMonomial e q = (m / laurentMonomial C'.e (φ q)) * (laurentMonomial e q / laurentMonomial C'.e (φ q))⁻¹ := by
    have := laurentMonomial_ne_zero e q
    have := laurentMonomial_ne_zero C'.e (φ q)
    field_simp
  rw [key]
  exact LogBlowupPoints.isUnitIn_mul hbu (LogBlowupPoints.isUnitIn_inv h1)

theorem laurentMonomial_mem_and_mem_radicalIn {π : IdealSheaf k K} {A3 y' : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ}
    {Q : AddSubmonoid (Fin r → ℤ)} {yy : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}
    (hB : SubalgebraSpecProperties k) (hLC : IsLogChart π A3 e Q yy W a₀) (hy' : y' ∈ spec A3) (hπy' : π y' ⊆ y') :
    ∀ q ∈ Q, laurentMonomial e q ∈ A3 ∧ ∀ f ∈ π y', f ∈ radicalIn y' {laurentMonomial e q} := by
  obtain ⟨-, -, -, -, ⟨-, hPA, -⟩, -, ha₀, hord, hrad⟩ := hLC
  have hA3 : A3 ≤ y' := le_of_mem_spec hB hy'
  have hmem : ∀ q ∈ Q, laurentMonomial e q ∈ A3 := fun q hq => hPA (Or.inl (Or.inl ⟨q, hq, rfl⟩))
  intro q hq
  refine ⟨hmem q hq, fun f hf => ?_⟩
  have h1 : f ∈ radicalIn y' (π y') := ⟨hπy' hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  rw [hrad y' hy'] at h1
  obtain ⟨n, hn⟩ := hord q hq
  refine mem_radicalIn_trans h1 (mem_radicalIn_singleton_iff.2 ⟨hA3 (hmem _ ha₀), n, laurentMonomial e (n • a₀ - q), hA3 (hmem _ hn), ?_⟩)
  rw [← laurentMonomial_nsmul, ← laurentMonomial_add, sub_add_cancel]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeWeightIdealMonomial
