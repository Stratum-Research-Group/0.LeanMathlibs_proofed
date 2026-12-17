import Desingularization.LogResolution.StableChartRefinement.AutomorphismFamily
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

structure LogCoordinateSystem (K : IntermediateField k Ω) where
  r : ℕ
  c : ℕ
  s : ℕ
  x : Fin r → Ω
  y : Fin c → Ω
  W : Fin s → Ω
  R : Subalgebra k Ω
  aff : ∃ (κ : Subfield Ω) (B : Subalgebra k Ω), IsAffineModel κ (normValuation Ω) K B ∧ (R : Set Ω) = centerLocalization (normValuation Ω) B
  x_mem : ∀ i, x i ∈ R ∧ x i ≠ 0 ∧ ‖x i‖ < 1
  y_mem : ∀ j, y j ∈ R ∧ ‖y j‖ < 1
  W_mem : ∀ l, W l ∈ R
  max_eq : ∀ f ∈ R, ‖f‖ < 1 → MemIdealSpan R (Sum.elim x y) f
  res_pb : ∀ f ∈ R, ∃ g : (Fin s → Fin (ringExpChar Ω)) → Ω, (∀ I, g I ∈ R) ∧
    ‖f - ∑ I, (∏ l, W l ^ (I l : ℕ)) * g I ^ ringExpChar Ω‖ < 1
  res_pind : ∀ g : (Fin s → Fin (ringExpChar Ω)) → Ω, (∀ I, g I ∈ R) →
    ‖∑ I, (∏ l, W l ^ (I l : ℕ)) * g I ^ ringExpChar Ω‖ < 1 → ∀ I, ‖g I‖ < 1
  pb : ∀ f ∈ K, ∃! a : (Fin r ⊕ Fin c ⊕ Fin s → Fin (ringExpChar Ω)) → Ω, (∀ I, a I ∈ K) ∧
    f = ∑ I, (∏ j, (Sum.elim x (Sum.elim y W) j) ^ (I j : ℕ)) * a I ^ ringExpChar Ω

variable {K : IntermediateField k Ω}
abbrev LogCoordinateSystem.CoordinateIndex (σ : LogCoordinateSystem K) : Type := Fin σ.r ⊕ Fin σ.c ⊕ Fin σ.s
def LogCoordinateSystem.coordinateFamily (σ : LogCoordinateSystem K) : σ.CoordinateIndex → Ω := Sum.elim σ.x (Sum.elim σ.y σ.W)
def LogCoordinateSystem.translationFactor (σ : LogCoordinateSystem K) : σ.CoordinateIndex → Ω := Sum.elim σ.x fun _ => 1

structure CoordinateTranslation (K : IntermediateField k Ω) where
  σ : LogCoordinateSystem K
  l : σ.CoordinateIndex
  τ : K →ₐ[(⊥ : Subfield k)] PowerSeries K
  id0 : ∀ f, PowerSeries.constantCoeff (τ f) = f
  apply_coordinate : ∀ i (f n : K), (f : Ω) = σ.coordinateFamily i → (n : Ω) = σ.translationFactor i →
    τ f = PowerSeries.C f + (if i = l then PowerSeries.C n * PowerSeries.X else 0)
  cap : ℝ
  cap_pos : 0 < cap
  cap_lt : cap < 1

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
