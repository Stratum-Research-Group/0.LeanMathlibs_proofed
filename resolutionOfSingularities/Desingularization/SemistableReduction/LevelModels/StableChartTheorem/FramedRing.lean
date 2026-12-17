import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.IsometricFamily
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelSubrings
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

structure FramedRing (K : IntermediateField k Ω) where
  r : ℕ
  c : ℕ
  s : ℕ
  π : k
  x0 : Ω
  x : Fin r → Ω
  y : Fin c → Ω
  W : Fin s → Ω
  R : Subalgebra (groundValuationRing k (normValuation Ω)) Ω
  aff : ∃ B : Subalgebra (groundValuationRing k (normValuation Ω)) Ω, IsAffineModel (normValuation Ω) K B ∧ (R : Set Ω) = localizationAtCenter (normValuation Ω) B
  pi_ne : π ≠ 0
  pi_lt : normValuation Ω (algebraMap k Ω π) < 1
  prod_eq : x0 * ∏ i, x i = algebraMap k Ω π
  x0_mem : x0 ∈ R ∧ normValuation Ω x0 < 1
  x_mem : ∀ i, x i ∈ R ∧ normValuation Ω (x i) < 1
  y_mem : ∀ j, y j ∈ R ∧ normValuation Ω (y j) < 1
  W_mem : ∀ l, W l ∈ R
  max_eq : ∀ f ∈ R, normValuation Ω f < 1 → ∃ (ϖ : k) (a₀ a' : Ω) (a : Fin r → Ω) (b : Fin c → Ω),
    normValuation Ω (algebraMap k Ω ϖ) < 1 ∧ a₀ ∈ R ∧ a' ∈ R ∧ (∀ i, a i ∈ R) ∧ (∀ j, b j ∈ R) ∧
    f = algebraMap k Ω ϖ * a₀ + a' * x0 + ∑ i, a i * x i + ∑ j, b j * y j
  resIndep : Desingularization.SemistableReduction.TerminalPresentations.ResiduesAlgebraicIndependent k (normValuation Ω) W
  res_sep : ∀ f ∈ R, ∃ G : (MvPolynomial (Fin s) (groundValuationRing k (normValuation Ω)))[X],
    normValuation Ω ((G.map (MvPolynomial.aeval W).toRingHom).eval f) < 1 ∧
    normValuation Ω ((derivative (G.map (MvPolynomial.aeval W).toRingHom)).eval f) = 1
  dim_eq : ((r + c + s : ℕ) : Cardinal.{u}) = Algebra.trdeg k K

variable {K : IntermediateField k Ω}
abbrev FramedRing.Index (σ : FramedRing K) : Type := Fin σ.r ⊕ Fin σ.c ⊕ Fin σ.s
def FramedRing.coord (σ : FramedRing K) : σ.Index → Ω := Sum.elim σ.x (Sum.elim σ.y σ.W)
def FramedRing.axisScale (σ : FramedRing K) : σ.Index → Ω := Sum.elim σ.x fun _ => 1

structure CoordinateShift (K : IntermediateField k Ω) where
  σ : FramedRing K
  l : σ.Index
  hm : Bool := false
  τ : K →ₐ[k] PowerSeries K
  id0 : ∀ f, PowerSeries.constantCoeff (τ f) = f
  taylor_coord : ∀ i (f n : K), (f : Ω) = σ.coord i → (n : Ω) = (if hm then σ.coord i else σ.axisScale i) →
    τ f = PowerSeries.C f + (if i = l then PowerSeries.C n * PowerSeries.X else 0)
  tay0 : ∀ f : K, (f : Ω) = σ.x0 → τ f * (1 + if l.isLeft then PowerSeries.X else 0) = PowerSeries.C f
  cap : ℝ
  cap_pos : 0 < cap
  cap_lt : cap < 1

def CoordinateShift.FixesAtRadius (A : CoordinateShift K) (t : ℝ) : Prop :=
  ∀ (f : K) (e : ℕ), ‖((PowerSeries.coeff e (A.τ f) : K) : Ω)‖ * t ^ e ≤ ‖(f : Ω)‖

def CoordinateShift.IsExtension (A : CoordinateShift K) {L : IntermediateField k Ω} (h : K ≤ L) {s : ℕ} (u : Fin s → Ω)
    (τ' : L →ₐ[k] PowerSeries L) : Prop :=
  (∀ (f : K) e, ((PowerSeries.coeff e (τ' (inclusion h f)) : L) : Ω) = (PowerSeries.coeff e (A.τ f) : K)) ∧
  ∀ i (f : L), (f : Ω) = u i → τ' f = PowerSeries.C f

end Desingularization.SemistableReduction.LevelSubrings
