import Desingularization.SemistableReduction.StableCharts.IsometricFamilies
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

structure RegularLocalChart (K : IntermediateField k Ω) where
  r : ℕ
  c : ℕ
  s : ℕ
  x : Fin r → Ω
  y : Fin c → Ω
  W : Fin s → Ω
  R : Subalgebra k Ω
  aff : ∃ B : Subalgebra k Ω, IsAffineModel (normValuation Ω) K B ∧ (R : Set Ω) = localizationSetAtCenter (normValuation Ω) B
  x_mem : ∀ i, x i ∈ R ∧ x i ≠ 0 ∧ ‖x i‖ < 1
  y_mem : ∀ j, y j ∈ R ∧ ‖y j‖ < 1
  W_mem : ∀ l, W l ∈ R
  max_eq : ∀ f ∈ R, ‖f‖ < 1 → MemIdealSpan R (Sum.elim x y) f
  resIndep : Desingularization.AlgebraicIndependentResidues k (normValuation Ω) W
  res_sep : ResidueSeparableOver (normValuation Ω) R W
  dim_eq : ((r + c + s : ℕ) : Cardinal.{u}) = Algebra.trdeg k K

variable {K : IntermediateField k Ω}
abbrev RegularLocalChart.CoordinateIndex (σ : RegularLocalChart K) : Type := Fin σ.r ⊕ Fin σ.c ⊕ Fin σ.s
def RegularLocalChart.coordinates (σ : RegularLocalChart K) : σ.CoordinateIndex → Ω := Sum.elim σ.x (Sum.elim σ.y σ.W)
def RegularLocalChart.logParametersOrOne (σ : RegularLocalChart K) : σ.CoordinateIndex → Ω := Sum.elim σ.x fun _ => 1

structure CoordinateTranslation (K : IntermediateField k Ω) where
  σ : RegularLocalChart K
  l : σ.CoordinateIndex
  τ : K →ₐ[k] PowerSeries K
  id0 : ∀ f, PowerSeries.constantCoeff (τ f) = f
  apply_coord : ∀ i (f n : K), (f : Ω) = σ.coordinates i → (n : Ω) = σ.logParametersOrOne i →
    τ f = PowerSeries.C f + (if i = l then PowerSeries.C n * PowerSeries.X else 0)
  cap : ℝ
  cap_pos : 0 < cap
  cap_lt : cap < 1

def CoordinateTranslation.IsNormNonincreasing (A : CoordinateTranslation K) (t : ℝ) : Prop :=
  ∀ (f : K) (a : ℕ), ‖((PowerSeries.coeff a (A.τ f) : K) : Ω)‖ * t ^ a ≤ ‖(f : Ω)‖

def CoordinateTranslation.IsExtension (A : CoordinateTranslation K) {L : IntermediateField k Ω} (h : K ≤ L) {s : ℕ} (u : Fin s → Ω)
    (τ' : L →ₐ[k] PowerSeries L) : Prop :=
  (∀ (f : K) a, ((PowerSeries.coeff a (τ' (inclusion h f)) : L) : Ω) = (PowerSeries.coeff a (A.τ f) : K)) ∧
  ∀ i (f : L), (f : Ω) = u i → τ' f = PowerSeries.C f

variable (k Ω)

def ExistsStableChartAdaptedToAxes : Prop := ∀ (K₀ : IntermediateField k Ω) (j : ℕ) (T : Fin j → Ω), Algebra.EssFiniteType k K₀ →
  AlgebraicIndependent K₀ T → HasLocalMonomializationAtAllEmbeddings (normValuation Ω) K₀ → IsFullValuation (normValuation Ω) (adjoinTuple K₀ T) →
  ∀ (N : ℕ) (a : Fin N → Ω), 0 < N → IsGaussTuple (normValuation Ω) (adjoinTuple K₀ T).val a 1 →
  ∀ (n : ℕ) (FF : Fin n → IsometricFamily (adjoinTuple K₀ T) a), (∀ t, (FF t).IsGroupLaw) → (∀ i, ∃ t, (FF t).IsTorus K₀ T i) →
  ∀ (m : ℕ) (Ax : Fin m → CoordinateTranslation (adjoinTuple K₀ T)) (g : ℝ), 1 < g →
  ∀ A, IsAffineModel (normValuation Ω) (adjoinTuple K₀ T) A → ∀ Ψ : Finset Ω, (∀ ψ ∈ Ψ, ψ ∈ adjoinTuple K₀ T ∧ ψ ≠ 0) →
  ∃ (s : ℕ) (u : Fin s → Ω) (c : Fin s → ℝ≥0) (ℓ : Fin m → Fin s) (C : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) u))
    (FF' : Fin n → IsometricFamily (adjoinTuple (adjoinTuple K₀ T) u) a) (Tor : Fin s → IsometricFamily (adjoinTuple (adjoinTuple K₀ T) u) a),
    (∀ i, 0 < c i ∧ c i < 1) ∧ IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) a).val u c ∧
    C.HasMonomialDenominatorsOver (A ⊔ Algebra.adjoin k (Set.range u)) ∧ (∀ ψ ∈ Ψ, C.IsAdaptedMonomial ψ) ∧ (∀ i, C.IsAdaptedMonomial (u i)) ∧
    (∀ t, (∀ f ∈ adjoinTuple K₀ T, (FF' t).g f = (FF t).g f) ∧ (∀ i, (FF' t).g (u i) = u i) ∧ StableAt C a (FF' t).g) ∧
    (∀ i, (Tor i).IsTorus (adjoinTuple K₀ T) u i ∧ StableAt C a (Tor i).g) ∧
    ∀ l, (c (ℓ l) : ℝ) ≤ (Ax l).cap ∧
      (∀ t, 0 < t → ¬ (Ax l).IsNormNonincreasing t → (c (ℓ l) : ℝ) < t * g) ∧
      ∀ τ', (Ax l).IsExtension le_sup_left u τ' →
        (∀ f : adjoinTuple (adjoinTuple K₀ T) u, (f : Ω) ∈ C.R → ∀ e, u (ℓ l) ^ e * (PowerSeries.coeff e (τ' f) : adjoinTuple (adjoinTuple K₀ T) u) ∈ C.R) ∧
        (∀ i (f : adjoinTuple (adjoinTuple K₀ T) u), (f : Ω) = C.x i → ∀ e,
          u (ℓ l) ^ e * (PowerSeries.coeff e (τ' f) : adjoinTuple (adjoinTuple K₀ T) u) / C.x i ∈ C.R) ∧
        ((c (ℓ l) : ℝ) < (Ax l).cap → ∃ (f : adjoinTuple (adjoinTuple K₀ T) u) (e : ℕ), 0 < e ∧
          (((f : Ω) ∈ C.R ∧ ‖u (ℓ l) ^ e * (PowerSeries.coeff e (τ' f) : adjoinTuple (adjoinTuple K₀ T) u)‖ = 1) ∨
           ∃ i, (f : Ω) = C.x i ∧ ‖u (ℓ l) ^ e * (PowerSeries.coeff e (τ' f) : adjoinTuple (adjoinTuple K₀ T) u) / C.x i‖ = 1))

end Desingularization.SemistableReduction.CubeTranslations
