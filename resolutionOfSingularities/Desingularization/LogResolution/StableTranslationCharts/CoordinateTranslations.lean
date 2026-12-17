import Desingularization.LogResolution.StableChartRefinement.AutomorphismFamily
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.StableCharts
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

structure RegularLogCoordinates (K : IntermediateField k Ω) where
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

def RegularLogCoordinates.IsEssentiallyOfFiniteTypeOver (σ : RegularLogCoordinates K) (κ : Subfield Ω) : Prop := ∃ B : Subalgebra k Ω, IsAffineModel κ (normValuation Ω) K B ∧ (σ.R : Set Ω) = centerLocalization (normValuation Ω) B
abbrev RegularLogCoordinates.CoordinateIndex (σ : RegularLogCoordinates K) : Type := Fin σ.r ⊕ Fin σ.c ⊕ Fin σ.s
def RegularLogCoordinates.coordinate (σ : RegularLogCoordinates K) : σ.CoordinateIndex → Ω := Sum.elim σ.x (Sum.elim σ.y σ.W)
def RegularLogCoordinates.translationScale (σ : RegularLogCoordinates K) : σ.CoordinateIndex → Ω := Sum.elim σ.x fun _ => 1

structure CoordinateTranslation (K : IntermediateField k Ω) where
  σ : RegularLogCoordinates K
  l : σ.CoordinateIndex
  τ : K →ₐ[k] PowerSeries K
  id0 : ∀ f, PowerSeries.constantCoeff (τ f) = f
  translation_coordinate : ∀ i (f n : K), (f : Ω) = σ.coordinate i → (n : Ω) = σ.translationScale i →
    τ f = PowerSeries.C f + (if i = l then PowerSeries.C n * PowerSeries.X else 0)
  cap : ℝ
  cap_pos : 0 < cap
  cap_lt : cap < 1

def CoordinateTranslation.IsNormNonincreasingOnDisc (A : CoordinateTranslation K) (t : ℝ) : Prop :=
  ∀ (f : K) (a : ℕ), ‖((PowerSeries.coeff a (A.τ f) : K) : Ω)‖ * t ^ a ≤ ‖(f : Ω)‖

def CoordinateTranslation.IsExtensionFixing (A : CoordinateTranslation K) {L : IntermediateField k Ω} (h : K ≤ L) {s : ℕ} (u : Fin s → Ω)
    (τ' : L →ₐ[k] PowerSeries L) : Prop :=
  (∀ (f : K) a, ((PowerSeries.coeff a (τ' (inclusion h f)) : L) : Ω) = (PowerSeries.coeff a (A.τ f) : K)) ∧
  ∀ i (f : L), (f : Ω) = u i → τ' f = PowerSeries.C f

variable (k Ω)

def ExistsStableTranslationChart : Prop := ∀ (gk : Subfield Ω) (K₀ : IntermediateField k Ω) (j : ℕ) (T : Fin j → Ω),
  Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.IsGround (normValuation Ω) gk K₀ → (IsLargeHahnField k Ω ∧ IsSmall K₀) →
  AlgebraicIndependent K₀ T → HasLocalMonomializationAtThick gk (normValuation Ω) K₀ → Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.IsThick (normValuation Ω) (adjoinTuple K₀ T) →
  ∀ (N : ℕ) (a : Fin N → Ω), 0 < N → IsGaussTuple (normValuation Ω) (adjoinTuple K₀ T).val a 1 →
  ∀ (n : ℕ) (FF : Fin n → AutomorphismFamily gk (adjoinTuple K₀ T) a), (∀ t, (FF t).HasGroupLaw) → (∀ i, ∃ t, (FF t).IsTorusAction K₀ T i) →
  ∀ (m : ℕ) (Ax : Fin m → CoordinateTranslation (adjoinTuple K₀ T)) (g : ℝ), (∀ l, (Ax l).σ.IsEssentiallyOfFiniteTypeOver gk) → 1 < g →
  ∀ A, IsAffineModel gk (normValuation Ω) (adjoinTuple K₀ T) A → ∀ Ψ : Finset Ω, (∀ ψ ∈ Ψ, ψ ∈ adjoinTuple K₀ T ∧ ψ ≠ 0) →
  ∃ (s : ℕ) (u : Fin s → Ω) (c : Fin s → ℝ≥0) (ℓ : Fin m → Fin s) (C : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) u))
    (FF' : Fin n → AutomorphismFamily gk (adjoinTuple (adjoinTuple K₀ T) u) a) (Tor : Fin s → AutomorphismFamily gk (adjoinTuple (adjoinTuple K₀ T) u) a),
    (∀ i, 0 < c i ∧ c i < 1) ∧ IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) a).val u c ∧
    C.IsCenterOfFiniteType gk ∧ C.HasMonomialDenominators (A ⊔ Algebra.adjoin k (Set.range u)) ∧ (∀ ψ ∈ Ψ, C.IsAdaptedMonomial ψ) ∧ (∀ i, C.IsAdaptedMonomial (u i)) ∧
    (∀ t, (∀ f ∈ adjoinTuple K₀ T, (FF' t).g f = (FF t).g f) ∧ (∀ i, (FF' t).g (u i) = u i) ∧ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.IsStableUnderAlgEquiv gk C a (FF' t).g) ∧
    (∀ i, (Tor i).IsTorusAction (adjoinTuple K₀ T) u i ∧ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.IsStableUnderAlgEquiv gk C a (Tor i).g) ∧
    ∀ l, (c (ℓ l) : ℝ) ≤ (Ax l).cap ∧
      (∀ t, 0 < t → ¬ (Ax l).IsNormNonincreasingOnDisc t → (c (ℓ l) : ℝ) < t * g) ∧
      ∀ τ', (Ax l).IsExtensionFixing le_sup_left u τ' →
        (∀ f : adjoinTuple (adjoinTuple K₀ T) u, (f : Ω) ∈ C.R → ∀ e, u (ℓ l) ^ e * (PowerSeries.coeff e (τ' f) : adjoinTuple (adjoinTuple K₀ T) u) ∈ C.R) ∧
        (∀ i (f : adjoinTuple (adjoinTuple K₀ T) u), (f : Ω) = C.x i → ∀ e,
          u (ℓ l) ^ e * (PowerSeries.coeff e (τ' f) : adjoinTuple (adjoinTuple K₀ T) u) / C.x i ∈ C.R) ∧
        ((c (ℓ l) : ℝ) < (Ax l).cap → ∃ (f : adjoinTuple (adjoinTuple K₀ T) u) (e : ℕ), 0 < e ∧
          (((f : Ω) ∈ C.R ∧ ‖u (ℓ l) ^ e * (PowerSeries.coeff e (τ' f) : adjoinTuple (adjoinTuple K₀ T) u)‖ = 1) ∨
           ∃ i, (f : Ω) = C.x i ∧ ‖u (ℓ l) ^ e * (PowerSeries.coeff e (τ' f) : adjoinTuple (adjoinTuple K₀ T) u) / C.x i‖ = 1))

end Desingularization.LogResolution.StableCharts
