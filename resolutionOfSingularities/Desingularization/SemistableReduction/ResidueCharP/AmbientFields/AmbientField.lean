import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.LevelSubrings (normValuation adjoinRange IsGaussTuple IsometricFamily CoordinateShift ImagesHaveExtensionProperty IsStableUnder)

instance RankOneBase.instAlgClosed {kk : Type u} [Field kk] (g : RankOneBase kk) : IsAlgClosed g.Eb := g.ground.1

theorem RankOneBase.charZero_or_charP {kk : Type u} [Field kk] (g : RankOneBase kk) (p : ℕ) [Fact p.Prime] [CharP kk p] :
    CharZero g.Eb ∨ CharP g.Eb p := by
  obtain ⟨q, hq⟩ := CharP.exists g.Eb
  rcases CharP.char_is_prime_or_zero g.Eb q with hq' | rfl
  · right
    have h0 : ((q : ℕ) : g.Eb) = 0 := CharP.cast_eq_zero g.Eb q
    have h1 : ((q : ℕ) : kk) = 0 := by
      have h2 : ((q : ℕ) : g.vE.integer) = 0 := Subtype.ext (by simp [h0])
      have h3 : g.ρ ((q : ℕ) : g.vE.integer) = 0 := by rw [h2, map_zero]
      rw [map_natCast] at h3
      exact h3
    have h4 : p ∣ q := (CharP.cast_eq_zero_iff kk p q).1 h1
    have h5 : p = q := (Nat.prime_dvd_prime_iff_eq Fact.out hq').1 h4
    exact h5 ▸ hq
  · left
    exact CharP.charP_to_charZero g.Eb

structure IsAmbientField {k : Type u} [Field k] (vk : Valuation k ℝ≥0) (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω]
    [Algebra k Ω] : Prop where
  compat : ∀ c : k, ‖algebraMap k Ω c‖ = ((vk c : ℝ≥0) : ℝ)
  algc : IsAlgClosed Ω
  cpl : Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.IsCompleteValuation (normValuation Ω)
  ext : ∀ (L : IntermediateField k Ω), Algebra.trdeg k L < Cardinal.aleph0 → ∀ σ : L →ₐ[k] Ω,
    (∀ z : L, ‖σ z‖ = ‖(z : Ω)‖) → ∃ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ ∀ z : L, j z = σ z
  gauss : ∀ (L : IntermediateField k Ω), Algebra.trdeg k L < Cardinal.aleph0 → ∀ (n : ℕ) (r : Fin n → ℝ≥0),
    (∀ i, 0 < r i) → ∃ b : Fin n → Ω, IsGaussTuple L.val b r

abbrev IsAmbientFieldOfGround {kk : Type u} [Field kk] (g : RankOneBase kk) (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] [Algebra g.Eb Ω] : Prop :=
  IsAmbientField g.vE Ω

def ChartTheoremConclusion {k : Type u} [Field k] (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) : Prop :=
  ∀ (N : ℕ) (a : Fin N → Ω), 0 < N → IsGaussTuple (adjoinRange K₀ T).val a 1 →
  ∀ (n : ℕ) (FF : Fin n → IsometricFamily (adjoinRange K₀ T) a), (∀ t, (FF t).IsGroupLaw) → (∀ i, ∃ t, (FF t).IsTorus K₀ T i) →
  ∀ (m : ℕ) (Ax : Fin m → CoordinateShift (adjoinRange K₀ T)) (γ : ℝ), 1 < γ →
  ∀ A, IsAffineModel (normValuation Ω) (adjoinRange K₀ T) A → ∀ Ψ : Finset Ω, (∀ ψ ∈ Ψ, ψ ∈ adjoinRange K₀ T ∧ ψ ≠ 0) →
  ∃ (s : ℕ) (u : Fin s → Ω) (c : Fin s → ℝ≥0) (ℓ : Fin m → Fin s) (C : ValuationChart (normValuation Ω) (adjoinRange (adjoinRange K₀ T) u))
    (FF' : Fin n → IsometricFamily (adjoinRange (adjoinRange K₀ T) u) a) (Tor : Fin s → IsometricFamily (adjoinRange (adjoinRange K₀ T) u) a),
    (∀ i, 0 < c i ∧ c i < 1) ∧ IsGaussTuple (adjoinRange (adjoinRange K₀ T) a).val u c ∧
    C.HasMonomialDenominatorsOver (A ⊔ Algebra.adjoin (groundValuationRing k (normValuation Ω)) (Set.range u)) ∧ (∀ ψ ∈ Ψ, C.IsAdaptedMonomial ψ) ∧ (∀ i, C.IsAdaptedMonomial (u i)) ∧
    (∀ t, (∀ f ∈ adjoinRange K₀ T, (FF' t).g f = (FF t).g f) ∧ (∀ i, (FF' t).g (u i) = u i) ∧ IsStableUnder C a (FF' t).g) ∧
    (∀ i, (Tor i).IsTorus (adjoinRange K₀ T) u i ∧ IsStableUnder C a (Tor i).g) ∧
    ∀ l, (c (ℓ l) : ℝ) ≤ (Ax l).cap ∧
      (∀ t, 0 < t → ¬ (Ax l).FixesAtRadius t → (c (ℓ l) : ℝ) < t * γ) ∧
      ∀ τ', (Ax l).IsExtension le_sup_left u τ' →
        (∀ f : adjoinRange (adjoinRange K₀ T) u, (f : Ω) ∈ C.R → ∀ e,
          u (ℓ l) ^ e * (PowerSeries.coeff e (τ' f) : adjoinRange (adjoinRange K₀ T) u) ∈ C.R) ∧
        (∀ i (f : adjoinRange (adjoinRange K₀ T) u), (f : Ω) = C.x i → ∀ e,
          u (ℓ l) ^ e * (PowerSeries.coeff e (τ' f) : adjoinRange (adjoinRange K₀ T) u) / C.x i ∈ C.R) ∧
        (∀ f : adjoinRange (adjoinRange K₀ T) u, (f : Ω) = C.x0 → ∀ e,
          u (ℓ l) ^ e * (PowerSeries.coeff e (τ' f) : adjoinRange (adjoinRange K₀ T) u) / C.x0 ∈ C.R) ∧
        ((c (ℓ l) : ℝ) < (Ax l).cap → ∃ (f : adjoinRange (adjoinRange K₀ T) u) (e : ℕ), 0 < e ∧
          (((f : Ω) ∈ C.R ∧ ‖u (ℓ l) ^ e * (PowerSeries.coeff e (τ' f) : adjoinRange (adjoinRange K₀ T) u)‖ = 1) ∨
           (∃ i, (f : Ω) = C.x i ∧ ‖u (ℓ l) ^ e * (PowerSeries.coeff e (τ' f) : adjoinRange (adjoinRange K₀ T) u) / C.x i‖ = 1) ∨
           ((f : Ω) = C.x0 ∧ ‖u (ℓ l) ^ e * (PowerSeries.coeff e (τ' f) : adjoinRange (adjoinRange K₀ T) u) / C.x0‖ = 1)))

def ChartTheorem (k : Type u) [Field k] (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] : Prop :=
  ∀ (K₀ : IntermediateField k Ω) (j : ℕ) (T : Fin j → Ω), Algebra.EssFiniteType k K₀ →
  AlgebraicIndependent K₀ T → ImagesHaveExtensionProperty K₀ → IsFull (normValuation Ω) (adjoinRange K₀ T) → ChartTheoremConclusion Ω K₀ T

end Desingularization.SemistableReduction.LevelIdeals
