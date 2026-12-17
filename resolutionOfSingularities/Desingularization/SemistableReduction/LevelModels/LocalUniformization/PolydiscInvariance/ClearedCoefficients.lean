import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RootDisplacement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ScaledBallCarried
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ : Type}

namespace RescaledExtensionHypotheses
variable {q : PowerSeriesHom vk K σ} {Sg : Set K} {θ : K} {g : Polynomial K} {h h' : K} {s : Finset K}
  {m N : ℕ} {i : K →ₐ[k] K'} {v : K'} {ψ : PowerSeriesHom vk K' σ} (Cx : RescaledExtensionHypotheses q Sg θ g h h' s m N i v ψ)
include Cx

theorem map_eq_C_add_C_mul_scaledDisplacement : ψ (i θ) = C (i θ) + C (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) * i (Polynomial.eval θ (Polynomial.derivative g))) *
    scaledDisplacement i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g))) := by
  obtain ⟨-, hZ0, hE, -⟩ := Cx.rootDisplacement_mem_and_taylorMoved_eval_eq_zero
  rw [Cx.map_eq_mapRescale_rescaleComp, hE, map_add (mapRescale i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))),
    map_mul (mapRescale i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))), mapRescale_C, mapRescale_C, mapRescale_eq_C_mul_scaledDisplacement _ _ _ hZ0, ← mul_assoc,
    ← map_mul (C : K' →+* MvPowerSeries σ K'), mul_comm (i (Polynomial.eval θ (Polynomial.derivative g)))]

theorem adjoin_le_adjoin : Algebra.adjoin vk.integer Sg ≤ Algebra.adjoin vk.integer (s : Set K) := Algebra.adjoin_le Cx.hxA

theorem mapRescale_rescale_eq_C_add_C_mul {F : MvPowerSeries σ K} (hF : F ∈ Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra (Algebra.adjoin vk.integer Sg) σ) :
    i (constantCoeff F) ∈ Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N}) ∧
    ∃ E ∈ Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N})) σ,
      mapRescale i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) (rescale (fun _ => Polynomial.eval θ (Polynomial.derivative g) ^ 2) F) =
        C (i (constantCoeff F)) + C (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) * i (Polynomial.eval θ (Polynomial.derivative g))) * E := by
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    rcases hF with ⟨f, hf, rfl⟩ | ⟨j, rfl⟩
    · show i (constantCoeff (C f : MvPowerSeries σ K)) ∈
          Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N}) ∧
        ∃ E ∈ Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N})) σ,
        mapRescale i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
            (rescale (fun _ => Polynomial.eval θ (Polynomial.derivative g) ^ 2) (C f)) =
          C (i (constantCoeff (C f : MvPowerSeries σ K))) +
            C (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) * i (Polynomial.eval θ (Polynomial.derivative g))) * E
      rw [constantCoeff_C]
      exact ⟨Cx.map_mem_adjoin_of_mem (Cx.adjoin_le_adjoin hf), 0, Subalgebra.zero_mem _, by rw [rescale_C, mapRescale_C, mul_zero, add_zero]⟩
    · rw [constantCoeff_X, map_zero]
      refine ⟨Subalgebra.zero_mem _, C (i (Polynomial.eval θ (Polynomial.derivative g))) * X j,
        Subalgebra.mul_mem _ (C_mem_polynomialSubalgebra Cx.map_derivative_eval_mem) (X_mem_polynomialSubalgebra _ j), ?_⟩
      rw [rescale_X, map_mul (mapRescale i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))), mapRescale_C, mapRescale_X, map_zero, zero_add,
        ← mul_assoc, ← mul_assoc,
        ← map_mul (C : K' →+* MvPowerSeries σ K'), ← map_mul (C : K' →+* MvPowerSeries σ K'), map_pow i]
      congr 2; ring
  | algebraMap r =>
    rw [MvPowerSeries.algebraMap_apply, constantCoeff_C]
    exact ⟨Cx.map_mem_adjoin_of_mem (Subalgebra.algebraMap_mem _ r), 0, Subalgebra.zero_mem _, by rw [rescale_C, mapRescale_C, mul_zero, add_zero]⟩
  | add F G _ _ hF hG =>
    obtain ⟨ha, Ea, hEa, ea⟩ := hF
    obtain ⟨hb, Eb, hEb, eb⟩ := hG
    have hc : constantCoeff (F + G) = constantCoeff F + constantCoeff G := map_add _ _ _
    refine ⟨by rw [hc, map_add]; exact Subalgebra.add_mem _ ha hb, Ea + Eb, Subalgebra.add_mem _ hEa hEb, ?_⟩
    rw [hc, map_add (rescale fun _ : σ => Polynomial.eval θ (Polynomial.derivative g) ^ 2),
      map_add (mapRescale i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))), ea, eb, map_add i,
      map_add (C : K' →+* MvPowerSeries σ K')]
    ring
  | mul F G _ _ hF hG =>
    obtain ⟨ha, Ea, hEa, ea⟩ := hF
    obtain ⟨hb, Eb, hEb, eb⟩ := hG
    have hc : constantCoeff (F * G) = constantCoeff F * constantCoeff G := map_mul _ _ _
    refine ⟨by rw [hc, map_mul]; exact Subalgebra.mul_mem _ ha hb,
      C (i (constantCoeff F)) * Eb + Ea * C (i (constantCoeff G)) +
        C (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) * i (Polynomial.eval θ (Polynomial.derivative g))) * Ea * Eb, ?_, ?_⟩
    · exact Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.mul_mem _ (C_mem_polynomialSubalgebra ha) hEb)
        (Subalgebra.mul_mem _ hEa (C_mem_polynomialSubalgebra hb)))
        (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (C_mem_polynomialSubalgebra (Subalgebra.mul_mem _ Cx.scale_mem Cx.map_derivative_eval_mem)) hEa) hEb)
    · rw [hc, map_mul (rescale fun _ : σ => Polynomial.eval θ (Polynomial.derivative g) ^ 2),
        map_mul (mapRescale i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))), ea, eb,
        map_mul i (constantCoeff F) (constantCoeff G),
        map_mul (C : K' →+* MvPowerSeries σ K') (i (constantCoeff F)) (i (constantCoeff G))]
      generalize (C (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) * i (Polynomial.eval θ (Polynomial.derivative g))) :
        MvPowerSeries σ K') = W
      ring

theorem mapRescale_rescale_mem_polynomialSubalgebra {F : MvPowerSeries σ K} (hF : F ∈ Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra (Algebra.adjoin vk.integer Sg) σ) :
    mapRescale i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) (rescale (fun _ => Polynomial.eval θ (Polynomial.derivative g) ^ 2) F) ∈
      Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N})) σ := by
  obtain ⟨h0, E, hE, e⟩ := Cx.mapRescale_rescale_eq_C_add_C_mul hF
  rw [e]
  exact Subalgebra.add_mem _ (C_mem_polynomialSubalgebra h0) (Subalgebra.mul_mem _ (C_mem_polynomialSubalgebra (Subalgebra.mul_mem _ Cx.scale_mem Cx.map_derivative_eval_mem)) hE)

theorem constantCoeff_mapRescale_rescale (F : MvPowerSeries σ K) :
    constantCoeff (mapRescale i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
      (rescale (fun _ => Polynomial.eval θ (Polynomial.derivative g) ^ 2) F)) = i (constantCoeff F) := by
  have h0 : Finsupp.degree (0 : σ →₀ ℕ) = 0 := map_zero _
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_mapRescale, coeff_rescale_const, coeff_zero_eq_constantCoeff_apply, h0,
    pow_zero, pow_zero, one_mul, one_mul]

theorem map_mem_quotientByConstOneSubalgebra {f : K} (hf : f ∈ Sg) :
    ψ (i f) ∈ quotientByConstOneSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N})) σ) := by
  obtain ⟨P₁, h1, P₂, h2, hu, he⟩ := Cx.hR f hf
  refine ⟨_, Cx.mapRescale_rescale_mem_polynomialSubalgebra h1, _, Cx.mapRescale_rescale_mem_polynomialSubalgebra h2, by rw [Cx.constantCoeff_mapRescale_rescale, hu, map_one], ?_⟩
  rw [Cx.map_eq_mapRescale_rescaleComp, rescaleComp_apply, ← map_mul, ← map_mul, he]

theorem adjoin_le_comap_quotientByConstOneSubalgebra : Algebra.adjoin vk.integer Sg ≤
    (quotientByConstOneSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N})) σ)).comap
      (AlgHom.restrictScalars vk.integer (ψ.comp i)) := by
  apply Algebra.adjoin_le
  intro f hf
  refine (Subalgebra.mem_comap _ _ _).2 ?_
  rw [AlgHom.restrictScalars_apply, AlgHom.comp_apply]
  exact Cx.map_mem_quotientByConstOneSubalgebra hf

theorem exists_mul_map_sub_C_eq_C_mul {f : K} (hf : f ∈ Sg) :
    ∃ E ∈ Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N})) σ,
    ∃ D ∈ Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N})) σ,
    constantCoeff D = 1 ∧
    D * (ψ (i f) - C (i f)) =
      C (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) * i (Polynomial.eval θ (Polynomial.derivative g))) * E := by
  obtain ⟨P₁, h1, P₂, h2, hu, he⟩ := Cx.hR f hf
  have hQ : P₁ - P₂ * C f ∈ Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra (Algebra.adjoin vk.integer Sg) σ :=
    Subalgebra.sub_mem _ h1 (Subalgebra.mul_mem _ h2 (C_mem_polynomialSubalgebra (Algebra.subset_adjoin hf)))
  have hQ0 : constantCoeff (P₁ - P₂ * C f) = 0 := by
    rw [← he, map_sub, map_mul, map_mul, hu, Cx.hq f, constantCoeff_C, sub_self]
  obtain ⟨-, E, hE, e⟩ := Cx.mapRescale_rescale_eq_C_add_C_mul hQ
  rw [hQ0, map_zero, map_zero, zero_add] at e
  refine ⟨E, hE, _, Cx.mapRescale_rescale_mem_polynomialSubalgebra h2, by rw [Cx.constantCoeff_mapRescale_rescale, hu, map_one], ?_⟩
  rw [← e, Cx.map_eq_mapRescale_rescaleComp, rescaleComp_apply, ← he, map_sub (rescale fun _ : σ => Polynomial.eval θ (Polynomial.derivative g) ^ 2),
    map_sub (mapRescale i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))),
    map_mul (rescale fun _ : σ => Polynomial.eval θ (Polynomial.derivative g) ^ 2),
    map_mul (mapRescale i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))),
    map_mul (rescale fun _ : σ => Polynomial.eval θ (Polynomial.derivative g) ^ 2),
    map_mul (mapRescale i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))),
    rescale_C, mapRescale_C]
  ring

theorem exists_mul_map_coeff_mem_polynomialSubalgebra : ∃ D ∈ Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N})) σ,
    constantCoeff D = 1 ∧ ∀ l, D * ψ (i (g.coeff l)) ∈
      Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N})) σ := by
  obtain ⟨D, hD, hD1, hDl⟩ := exists_mul_mem_of_mem_quotientByConstOneSubalgebra
    (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N})) σ)
    (fun l => ψ (i (g.coeff l))) (fun l => Cx.adjoin_le_comap_quotientByConstOneSubalgebra (Cx.D.gP l))
    (g.natDegree + 1)
  refine ⟨D, hD, hD1, fun l => ?_⟩
  by_cases hl : l < g.natDegree + 1
  · exact hDl l hl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, map_zero, mul_zero]
    exact Subalgebra.zero_mem _

noncomputable def coeffDenominator : MvPowerSeries σ K' := Cx.exists_mul_map_coeff_mem_polynomialSubalgebra.choose
theorem coeffDenominator_mem : Cx.coeffDenominator ∈ Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N})) σ :=
  Cx.exists_mul_map_coeff_mem_polynomialSubalgebra.choose_spec.1
theorem constantCoeff_coeffDenominator : constantCoeff Cx.coeffDenominator = 1 := Cx.exists_mul_map_coeff_mem_polynomialSubalgebra.choose_spec.2.1
theorem coeffDenominator_mul_map_coeff_mem (l : ℕ) : Cx.coeffDenominator * ψ (i (g.coeff l)) ∈
    Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N})) σ :=
  Cx.exists_mul_map_coeff_mem_polynomialSubalgebra.choose_spec.2.2 l

theorem sum_displacementEquationCoeff_mul_scaledDisplacement_pow_eq_zero : ∑ j ∈ Finset.range ((taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g).natDegree + 1),
    displacementEquationCoeff i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
      (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) * i (Polynomial.eval θ (Polynomial.derivative g)))
      (i (Polynomial.eval θ (Polynomial.derivative g))) (taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g) j *
    scaledDisplacement i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g))) ^ j = 0 := by
  obtain ⟨-, hZ0, -, -, -, -, hTev⟩ := Cx.rootDisplacement_mem_and_taylorMoved_eval_eq_zero
  have h1 : ((taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g).map
      (mapRescale i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)))).eval
      (mapRescale i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
        (C (Polynomial.eval θ (Polynomial.derivative g)) * rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g)))) = 0 := by
    rw [Polynomial.eval_map, Polynomial.eval₂_hom, hTev, map_zero]
  rw [map_mul (mapRescale i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))), mapRescale_C, mapRescale_eq_C_mul_scaledDisplacement _ _ _ hZ0, ← mul_assoc,
    ← map_mul (C : K' →+* MvPowerSeries σ K'),
    mul_comm (i (Polynomial.eval θ (Polynomial.derivative g))),
    Polynomial.eval_eq_sum_range' (n := (taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g).natDegree + 1)
      (lt_of_le_of_lt (Polynomial.natDegree_map_le) (lt_add_one _))] at h1
  simp only [displacementEquationCoeff, Polynomial.coeff_map] at h1 ⊢
  generalize taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g = T at h1 ⊢
  generalize scaledDisplacement i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
    (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g))) = Z at h1 ⊢
  generalize mapRescale i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) = ρ at h1 ⊢
  generalize i (Polynomial.eval θ (Polynomial.derivative g)) = D at h1 ⊢
  generalize i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) * D = w at h1 ⊢
  have h2 : ∑ j ∈ Finset.range (T.natDegree + 1), C (w ^ j * (w * D)⁻¹) * ρ (T.coeff j) * Z ^ j =
      C (w * D)⁻¹ * ∑ j ∈ Finset.range (T.natDegree + 1), ρ (T.coeff j) * (C w * Z) ^ j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, map_pow, mul_pow]; ring
  rw [h2, h1, mul_zero]

end RescaledExtensionHypotheses

theorem coeff_displacementEquationCoeff (i : K →ₐ[k] K') (t w D : K') (T : Polynomial (MvPowerSeries σ K)) (j : ℕ) (d : σ →₀ ℕ) :
    coeff d (displacementEquationCoeff i t w D T j) = w ^ j * (w * D)⁻¹ * (t ^ Finsupp.degree d * i (coeff d (T.coeff j))) := by
  rw [displacementEquationCoeff, coeff_C_mul, coeff_mapRescale]

namespace RescaledExtensionHypotheses
variable {q : PowerSeriesHom vk K σ} {Sg : Set K} {θ : K} {g : Polynomial K} {h h' : K} {s : Finset K}
  {m N : ℕ} {i : K →ₐ[k] K'} {v : K'} {ψ : PowerSeriesHom vk K' σ} (Cx : RescaledExtensionHypotheses q Sg θ g h h' s m N i v ψ)
include Cx

theorem map_pow_mul_sq_mem : i (h ^ (N - 2) * h' ^ 2) ∈
    Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N}) :=
  Cx.map_mem_adjoin_of_mem (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ Cx.h_mem_adjoin _) (Subalgebra.pow_mem _ (Cx.adjoin_insert_le_adjoin Cx.D.h'B) _))

theorem map_coeff_taylorMoved_mem (j : ℕ) (d : σ →₀ ℕ) : i (coeff d ((taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g).coeff j)) ∈
    Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N}) :=
  Cx.map_mem_adjoin_of_mem (Cx.adjoin_insert_le_adjoin ((Cx.rootDisplacement_mem_and_taylorMoved_eval_eq_zero.2.2.2.1 j).1 d))

theorem coeff_displacementEquationCoeff_zero_mem (d : σ →₀ ℕ) : coeff d (displacementEquationCoeff i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
      (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) * i (Polynomial.eval θ (Polynomial.derivative g)))
      (i (Polynomial.eval θ (Polynomial.derivative g))) (taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g) 0) ∈
    Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N}) := by
  rw [coeff_displacementEquationCoeff]
  by_cases hd : d = 0
  · subst hd; rw [coeff_zero_eq_constantCoeff_apply, Cx.rootDisplacement_mem_and_taylorMoved_eval_eq_zero.2.2.2.2.1]; simp
  · obtain ⟨b, hb, hbe⟩ := (Cx.rootDisplacement_mem_and_taylorMoved_eval_eq_zero.2.2.2.1 0).2 d hd
    rw [hbe]
    have hdeg : Finsupp.degree d ≠ 0 := by rwa [Ne, Finsupp.degree_eq_zero_iff]
    have e : (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) * i (Polynomial.eval θ (Polynomial.derivative g))) ^ 0 *
        (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) * i (Polynomial.eval θ (Polynomial.derivative g)) *
          i (Polynomial.eval θ (Polynomial.derivative g)))⁻¹ *
        ((i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) ^ Finsupp.degree d *
          i (Polynomial.eval θ (Polynomial.derivative g) ^ 2 * b)) =
        (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) ^ (Finsupp.degree d - 1) * i b := by
      have ht := Cx.scale_ne_zero; have hD := Cx.map_derivative_eval_ne_zero
      rw [map_mul (i : K →ₐ[k] K') (Polynomial.eval θ (Polynomial.derivative g) ^ 2) b, map_pow i]
      generalize i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) = T at ht ⊢
      generalize i (Polynomial.eval θ (Polynomial.derivative g)) = D at hD ⊢
      obtain ⟨n, hn⟩ : ∃ n, Finsupp.degree d = n + 1 := ⟨Finsupp.degree d - 1, by omega⟩
      rw [hn, Nat.add_sub_cancel]
      field_simp
      ring
    rw [e]; exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ Cx.scale_mem _) (Cx.map_mem_adjoin_of_mem (Cx.adjoin_insert_le_adjoin hb))

theorem constantCoeff_displacementEquationCoeff_zero : constantCoeff (displacementEquationCoeff i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
      (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) * i (Polynomial.eval θ (Polynomial.derivative g)))
      (i (Polynomial.eval θ (Polynomial.derivative g))) (taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g) 0) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_displacementEquationCoeff, coeff_zero_eq_constantCoeff_apply, Cx.rootDisplacement_mem_and_taylorMoved_eval_eq_zero.2.2.2.2.1]; simp

theorem constantCoeff_displacementEquationCoeff_one : constantCoeff (displacementEquationCoeff i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
      (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) * i (Polynomial.eval θ (Polynomial.derivative g)))
      (i (Polynomial.eval θ (Polynomial.derivative g))) (taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g) 1) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_displacementEquationCoeff, coeff_zero_eq_constantCoeff_apply, Cx.rootDisplacement_mem_and_taylorMoved_eval_eq_zero.2.2.2.2.2.1]
  have ht := Cx.scale_ne_zero; have hD := Cx.map_derivative_eval_ne_zero
  have h0 : Finsupp.degree (0 : σ →₀ ℕ) = 0 := map_zero _
  simp only [h0, pow_zero, one_mul, pow_one]
  generalize i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) = T at ht ⊢
  generalize i (Polynomial.eval θ (Polynomial.derivative g)) = D at hD ⊢
  field_simp

theorem isMulOfMem_coeff_displacementEquationCoeff_one (d : σ →₀ ℕ) (hd : d ≠ 0) :
    IsMulOfMem (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N})) (v / i h ^ N)
      (coeff d (displacementEquationCoeff i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
        (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) * i (Polynomial.eval θ (Polynomial.derivative g)))
        (i (Polynomial.eval θ (Polynomial.derivative g))) (taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g) 1)) := by
  rw [coeff_displacementEquationCoeff]
  obtain ⟨b, hb, hbe⟩ := (Cx.rootDisplacement_mem_and_taylorMoved_eval_eq_zero.2.2.2.1 1).2 d hd
  rw [hbe]
  have hdeg : Finsupp.degree d ≠ 0 := by rwa [Ne, Finsupp.degree_eq_zero_iff]
  obtain ⟨n, hn⟩ : ∃ n, Finsupp.degree d = n + 1 := ⟨Finsupp.degree d - 1, by omega⟩
  refine ⟨i (h ^ (N - 2) * h' ^ 2) * (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) ^ n *
    i (Polynomial.eval θ (Polynomial.derivative g)) * i b, Subalgebra.mul_mem _ (Subalgebra.mul_mem _
    (Subalgebra.mul_mem _ Cx.map_pow_mul_sq_mem (Subalgebra.pow_mem _ Cx.scale_mem _)) Cx.map_derivative_eval_mem) (Cx.map_mem_adjoin_of_mem (Cx.adjoin_insert_le_adjoin hb)), ?_⟩
  have ht := Cx.scale_ne_zero; have hD := Cx.map_derivative_eval_ne_zero
  rw [map_mul (i : K →ₐ[k] K') (Polynomial.eval θ (Polynomial.derivative g) ^ 2) b, map_pow i, hn]
  generalize i (Polynomial.eval θ (Polynomial.derivative g)) = D at hD ⊢
  generalize i (h ^ (N - 2) * h' ^ 2) = τ at ht ⊢
  generalize v / i h ^ N = u at ht ⊢
  have hτ : τ ≠ 0 := left_ne_zero_of_mul ht
  have hu : u ≠ 0 := right_ne_zero_of_mul ht
  field_simp
  ring

theorem coeff_displacementEquationCoeff_one_mem (d : σ →₀ ℕ) : coeff d (displacementEquationCoeff i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
      (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) * i (Polynomial.eval θ (Polynomial.derivative g)))
      (i (Polynomial.eval θ (Polynomial.derivative g))) (taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g) 1) ∈
    Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N}) := by
  by_cases hd : d = 0
  · subst hd; rw [coeff_zero_eq_constantCoeff_apply, Cx.constantCoeff_displacementEquationCoeff_one]; exact Subalgebra.one_mem _
  · exact mem_of_isMulOfMem Cx.div_pow_mem_adjoin (Cx.isMulOfMem_coeff_displacementEquationCoeff_one d hd)

theorem isMulOfMem_coeff_displacementEquationCoeff_of_two_le (j : ℕ) (hj : 2 ≤ j) (d : σ →₀ ℕ) :
    IsMulOfMem (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N})) (v / i h ^ N)
      (coeff d (displacementEquationCoeff i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
        (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) * i (Polynomial.eval θ (Polynomial.derivative g)))
        (i (Polynomial.eval θ (Polynomial.derivative g))) (taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g) j)) := by
  rw [coeff_displacementEquationCoeff]
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 2 := ⟨j - 2, by omega⟩
  refine ⟨i (h ^ (N - 2) * h' ^ 2) * (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) ^ n *
    i (Polynomial.eval θ (Polynomial.derivative g)) ^ n *
    ((i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) ^ Finsupp.degree d *
    i (coeff d ((taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g).coeff (n + 2)))), ?_, ?_⟩
  · exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ Cx.map_pow_mul_sq_mem (Subalgebra.pow_mem _ Cx.scale_mem _))
      (Subalgebra.pow_mem _ Cx.map_derivative_eval_mem _)) (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ Cx.scale_mem _) (Cx.map_coeff_taylorMoved_mem _ _))
  · have ht := Cx.scale_ne_zero; have hD := Cx.map_derivative_eval_ne_zero
    generalize i (coeff d ((taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g).coeff (n + 2))) = c
    generalize i (Polynomial.eval θ (Polynomial.derivative g)) = D at hD ⊢
    generalize i (h ^ (N - 2) * h' ^ 2) = τ at ht ⊢
    generalize v / i h ^ N = u at ht ⊢
    have hτ : τ ≠ 0 := left_ne_zero_of_mul ht
    have hu : u ≠ 0 := right_ne_zero_of_mul ht
    field_simp
    ring

theorem displacementEquationCoeff_mem_mvPowerSeriesCoeffsIn (j : ℕ) : displacementEquationCoeff i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
      (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) * i (Polynomial.eval θ (Polynomial.derivative g)))
      (i (Polynomial.eval θ (Polynomial.derivative g))) (taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g) j ∈
    mvPowerSeriesCoeffsIn (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N})) σ := by
  intro d
  rcases j with _ | _ | j
  · exact Cx.coeff_displacementEquationCoeff_zero_mem d
  · exact Cx.coeff_displacementEquationCoeff_one_mem d
  · exact mem_of_isMulOfMem Cx.div_pow_mem_adjoin (Cx.isMulOfMem_coeff_displacementEquationCoeff_of_two_le (j + 2) (by omega) d)

theorem coeffDenominator_mul_mapRescale_coeff_mem (j : ℕ) : Cx.coeffDenominator * mapRescale i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
      ((taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g).coeff j) ∈
    Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N})) σ := by
  have e : (mapRescale i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))).comp
      (rescaleComp q (Polynomial.eval θ (Polynomial.derivative g) ^ 2) : K →+* MvPowerSeries σ K) =
      ((ψ.comp i : K →ₐ[k] MvPowerSeries σ K') : K →+* MvPowerSeries σ K') :=
    RingHom.ext fun f => (Cx.map_eq_mapRescale_rescaleComp f).symm
  have h1 : ((taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g).map
      (mapRescale i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)))) =
      Polynomial.taylor (C (i θ)) (g.map ((ψ.comp i : K →ₐ[k] MvPowerSeries σ K') : K →+* MvPowerSeries σ K')) := by
    rw [taylorMoved, Polynomial.map_taylor, Polynomial.map_map, e, mapRescale_C]
  rw [← Polynomial.coeff_map, h1, Polynomial.taylor_coeff, ← Polynomial.eval_C_mul]
  apply eval_mem_of_coeff_mem _ _ _ (C_mem_polynomialSubalgebra (Cx.map_mem_adjoin_of_mem Cx.hθA))
  intro n
  rw [Polynomial.coeff_C_mul, Polynomial.hasseDeriv_coeff, Polynomial.coeff_map, mul_left_comm]
  exact Subalgebra.mul_mem _ (by exact_mod_cast Subalgebra.natCast_mem _ _) (Cx.coeffDenominator_mul_map_coeff_mem _)

noncomputable def clearedCoeff (j : ℕ) : MvPowerSeries σ K' := Cx.coeffDenominator * displacementEquationCoeff i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
      (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) * i (Polynomial.eval θ (Polynomial.derivative g)))
      (i (Polynomial.eval θ (Polynomial.derivative g))) (taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g) j

theorem clearedCoeff_mem_mvPowerSeriesCoeffsIn (j : ℕ) : Cx.clearedCoeff j ∈
    mvPowerSeriesCoeffsIn (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N})) σ :=
  Subalgebra.mul_mem _ (polynomialSubalgebra_le_mvPowerSeriesCoeffsIn _ Cx.coeffDenominator_mem) (Cx.displacementEquationCoeff_mem_mvPowerSeriesCoeffsIn j)

theorem clearedCoeff_mem_polynomialSubalgebra (j : ℕ) : Cx.clearedCoeff j ∈
    Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N})) σ := by
  apply mem_polynomialSubalgebra_of_coeff_mem _ (Cx.clearedCoeff_mem_mvPowerSeriesCoeffsIn j)
  rw [clearedCoeff, displacementEquationCoeff, mul_left_comm]
  exact Subalgebra.mul_mem _ ⟨MvPolynomial.C _, MvPolynomial.coe_C _⟩ (polynomialSubalgebra_le_polynomials _ (Cx.coeffDenominator_mul_mapRescale_coeff_mem j))

theorem sum_clearedCoeff_mul_scaledDisplacement_pow_eq_zero : ∑ j ∈ Finset.range ((taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g).natDegree + 1),
    Cx.clearedCoeff j * scaledDisplacement i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
      (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g))) ^ j = 0 := by
  have e : ∀ j ∈ Finset.range ((taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g).natDegree + 1),
      Cx.clearedCoeff j * scaledDisplacement i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
        (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g))) ^ j =
      Cx.coeffDenominator * (displacementEquationCoeff i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
        (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) * i (Polynomial.eval θ (Polynomial.derivative g)))
        (i (Polynomial.eval θ (Polynomial.derivative g))) (taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g) j *
        scaledDisplacement i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
          (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g))) ^ j) := fun j _ => mul_assoc _ _ _
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Cx.sum_displacementEquationCoeff_mul_scaledDisplacement_pow_eq_zero, mul_zero]

theorem constantCoeff_clearedCoeff_zero : constantCoeff (Cx.clearedCoeff 0) = 0 := by rw [clearedCoeff, map_mul, Cx.constantCoeff_displacementEquationCoeff_zero, mul_zero]

theorem constantCoeff_clearedCoeff_one : constantCoeff (Cx.clearedCoeff 1) = 1 := by rw [clearedCoeff, map_mul, Cx.constantCoeff_coeffDenominator, Cx.constantCoeff_displacementEquationCoeff_one, one_mul]

theorem isMulOfMem_coeff_clearedCoeff_of_two_le (j : ℕ) (hj : 2 ≤ j) (d : σ →₀ ℕ) :
    IsMulOfMem (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N})) (v / i h ^ N)
      (coeff d (Cx.clearedCoeff j)) := by
  rw [clearedCoeff, mul_comm]
  exact isMulOfMem_coeff_mul_of_mem_mvPowerSeriesCoeffsIn (Cx.isMulOfMem_coeff_displacementEquationCoeff_of_two_le j hj) (polynomialSubalgebra_le_mvPowerSeriesCoeffsIn _ Cx.coeffDenominator_mem) d

end RescaledExtensionHypotheses

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ScaledBallCarried
