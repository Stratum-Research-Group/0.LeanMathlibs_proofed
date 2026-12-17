import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RescaledExtensionHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ScaledBallCarried
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ : Type}

noncomputable def mapRescale (i : K →ₐ[k] K') (t : K') : MvPowerSeries σ K →+* MvPowerSeries σ K' :=
  (rescale (fun _ => t)).comp (MvPowerSeries.map (i : K →+* K'))

theorem coeff_mapRescale (i : K →ₐ[k] K') (t : K') (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff d (mapRescale i t F) = t ^ Finsupp.degree d * i (coeff d F) := by
  rw [mapRescale, RingHom.comp_apply, coeff_rescale_const, MvPowerSeries.coeff_map]; rfl

theorem mapRescale_C (i : K →ₐ[k] K') (t : K') (a : K) : mapRescale i t (C a : MvPowerSeries σ K) = C (i a) := by
  rw [mapRescale, RingHom.comp_apply, MvPowerSeries.map_C, rescale_C]; rfl

theorem mapRescale_X (i : K →ₐ[k] K') (t : K') (j : σ) : mapRescale i t (X j : MvPowerSeries σ K) = C t * X j := by
  rw [mapRescale, RingHom.comp_apply, MvPowerSeries.map_X, rescale_X]

noncomputable def scaledDisplacement (i : K →ₐ[k] K') (t : K') (Z : MvPowerSeries σ K) : MvPowerSeries σ K' :=
  fun d => t ^ (Finsupp.degree d - 1) * i (coeff d Z)

theorem coeff_scaledDisplacement (i : K →ₐ[k] K') (t : K') (Z : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff d (scaledDisplacement i t Z) = t ^ (Finsupp.degree d - 1) * i (coeff d Z) := rfl

theorem mapRescale_eq_C_mul_scaledDisplacement (i : K →ₐ[k] K') (t : K') (Z : MvPowerSeries σ K) (hZ : constantCoeff Z = 0) :
    mapRescale i t Z = C t * scaledDisplacement i t Z := by
  ext d
  rw [coeff_mapRescale, coeff_C_mul, coeff_scaledDisplacement]
  by_cases hd : d = 0
  · subst hd; rw [coeff_zero_eq_constantCoeff_apply, hZ]; simp
  · have : Finsupp.degree d ≠ 0 := by rwa [Ne, Finsupp.degree_eq_zero_iff]
    rw [← mul_assoc, ← pow_succ']; congr 2; omega

theorem scaledDisplacement_mem_mvPowerSeriesCoeffsIn (i : K →ₐ[k] K') {t : K'} {M : Subalgebra vk.integer K} {S : Subalgebra vk.integer K'} (hMS : M.map (i.restrictScalars vk.integer) ≤ S)
    (ht : t ∈ S) {Z : MvPowerSeries σ K} (hZ : Z ∈ mvPowerSeriesCoeffsIn M σ) : scaledDisplacement i t Z ∈ mvPowerSeriesCoeffsIn S σ := fun d => by
  rw [coeff_scaledDisplacement]; exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ ht _) (hMS ⟨_, hZ d, rfl⟩)

theorem constantCoeff_scaledDisplacement (i : K →ₐ[k] K') (t : K') (Z : MvPowerSeries σ K) (hZ : constantCoeff Z = 0) :
    constantCoeff (scaledDisplacement i t Z) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_scaledDisplacement, coeff_zero_eq_constantCoeff_apply, hZ]
  simp

namespace RescaledExtensionHypotheses
variable {q : PowerSeriesHom vk K σ} {Sg : Set K} {θ : K} {g : Polynomial K} {h h' : K} {s : Finset K}
  {m N : ℕ} {i : K →ₐ[k] K'} {v : K'} {ψ : PowerSeriesHom vk K' σ} (Cx : RescaledExtensionHypotheses q Sg θ g h h' s m N i v ψ)
include Cx

theorem derivative_eval_mem_adjoin_insert : Polynomial.eval θ (Polynomial.derivative g) ∈ Algebra.adjoin vk.integer (insert θ Sg) := by
  have hθB : θ ∈ Algebra.adjoin vk.integer (insert θ Sg) := Algebra.subset_adjoin (Set.mem_insert _ _)
  apply eval_mem_subalgebra_of_coeff_mem _ _ _ hθB
  intro j
  rw [Polynomial.coeff_derivative]
  have hPB : Algebra.adjoin vk.integer Sg ≤ Algebra.adjoin vk.integer (insert θ Sg) :=
    Algebra.adjoin_mono (Set.subset_insert _ _)
  exact Subalgebra.mul_mem _ (hPB (Cx.D.gP _)) (by exact_mod_cast Subalgebra.natCast_mem _ (j + 1))

theorem cofactor_ne_zero : h' ≠ 0 := by intro h0; apply Cx.D.h0; rw [Cx.D.hh, h0, zero_mul]

theorem map_derivative_eval_mem : i (Polynomial.eval θ (Polynomial.derivative g)) ∈
    Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N}) :=
  Cx.map_mem_adjoin_of_mem (Cx.adjoin_insert_le_adjoin Cx.derivative_eval_mem_adjoin_insert)

theorem scale_mem : i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) ∈
    Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N}) :=
  Subalgebra.mul_mem _ (Cx.map_mem_adjoin_of_mem (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ Cx.h_mem_adjoin _)
    (Subalgebra.pow_mem _ (Cx.adjoin_insert_le_adjoin Cx.D.h'B) _))) Cx.div_pow_mem_adjoin

theorem scale_ne_zero : i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) ≠ 0 := by
  refine mul_ne_zero ?_ Cx.div_pow_ne_zero
  rw [map_ne_zero]
  exact mul_ne_zero (pow_ne_zero _ Cx.D.h0) (pow_ne_zero _ Cx.cofactor_ne_zero)

theorem map_derivative_eval_ne_zero : i (Polynomial.eval θ (Polynomial.derivative g)) ≠ 0 := by
  rw [map_ne_zero]; exact Cx.D.derivative_eval_ne_zero

theorem scale_mul_map_derivative_eval_sq : i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) *
    (i (Polynomial.eval θ (Polynomial.derivative g))) ^ 2 = v := by
  have e : h ^ (N - 2) * h' ^ 2 * Polynomial.eval θ (Polynomial.derivative g) ^ 2 = h ^ N := by
    rw [Cx.D.hh]
    have : N = N - 2 + 2 := by have := Cx.hN; omega
    conv_rhs => rw [this]
    ring
  have : i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) *
      (i (Polynomial.eval θ (Polynomial.derivative g))) ^ 2 =
      i (h ^ (N - 2) * h' ^ 2 * Polynomial.eval θ (Polynomial.derivative g) ^ 2) * (v / i h ^ N) := by
    simp only [map_mul, map_pow]; ring
  rw [this, e, map_pow, mul_div_cancel₀ _ (pow_ne_zero _ Cx.map_h_ne_zero)]

theorem map_eq_mapRescale_rescaleComp (f : K) : ψ (i f) = mapRescale i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
    (rescaleComp q (Polynomial.eval θ (Polynomial.derivative g) ^ 2) f) := by
  ext d
  rw [coeff_mapRescale, Cx.hψ.2.1, rescaleComp_apply, coeff_rescale_const]
  generalize hn : Finsupp.degree d = n
  generalize hc : coeff d (q f) = c
  have e := Cx.scale_mul_map_derivative_eval_sq
  generalize hT : i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) = T at e ⊢
  generalize hD : Polynomial.eval θ (Polynomial.derivative g) = D at e ⊢
  rw [map_mul, map_pow, map_pow, ← e, ← mul_assoc, mul_pow, ← pow_mul]

end RescaledExtensionHypotheses

noncomputable def rootDisplacement (q : PowerSeriesHom vk K σ) (θ δ : K) : MvPowerSeries σ K := C δ⁻¹ * (rescaleComp q (δ ^ 2) θ - C θ)

noncomputable def taylorMoved (q : PowerSeriesHom vk K σ) (θ δ : K) (g : Polynomial K) : Polynomial (MvPowerSeries σ K) :=
  Polynomial.taylor (C θ) (g.map (rescaleComp q (δ ^ 2) : K →+* MvPowerSeries σ K))

noncomputable def displacementEquationCoeff (i : K →ₐ[k] K') (t w δ' : K') (T : Polynomial (MvPowerSeries σ K)) (j : ℕ) :
    MvPowerSeries σ K' := C (w ^ j * (w * δ')⁻¹) * mapRescale i t (T.coeff j)

namespace RescaledExtensionHypotheses
variable {q : PowerSeriesHom vk K σ} {Sg : Set K} {θ : K} {g : Polynomial K} {h h' : K} {s : Finset K}
  {m N : ℕ} {i : K →ₐ[k] K'} {v : K'} {ψ : PowerSeriesHom vk K' σ} (Cx : RescaledExtensionHypotheses q Sg θ g h h' s m N i v ψ)
include Cx

theorem rootDisplacement_mem_and_taylorMoved_eval_eq_zero :
    rootDisplacement q θ ((Polynomial.derivative g).eval θ) ∈ mvPowerSeriesCoeffsIn (Algebra.adjoin vk.integer (insert θ Sg)) σ ∧
    constantCoeff (rootDisplacement q θ ((Polynomial.derivative g).eval θ)) = 0 ∧
    rescaleComp q ((Polynomial.derivative g).eval θ ^ 2) θ =
      C θ + C ((Polynomial.derivative g).eval θ) * rootDisplacement q θ ((Polynomial.derivative g).eval θ) ∧
    (∀ j, (taylorMoved q θ ((Polynomial.derivative g).eval θ) g).coeff j ∈
      mvPowerSeriesNonconstCoeffsMul (Algebra.adjoin vk.integer (insert θ Sg)) ((Polynomial.derivative g).eval θ ^ 2) σ) ∧
    constantCoeff ((taylorMoved q θ ((Polynomial.derivative g).eval θ) g).coeff 0) = 0 ∧
    constantCoeff ((taylorMoved q θ ((Polynomial.derivative g).eval θ) g).coeff 1) = (Polynomial.derivative g).eval θ ∧
    (taylorMoved q θ ((Polynomial.derivative g).eval θ) g).eval
      (C ((Polynomial.derivative g).eval θ) * rootDisplacement q θ ((Polynomial.derivative g).eval θ)) = 0 := by
  have hθB : θ ∈ Algebra.adjoin vk.integer (insert θ Sg) := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hxB : ∀ f ∈ Sg, f ∈ Algebra.adjoin vk.integer (insert θ Sg) :=
    fun f hf => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hf)
  obtain ⟨Z, hZ, hZ0, hE, hT, hT0, hT1, hTev⟩ :=
    exists_rescaleComp_root_eq_add_C_derivative_mul q Cx.hq Sg Cx.hT _ θ hθB hxB g Cx.D.gP Cx.D.gθ Cx.D.derivative_eval_ne_zero
  have hZZ : rootDisplacement q θ ((Polynomial.derivative g).eval θ) = Z := by
    rw [rootDisplacement, hE, add_sub_cancel_left, ← mul_assoc, ← map_mul, inv_mul_cancel₀ Cx.D.derivative_eval_ne_zero, map_one, one_mul]
  rw [hZZ]
  exact ⟨hZ, hZ0, hE, hT, hT0, hT1, hTev⟩

end RescaledExtensionHypotheses

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ScaledBallCarried
