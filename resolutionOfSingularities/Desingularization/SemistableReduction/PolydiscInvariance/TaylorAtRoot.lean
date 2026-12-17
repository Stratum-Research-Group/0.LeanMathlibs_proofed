import Desingularization.SemistableReduction.PolydiscInvariance.SimpleRootRescaling
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ScaledBallCarried
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ : Type}

noncomputable def mapRescale (i : K →ₐ[k] K') (t : K') : MvPowerSeries σ K →+* MvPowerSeries σ K' :=
  (rescale (fun _ => t)).comp (MvPowerSeries.map (i : K →+* K'))

theorem coeff_mapRescale (i : K →ₐ[k] K') (t : K') (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff d (mapRescale i t F) = t ^ Finsupp.degree d * i (coeff d F) := by
  rw [mapRescale, RingHom.comp_apply, coeff_rescale_const, MvPowerSeries.coeff_map]; rfl

theorem mapRescale_C (i : K →ₐ[k] K') (t : K') (a : K) : mapRescale i t (C a : MvPowerSeries σ K) = C (i a) := by
  rw [mapRescale, RingHom.comp_apply, MvPowerSeries.map_C, rescale_const_C]; rfl

theorem mapRescale_X (i : K →ₐ[k] K') (t : K') (j : σ) : mapRescale i t (X j : MvPowerSeries σ K) = C t * X j := by
  rw [mapRescale, RingHom.comp_apply, MvPowerSeries.map_X, rescale_const_X]

noncomputable def scaledCoeffs (i : K →ₐ[k] K') (t : K') (Z : MvPowerSeries σ K) : MvPowerSeries σ K' :=
  fun d => t ^ (Finsupp.degree d - 1) * i (coeff d Z)

theorem coeff_scaledCoeffs (i : K →ₐ[k] K') (t : K') (Z : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff d (scaledCoeffs i t Z) = t ^ (Finsupp.degree d - 1) * i (coeff d Z) := rfl

theorem mapRescale_eq_C_mul_scaledCoeffs (i : K →ₐ[k] K') (t : K') (Z : MvPowerSeries σ K) (hZ : constantCoeff Z = 0) :
    mapRescale i t Z = C t * scaledCoeffs i t Z := by
  ext d
  rw [coeff_mapRescale, coeff_C_mul, coeff_scaledCoeffs]
  by_cases hd : d = 0
  · subst hd; rw [coeff_zero_eq_constantCoeff_apply, hZ]; simp
  · have : Finsupp.degree d ≠ 0 := by rwa [Ne, Finsupp.degree_eq_zero_iff]
    rw [← mul_assoc, ← pow_succ']; congr 2; omega

theorem scaledCoeffs_mem_mvPowerSeriesCoeffIn (i : K →ₐ[k] K') {t : K'} {M : Subalgebra k K} {S : Subalgebra k K'} (hMS : M.map i ≤ S)
    (ht : t ∈ S) {Z : MvPowerSeries σ K} (hZ : Z ∈ mvPowerSeriesCoeffIn M σ) : scaledCoeffs i t Z ∈ mvPowerSeriesCoeffIn S σ := fun d => by
  rw [coeff_scaledCoeffs]; exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ ht _) (hMS ⟨_, hZ d, rfl⟩)

theorem constantCoeff_scaledCoeffs (i : K →ₐ[k] K') (t : K') (Z : MvPowerSeries σ K) (hZ : constantCoeff Z = 0) :
    constantCoeff (scaledCoeffs i t Z) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_scaledCoeffs, coeff_zero_eq_constantCoeff_apply, hZ]
  simp

namespace SimpleRootRescaleData
variable {q : SeriesAlgHom k K σ} {x : σ → K} {ε : σ → Bool} {θ : K} {g : Polynomial K} {h h' : K} {s : Finset K}
  {m N : ℕ} {i : K →ₐ[k] K'} {v : K'} {ψ : SeriesAlgHom k K' σ} (Cx : SimpleRootRescaleData q x ε θ g h h' s m N i v ψ)
include Cx

theorem derivative_eval_mem : Polynomial.eval θ (Polynomial.derivative g) ∈ Algebra.adjoin k (insert θ (Set.range x)) := by
  have hθB : θ ∈ Algebra.adjoin k (insert θ (Set.range x)) := Algebra.subset_adjoin (Set.mem_insert _ _)
  apply eval_mem_subalgebra_of_coeff_mem _ _ _ hθB
  intro j
  rw [Polynomial.coeff_derivative]
  have hPB : Algebra.adjoin k (Set.range x) ≤ Algebra.adjoin k (insert θ (Set.range x)) :=
    Algebra.adjoin_mono (Set.subset_insert _ _)
  exact Subalgebra.mul_mem _ (hPB (Cx.D.gP _)) (by exact_mod_cast Subalgebra.natCast_mem _ (j + 1))

theorem cofactor_ne_zero : h' ≠ 0 := by intro h0; apply Cx.D.h0; rw [Cx.D.hh, h0, zero_mul]

theorem map_derivative_eval_mem : i (Polynomial.eval θ (Polynomial.derivative g)) ∈
    Algebra.adjoin k (i '' (Algebra.adjoin k (s : Set K) : Set K) ∪ {v / i h ^ N}) :=
  Cx.map_mem_adjoin (Cx.adjoin_root_le_adjoin Cx.derivative_eval_mem)

theorem scale_mem : i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) ∈
    Algebra.adjoin k (i '' (Algebra.adjoin k (s : Set K) : Set K) ∪ {v / i h ^ N}) :=
  Subalgebra.mul_mem _ (Cx.map_mem_adjoin (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ Cx.mem_adjoin_finset _)
    (Subalgebra.pow_mem _ (Cx.adjoin_root_le_adjoin Cx.D.h'B) _))) Cx.div_pow_mem_adjoin

theorem scale_ne_zero : i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) ≠ 0 := by
  refine mul_ne_zero ?_ Cx.div_pow_ne_zero
  rw [_root_.map_ne_zero]
  exact mul_ne_zero (pow_ne_zero _ Cx.D.h0) (pow_ne_zero _ Cx.cofactor_ne_zero)

theorem map_derivative_eval_ne_zero : i (Polynomial.eval θ (Polynomial.derivative g)) ≠ 0 := by
  rw [_root_.map_ne_zero]; exact Cx.D.derivative_eval_ne_zero

theorem scale_mul_map_derivative_eval_sq : i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) *
    (i (Polynomial.eval θ (Polynomial.derivative g))) ^ 2 = v := by
  have e : h ^ (N - 2) * h' ^ 2 * (Polynomial.eval θ (Polynomial.derivative g)) ^ 2 = h ^ N := by
    rw [Cx.D.hh]
    have : N = N - 2 + 2 := by have := Cx.hN; omega
    conv_rhs => rw [this]
    ring
  have : i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) *
      (i (Polynomial.eval θ (Polynomial.derivative g))) ^ 2 =
      i (h ^ (N - 2) * h' ^ 2 * (Polynomial.eval θ (Polynomial.derivative g)) ^ 2) * (v / i h ^ N) := by
    simp only [map_mul, map_pow]; ring
  rw [this, e, map_pow, mul_div_cancel₀ _ (pow_ne_zero _ Cx.map_ne_zero)]

theorem map_eq_mapRescale_compRescale (f : K) : ψ (i f) = mapRescale i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
    (compRescale q ((Polynomial.eval θ (Polynomial.derivative g)) ^ 2) f) := by
  ext d
  rw [coeff_mapRescale, Cx.hψ.2.1, compRescale_apply, coeff_rescale_const]
  generalize hn : Finsupp.degree d = n
  generalize hc : coeff d (q f) = c
  have e := Cx.scale_mul_map_derivative_eval_sq
  generalize hT : i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) = T at e ⊢
  generalize hD : Polynomial.eval θ (Polynomial.derivative g) = D at e ⊢
  rw [map_mul, map_pow, map_pow, ← e, ← mul_assoc, mul_pow, ← pow_mul]

end SimpleRootRescaleData

noncomputable def rootDisplacement (q : SeriesAlgHom k K σ) (θ δ : K) : MvPowerSeries σ K := C δ⁻¹ * (compRescale q (δ ^ 2) θ - C θ)

noncomputable def taylorAtRoot (q : SeriesAlgHom k K σ) (θ δ : K) (g : Polynomial K) : Polynomial (MvPowerSeries σ K) :=
  Polynomial.taylor (C θ) (g.map (compRescale q (δ ^ 2) : K →+* MvPowerSeries σ K))

noncomputable def equationCoeff (i : K →ₐ[k] K') (t w δ' : K') (T : Polynomial (MvPowerSeries σ K)) (j : ℕ) :
    MvPowerSeries σ K' := C (w ^ j * (w * δ')⁻¹) * mapRescale i t (T.coeff j)

namespace SimpleRootRescaleData
variable {q : SeriesAlgHom k K σ} {x : σ → K} {ε : σ → Bool} {θ : K} {g : Polynomial K} {h h' : K} {s : Finset K}
  {m N : ℕ} {i : K →ₐ[k] K'} {v : K'} {ψ : SeriesAlgHom k K' σ} (Cx : SimpleRootRescaleData q x ε θ g h h' s m N i v ψ)
include Cx

theorem rootDisplacement_spec :
    rootDisplacement q θ ((Polynomial.derivative g).eval θ) ∈ mvPowerSeriesCoeffIn (Algebra.adjoin k (insert θ (Set.range x))) σ ∧
    constantCoeff (rootDisplacement q θ ((Polynomial.derivative g).eval θ)) = 0 ∧
    compRescale q ((Polynomial.derivative g).eval θ ^ 2) θ =
      C θ + C ((Polynomial.derivative g).eval θ) * rootDisplacement q θ ((Polynomial.derivative g).eval θ) ∧
    (∀ j, (taylorAtRoot q θ ((Polynomial.derivative g).eval θ) g).coeff j ∈
      nonconstCoeffMulSubalgebra (Algebra.adjoin k (insert θ (Set.range x))) ((Polynomial.derivative g).eval θ ^ 2) σ) ∧
    constantCoeff ((taylorAtRoot q θ ((Polynomial.derivative g).eval θ) g).coeff 0) = 0 ∧
    constantCoeff ((taylorAtRoot q θ ((Polynomial.derivative g).eval θ) g).coeff 1) = (Polynomial.derivative g).eval θ ∧
    (taylorAtRoot q θ ((Polynomial.derivative g).eval θ) g).eval
      (C ((Polynomial.derivative g).eval θ) * rootDisplacement q θ ((Polynomial.derivative g).eval θ)) = 0 := by
  have hθB : θ ∈ Algebra.adjoin k (insert θ (Set.range x)) := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hxB : ∀ j, x j ∈ Algebra.adjoin k (insert θ (Set.range x)) :=
    fun j => Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  obtain ⟨Z, hZ, hZ0, hE, hT, hT0, hT1, hTev⟩ :=
    exists_compRescale_root_eq_add_derivative_mul q Cx.hq x ε Cx.hT _ θ hθB hxB g Cx.D.gP Cx.D.gθ Cx.D.derivative_eval_ne_zero
  have hZZ : rootDisplacement q θ ((Polynomial.derivative g).eval θ) = Z := by
    rw [rootDisplacement, hE, add_sub_cancel_left, ← mul_assoc, ← map_mul, inv_mul_cancel₀ Cx.D.derivative_eval_ne_zero, map_one, one_mul]
  rw [hZZ]
  exact ⟨hZ, hZ0, hE, hT, hT0, hT1, hTev⟩

end SimpleRootRescaleData

end Desingularization.SemistableReduction.CubeTranslations.ScaledBallCarried
