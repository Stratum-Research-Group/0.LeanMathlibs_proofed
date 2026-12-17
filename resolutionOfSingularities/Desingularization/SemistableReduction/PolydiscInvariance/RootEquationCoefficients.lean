import Desingularization.SemistableReduction.PolydiscInvariance.TaylorAtRoot
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ScaledBallCarried
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ : Type}

namespace SimpleRootRescaleData
variable {q : SeriesAlgHom k K σ} {x : σ → K} {ε : σ → Bool} {θ : K} {g : Polynomial K} {h h' : K} {s : Finset K}
  {m N : ℕ} {i : K →ₐ[k] K'} {v : K'} {ψ : SeriesAlgHom k K' σ} (Cx : SimpleRootRescaleData q x ε θ g h h' s m N i v ψ)
include Cx

theorem map_root_eq_C_add_C_mul_scaledCoeffs : ψ (i θ) = C (i θ) + C ((i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) *
    i (Polynomial.eval θ (Polynomial.derivative g))) *
    scaledCoeffs i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g))) := by
  obtain ⟨-, hZ0, hE, -⟩ := Cx.rootDisplacement_spec
  rw [Cx.map_eq_mapRescale_compRescale, hE, map_add (mapRescale i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))),
    map_mul (mapRescale i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))), mapRescale_C, mapRescale_C, mapRescale_eq_C_mul_scaledCoeffs _ _ _ hZ0, ← mul_assoc,
    ← map_mul (C : K' →+* MvPowerSeries σ K'), mul_comm (i (Polynomial.eval θ (Polynomial.derivative g)))]

theorem exists_map_eq_C_add_C_mul (j : σ) : ∃ E ∈ polynomialSubalgebra (Algebra.adjoin k (i '' (Algebra.adjoin k (s : Set K) : Set K) ∪ {v / i h ^ N})) σ,
    ψ (i (x j)) = C (i (x j)) + C ((i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) *
      i (Polynomial.eval θ (Polynomial.derivative g))) * E := by
  have hq1 : compRescale q ((Polynomial.eval θ (Polynomial.derivative g)) ^ 2) (x j) = if ε j then
      C (x j) * (1 + C ((Polynomial.eval θ (Polynomial.derivative g)) ^ 2) * X j) else
      C (x j) + C ((Polynomial.eval θ (Polynomial.derivative g)) ^ 2) * X j := by
    rw [compRescale_apply, Cx.hT j]
    split_ifs
    · rw [map_mul, map_add, map_one, map_mul, rescale_const_C, rescale_const_C, rescale_const_X, map_one, one_mul]
    · rw [map_add, map_mul, rescale_const_C, rescale_const_C, rescale_const_X, map_one, one_mul]
  have hw : C (i ((Polynomial.eval θ (Polynomial.derivative g)) ^ 2)) *
      (C (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) * X j) =
      C ((i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) * i (Polynomial.eval θ (Polynomial.derivative g))) *
      (C (i (Polynomial.eval θ (Polynomial.derivative g))) * X j : MvPowerSeries σ K') := by
    rw [← mul_assoc, ← mul_assoc, ← map_mul (C : K' →+* MvPowerSeries σ K'),
      ← map_mul (C : K' →+* MvPowerSeries σ K'), map_pow i]; congr 2; ring
  have hδX : (C (i (Polynomial.eval θ (Polynomial.derivative g))) * X j : MvPowerSeries σ K') ∈
      polynomialSubalgebra (Algebra.adjoin k (i '' (Algebra.adjoin k (s : Set K) : Set K) ∪ {v / i h ^ N})) σ :=
    Subalgebra.mul_mem _ (C_mem_polynomialSubalgebra Cx.map_derivative_eval_mem) (X_mem_polynomialSubalgebra _ j)
  rw [Cx.map_eq_mapRescale_compRescale, hq1]
  split_ifs
  · refine ⟨C (i (x j)) * (C (i (Polynomial.eval θ (Polynomial.derivative g))) * X j),
      Subalgebra.mul_mem _ (C_mem_polynomialSubalgebra (Cx.map_mem_adjoin (Cx.hxA j))) hδX, ?_⟩
    rw [map_mul (mapRescale i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))),
      map_add (mapRescale i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))), map_one,
      map_mul (mapRescale i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))), mapRescale_C, mapRescale_C, mapRescale_X, hw]; ring
  · refine ⟨C (i (Polynomial.eval θ (Polynomial.derivative g))) * X j, hδX, ?_⟩
    rw [map_add (mapRescale i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))),
      map_mul (mapRescale i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))), mapRescale_C, mapRescale_C, mapRescale_X, hw]

theorem sum_equationCoeff_mul_scaledCoeffs_pow_eq_zero : ∑ j ∈ Finset.range ((taylorAtRoot q θ (Polynomial.eval θ (Polynomial.derivative g)) g).natDegree + 1),
    equationCoeff i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
      ((i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) * i (Polynomial.eval θ (Polynomial.derivative g)))
      (i (Polynomial.eval θ (Polynomial.derivative g)))
      (taylorAtRoot q θ (Polynomial.eval θ (Polynomial.derivative g)) g) j *
    scaledCoeffs i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g))) ^ j
    = 0 := by
  obtain ⟨-, hZ0, -, -, -, -, hTev⟩ := Cx.rootDisplacement_spec
  have h1 : ((taylorAtRoot q θ (Polynomial.eval θ (Polynomial.derivative g)) g).map
      (mapRescale i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)))).eval
      (mapRescale i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
        (C (Polynomial.eval θ (Polynomial.derivative g)) *
          rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g)))) = 0 := by
    rw [Polynomial.eval_map, Polynomial.eval₂_hom, hTev, map_zero]
  rw [map_mul (mapRescale i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))), mapRescale_C, mapRescale_eq_C_mul_scaledCoeffs _ _ _ hZ0, ← mul_assoc,
    ← map_mul (C : K' →+* MvPowerSeries σ K'),
    mul_comm (i (Polynomial.eval θ (Polynomial.derivative g))),
    Polynomial.eval_eq_sum_range'
      (n := (taylorAtRoot q θ (Polynomial.eval θ (Polynomial.derivative g)) g).natDegree + 1)
      (lt_of_le_of_lt (Polynomial.natDegree_map_le) (lt_add_one _))] at h1
  simp only [equationCoeff, Polynomial.coeff_map] at h1 ⊢
  generalize taylorAtRoot q θ (Polynomial.eval θ (Polynomial.derivative g)) g = T at h1 ⊢
  generalize scaledCoeffs i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
    (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g))) = Z at h1 ⊢
  generalize mapRescale i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) = ρ at h1 ⊢
  generalize i (Polynomial.eval θ (Polynomial.derivative g)) = D at h1 ⊢
  generalize (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) * D = w at h1 ⊢
  have h2 : ∑ j ∈ Finset.range (T.natDegree + 1), C (w ^ j * (w * D)⁻¹) * ρ (T.coeff j) * Z ^ j =
      C (w * D)⁻¹ * ∑ j ∈ Finset.range (T.natDegree + 1), ρ (T.coeff j) * (C w * Z) ^ j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, map_pow, mul_pow]; ring
  rw [h2, h1, mul_zero]

end SimpleRootRescaleData

theorem coeff_equationCoeff (i : K →ₐ[k] K') (t w D : K') (T : Polynomial (MvPowerSeries σ K)) (j : ℕ) (d : σ →₀ ℕ) :
    coeff d (equationCoeff i t w D T j) = w ^ j * (w * D)⁻¹ * (t ^ Finsupp.degree d * i (coeff d (T.coeff j))) := by
  rw [equationCoeff, coeff_C_mul, coeff_mapRescale]

namespace SimpleRootRescaleData
variable {q : SeriesAlgHom k K σ} {x : σ → K} {ε : σ → Bool} {θ : K} {g : Polynomial K} {h h' : K} {s : Finset K}
  {m N : ℕ} {i : K →ₐ[k] K'} {v : K'} {ψ : SeriesAlgHom k K' σ} (Cx : SimpleRootRescaleData q x ε θ g h h' s m N i v ψ)
include Cx

theorem map_pow_mul_sq_mem : i (h ^ (N - 2) * h' ^ 2) ∈
    (Algebra.adjoin k (i '' (Algebra.adjoin k (s : Set K) : Set K) ∪ {v / i h ^ N})) :=
  Cx.map_mem_adjoin (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ Cx.mem_adjoin_finset _) (Subalgebra.pow_mem _ (Cx.adjoin_root_le_adjoin Cx.D.h'B) _))

theorem map_coeff_taylorAtRoot_coeff_mem (j : ℕ) (d : σ →₀ ℕ) :
    i (coeff d ((taylorAtRoot q θ (Polynomial.eval θ (Polynomial.derivative g)) g).coeff j)) ∈
    (Algebra.adjoin k (i '' (Algebra.adjoin k (s : Set K) : Set K) ∪ {v / i h ^ N})) :=
  Cx.map_mem_adjoin (Cx.adjoin_root_le_adjoin ((Cx.rootDisplacement_spec.2.2.2.1 j).1 d))

theorem coeff_equationCoeff_zero_mem (d : σ →₀ ℕ) : coeff d (equationCoeff i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
      ((i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) * i (Polynomial.eval θ (Polynomial.derivative g)))
      (i (Polynomial.eval θ (Polynomial.derivative g)))
      (taylorAtRoot q θ (Polynomial.eval θ (Polynomial.derivative g)) g) 0) ∈
    (Algebra.adjoin k (i '' (Algebra.adjoin k (s : Set K) : Set K) ∪ {v / i h ^ N})) := by
  rw [coeff_equationCoeff]
  by_cases hd : d = 0
  · subst hd; rw [coeff_zero_eq_constantCoeff_apply, Cx.rootDisplacement_spec.2.2.2.2.1]; simp
  · obtain ⟨b, hb, hbe⟩ := (Cx.rootDisplacement_spec.2.2.2.1 0).2 d hd
    rw [hbe]
    have hdeg : Finsupp.degree d ≠ 0 := by rwa [Ne, Finsupp.degree_eq_zero_iff]
    have e : ((i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) * i (Polynomial.eval θ (Polynomial.derivative g))) ^ 0 *
        ((i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) * i (Polynomial.eval θ (Polynomial.derivative g)) *
          i (Polynomial.eval θ (Polynomial.derivative g)))⁻¹ *
        ((i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) ^ Finsupp.degree d *
          i ((Polynomial.eval θ (Polynomial.derivative g)) ^ 2 * b)) =
        (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) ^ (Finsupp.degree d - 1) * i b := by
      have ht := Cx.scale_ne_zero; have hD := Cx.map_derivative_eval_ne_zero
      rw [map_mul (i : K →ₐ[k] K') ((Polynomial.eval θ (Polynomial.derivative g)) ^ 2) b,
        map_pow i (Polynomial.eval θ (Polynomial.derivative g))]
      generalize (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) = T at ht ⊢
      generalize i (Polynomial.eval θ (Polynomial.derivative g)) = D at hD ⊢
      obtain ⟨n, hn⟩ : ∃ n, Finsupp.degree d = n + 1 := ⟨Finsupp.degree d - 1, by omega⟩
      rw [hn, Nat.add_sub_cancel]
      field_simp
      ring
    rw [e]; exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ Cx.scale_mem _) (Cx.map_mem_adjoin (Cx.adjoin_root_le_adjoin hb))

theorem constantCoeff_equationCoeff_zero : constantCoeff (equationCoeff i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
      ((i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) * i (Polynomial.eval θ (Polynomial.derivative g)))
      (i (Polynomial.eval θ (Polynomial.derivative g)))
      (taylorAtRoot q θ (Polynomial.eval θ (Polynomial.derivative g)) g) 0) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_equationCoeff, coeff_zero_eq_constantCoeff_apply, Cx.rootDisplacement_spec.2.2.2.2.1]; simp

theorem constantCoeff_equationCoeff_one : constantCoeff (equationCoeff i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
      ((i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) * i (Polynomial.eval θ (Polynomial.derivative g)))
      (i (Polynomial.eval θ (Polynomial.derivative g)))
      (taylorAtRoot q θ (Polynomial.eval θ (Polynomial.derivative g)) g) 1) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_equationCoeff, coeff_zero_eq_constantCoeff_apply, Cx.rootDisplacement_spec.2.2.2.2.2.1]
  have ht := Cx.scale_ne_zero; have hD := Cx.map_derivative_eval_ne_zero
  have h0 : Finsupp.degree (0 : σ →₀ ℕ) = 0 := map_zero _
  simp only [h0, pow_zero, one_mul, pow_one]
  generalize (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) = T at ht ⊢
  generalize i (Polynomial.eval θ (Polynomial.derivative g)) = D at hD ⊢
  field_simp

theorem isMulOfMem_coeff_equationCoeff_one (d : σ →₀ ℕ) (hd : d ≠ 0) :
    IsMulOfMem (Algebra.adjoin k (i '' (Algebra.adjoin k (s : Set K) : Set K) ∪ {v / i h ^ N})) (v / i h ^ N)
      (coeff d (equationCoeff i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
      ((i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) * i (Polynomial.eval θ (Polynomial.derivative g)))
      (i (Polynomial.eval θ (Polynomial.derivative g)))
      (taylorAtRoot q θ (Polynomial.eval θ (Polynomial.derivative g)) g) 1)) := by
  rw [coeff_equationCoeff]
  obtain ⟨b, hb, hbe⟩ := (Cx.rootDisplacement_spec.2.2.2.1 1).2 d hd
  rw [hbe]
  have hdeg : Finsupp.degree d ≠ 0 := by rwa [Ne, Finsupp.degree_eq_zero_iff]
  obtain ⟨n, hn⟩ : ∃ n, Finsupp.degree d = n + 1 := ⟨Finsupp.degree d - 1, by omega⟩
  refine ⟨i (h ^ (N - 2) * h' ^ 2) * (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) ^ n *
      i (Polynomial.eval θ (Polynomial.derivative g)) * i b,
    Subalgebra.mul_mem _ (Subalgebra.mul_mem _
      (Subalgebra.mul_mem _ Cx.map_pow_mul_sq_mem (Subalgebra.pow_mem _ Cx.scale_mem _)) Cx.map_derivative_eval_mem) (Cx.map_mem_adjoin (Cx.adjoin_root_le_adjoin hb)), ?_⟩
  have ht := Cx.scale_ne_zero; have hD := Cx.map_derivative_eval_ne_zero
  rw [map_mul (i : K →ₐ[k] K') ((Polynomial.eval θ (Polynomial.derivative g)) ^ 2) b,
    map_pow i (Polynomial.eval θ (Polynomial.derivative g)), hn]
  generalize i (Polynomial.eval θ (Polynomial.derivative g)) = D at hD ⊢
  generalize i (h ^ (N - 2) * h' ^ 2) = τ at ht ⊢
  generalize v / i h ^ N = u at ht ⊢
  have hτ : τ ≠ 0 := left_ne_zero_of_mul ht
  have hu : u ≠ 0 := right_ne_zero_of_mul ht
  field_simp
  ring

theorem coeff_equationCoeff_one_mem (d : σ →₀ ℕ) : coeff d (equationCoeff i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
      ((i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) * i (Polynomial.eval θ (Polynomial.derivative g)))
      (i (Polynomial.eval θ (Polynomial.derivative g)))
      (taylorAtRoot q θ (Polynomial.eval θ (Polynomial.derivative g)) g) 1) ∈
    (Algebra.adjoin k (i '' (Algebra.adjoin k (s : Set K) : Set K) ∪ {v / i h ^ N})) := by
  by_cases hd : d = 0
  · subst hd; rw [coeff_zero_eq_constantCoeff_apply, Cx.constantCoeff_equationCoeff_one]; exact Subalgebra.one_mem _
  · exact mem_of_isMulOfMem Cx.div_pow_mem_adjoin (Cx.isMulOfMem_coeff_equationCoeff_one d hd)

theorem isMulOfMem_coeff_equationCoeff_of_two_le (j : ℕ) (hj : 2 ≤ j) (d : σ →₀ ℕ) :
    IsMulOfMem (Algebra.adjoin k (i '' (Algebra.adjoin k (s : Set K) : Set K) ∪ {v / i h ^ N})) (v / i h ^ N)
      (coeff d (equationCoeff i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
      ((i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) * i (Polynomial.eval θ (Polynomial.derivative g)))
      (i (Polynomial.eval θ (Polynomial.derivative g)))
      (taylorAtRoot q θ (Polynomial.eval θ (Polynomial.derivative g)) g) j)) := by
  rw [coeff_equationCoeff]
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 2 := ⟨j - 2, by omega⟩
  refine ⟨i (h ^ (N - 2) * h' ^ 2) * (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) ^ n *
    i (Polynomial.eval θ (Polynomial.derivative g)) ^ n *
    ((i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) ^ Finsupp.degree d *
    i (coeff d ((taylorAtRoot q θ (Polynomial.eval θ (Polynomial.derivative g)) g).coeff (n + 2)))), ?_, ?_⟩
  · exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _
      (Subalgebra.mul_mem _ Cx.map_pow_mul_sq_mem (Subalgebra.pow_mem _ Cx.scale_mem _))
      (Subalgebra.pow_mem _ Cx.map_derivative_eval_mem _)) (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ Cx.scale_mem _) (Cx.map_coeff_taylorAtRoot_coeff_mem _ _))
  · have ht := Cx.scale_ne_zero; have hD := Cx.map_derivative_eval_ne_zero
    generalize i (coeff d ((taylorAtRoot q θ (Polynomial.eval θ (Polynomial.derivative g)) g).coeff (n + 2))) = c
    generalize i (Polynomial.eval θ (Polynomial.derivative g)) = D at hD ⊢
    generalize i (h ^ (N - 2) * h' ^ 2) = τ at ht ⊢
    generalize v / i h ^ N = u at ht ⊢
    have hτ : τ ≠ 0 := left_ne_zero_of_mul ht
    have hu : u ≠ 0 := right_ne_zero_of_mul ht
    field_simp
    ring

theorem equationCoeff_mem_mvPowerSeriesCoeffIn (j : ℕ) : equationCoeff i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
      ((i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) * i (Polynomial.eval θ (Polynomial.derivative g)))
      (i (Polynomial.eval θ (Polynomial.derivative g)))
      (taylorAtRoot q θ (Polynomial.eval θ (Polynomial.derivative g)) g) j ∈
    mvPowerSeriesCoeffIn (Algebra.adjoin k (i '' (Algebra.adjoin k (s : Set K) : Set K) ∪ {v / i h ^ N})) σ := by
  intro d
  rcases j with _ | _ | j
  · exact Cx.coeff_equationCoeff_zero_mem d
  · exact Cx.coeff_equationCoeff_one_mem d
  · exact mem_of_isMulOfMem Cx.div_pow_mem_adjoin (Cx.isMulOfMem_coeff_equationCoeff_of_two_le (j + 2) (by omega) d)

theorem adjoin_range_le_comap_polynomialSubalgebra : Algebra.adjoin k (Set.range x) ≤
    (polynomialSubalgebra (Algebra.adjoin k (i '' (Algebra.adjoin k (s : Set K) : Set K) ∪ {v / i h ^ N})) σ).comap
      (ψ.comp i) := by
  apply Algebra.adjoin_le
  rintro _ ⟨j, rfl⟩
  obtain ⟨E, hE, hψE⟩ := Cx.exists_map_eq_C_add_C_mul j
  refine (Subalgebra.mem_comap _ _ _).2 ?_
  rw [AlgHom.comp_apply, hψE]
  exact Subalgebra.add_mem _ (C_mem_polynomialSubalgebra (Cx.map_mem_adjoin (Cx.hxA j)))
    (Subalgebra.mul_mem _ (C_mem_polynomialSubalgebra (Subalgebra.mul_mem _ Cx.scale_mem Cx.map_derivative_eval_mem)) hE)

theorem mapRescale_taylorAtRoot_coeff_mem_polynomialSubalgebra (j : ℕ) : mapRescale i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
    ((taylorAtRoot q θ (Polynomial.eval θ (Polynomial.derivative g)) g).coeff j) ∈
    polynomialSubalgebra (Algebra.adjoin k (i '' (Algebra.adjoin k (s : Set K) : Set K) ∪ {v / i h ^ N})) σ := by
  have e : (mapRescale i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))).comp
      (compRescale q ((Polynomial.eval θ (Polynomial.derivative g)) ^ 2) : K →+* MvPowerSeries σ K) =
      ((ψ.comp i : K →ₐ[k] MvPowerSeries σ K') : K →+* MvPowerSeries σ K') :=
    RingHom.ext fun f => (Cx.map_eq_mapRescale_compRescale f).symm
  have h1 : ((taylorAtRoot q θ (Polynomial.eval θ (Polynomial.derivative g)) g).map
      (mapRescale i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)))) =
      Polynomial.taylor (C (i θ))
        (g.map ((ψ.comp i : K →ₐ[k] MvPowerSeries σ K') : K →+* MvPowerSeries σ K')) := by
    rw [taylorAtRoot, Polynomial.map_taylor, Polynomial.map_map, e, mapRescale_C]
  rw [← Polynomial.coeff_map, h1, Polynomial.taylor_coeff]
  apply eval_mem_of_coeff_mem _ _ _ (C_mem_polynomialSubalgebra (Cx.map_mem_adjoin Cx.hθA))
  intro n
  rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_map]
  exact Subalgebra.mul_mem _ (by exact_mod_cast Subalgebra.natCast_mem _ _) (Cx.adjoin_range_le_comap_polynomialSubalgebra (Cx.D.gP _))

theorem equationCoeff_mem_polynomialSubalgebra (j : ℕ) : equationCoeff i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
      ((i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) * i (Polynomial.eval θ (Polynomial.derivative g)))
      (i (Polynomial.eval θ (Polynomial.derivative g)))
      (taylorAtRoot q θ (Polynomial.eval θ (Polynomial.derivative g)) g) j ∈
    polynomialSubalgebra (Algebra.adjoin k (i '' (Algebra.adjoin k (s : Set K) : Set K) ∪ {v / i h ^ N})) σ := by
  apply mem_polynomialSubalgebra_of_coeff_mem _ (Cx.equationCoeff_mem_mvPowerSeriesCoeffIn j)
  exact Subalgebra.mul_mem _ ⟨MvPolynomial.C _, MvPolynomial.coe_C _⟩ (polynomialSubalgebra_le_polynomialSeries _ (Cx.mapRescale_taylorAtRoot_coeff_mem_polynomialSubalgebra j))

end SimpleRootRescaleData

end Desingularization.SemistableReduction.CubeTranslations.ScaledBallCarried
