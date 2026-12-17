import Desingularization.SemistableReduction.PolydiscInvariance.PolynomialSeries
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ScaledBallCarried
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ : Type}

structure SimpleRootRescaleData (q : SeriesAlgHom k K σ) (x : σ → K) (ε : σ → Bool) (θ : K) (g : Polynomial K) (h h' : K) (s : Finset K)
    (m N : ℕ) (i : K →ₐ[k] K') (v : K') (ψ : SeriesAlgHom k K' σ) : Prop where
  hq : IsDeformation q
  hT : TranslatesCoords q x ε X 1
  D : SimpleRootPresentation (k := k) x θ g h h'
  hθA : θ ∈ Algebra.adjoin k (s : Set K)
  hxA : ∀ j, x j ∈ Algebra.adjoin k (s : Set K)
  hm : ∀ z ∈ s, h ^ m * z ∈ Algebra.adjoin k (insert θ (Set.range x))
  hN : m + 3 ≤ N
  H : IsPureTranscendentalExtension i ![v]
  hψ : IsScaledExtension i v q ψ

namespace SimpleRootRescaleData
variable {q : SeriesAlgHom k K σ} {x : σ → K} {ε : σ → Bool} {θ : K} {g : Polynomial K} {h h' : K} {s : Finset K}
  {m N : ℕ} {i : K →ₐ[k] K'} {v : K'} {ψ : SeriesAlgHom k K' σ} (Cx : SimpleRootRescaleData q x ε θ g h h' s m N i v ψ)
include Cx

theorem map_ne_zero : i h ≠ 0 := by rw [_root_.map_ne_zero]; exact Cx.D.h0
theorem ne_zero : v ≠ 0 := by simpa using Cx.H.1.ne_zero 0
theorem div_pow_ne_zero : v / i h ^ N ≠ 0 := div_ne_zero Cx.ne_zero (pow_ne_zero _ Cx.map_ne_zero)
theorem adjoin_root_le_adjoin : Algebra.adjoin k (insert θ (Set.range x)) ≤ Algebra.adjoin k (s : Set K) :=
  Algebra.adjoin_le (Set.insert_subset Cx.hθA (Set.range_subset_iff.2 Cx.hxA))
theorem mem_adjoin_finset : h ∈ Algebra.adjoin k (s : Set K) := Cx.adjoin_root_le_adjoin Cx.D.mem_adjoin
theorem map_adjoin_le : (Algebra.adjoin k (s : Set K)).map i ≤
    Algebra.adjoin k (i '' (Algebra.adjoin k (s : Set K) : Set K) ∪ {v / i h ^ N}) := by
  rintro _ ⟨a, ha, rfl⟩; exact Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)
theorem map_mem_adjoin {a : K} (ha : a ∈ Algebra.adjoin k (s : Set K)) :
    i a ∈ Algebra.adjoin k (i '' (Algebra.adjoin k (s : Set K) : Set K) ∪ {v / i h ^ N}) :=
  Cx.map_adjoin_le ⟨a, ha, rfl⟩
theorem div_pow_mem_adjoin : v / i h ^ N ∈ Algebra.adjoin k (i '' (Algebra.adjoin k (s : Set K) : Set K) ∪ {v / i h ^ N}) :=
  Algebra.subset_adjoin (Or.inr rfl)

theorem apply_map_eq_rescale (f : K) : ψ (i f) = rescale (fun _ => v / i h ^ N) (MvPowerSeries.map (i : K →+* K') (compRescale q (h ^ N) f)) := by
  ext d
  rw [Cx.hψ.2.1, coeff_rescale_const, MvPowerSeries.coeff_map, compRescale_apply, coeff_rescale_const]
  simp only [RingHom.coe_coe, map_mul, map_pow]
  rw [← mul_assoc, ← mul_pow, div_mul_cancel₀ _ (pow_ne_zero _ Cx.map_ne_zero)]

theorem apply_map_mem_nonconstCoeffMulSubalgebra {f : K} (hf : f ∈ Algebra.adjoin k (s : Set K)) :
    ψ (i f) ∈ nonconstCoeffMulSubalgebra (Algebra.adjoin k (i '' (Algebra.adjoin k (s : Set K) : Set K) ∪ {v / i h ^ N})) (v / i h ^ N) σ := by
  rw [Cx.apply_map_eq_rescale]
  have h1 := compRescale_pow_mem_mvPowerSeriesCoeffIn_adjoin q Cx.hq x ε Cx.hT s Cx.D Cx.hθA Cx.hxA m Cx.hm N (by have := Cx.hN; omega) f hf
  exact rescale_mem_nonconstCoeffMulSubalgebra_of_mem (mvPowerSeriesCoeffIn_mono Cx.map_adjoin_le (map_mem_mvPowerSeriesCoeffIn i h1)) Cx.div_pow_mem_adjoin

theorem map_mem_nonconstCoeffMulSubalgebra_of_mem_adjoin {b : K} (hb : b ∈ Algebra.adjoin k (insert θ (Set.range x))) :
    ψ (i b) ∈ nonconstCoeffMulSubalgebra (Algebra.adjoin k (i '' (Algebra.adjoin k (s : Set K) : Set K) ∪ {v / i h ^ N}))
      ((i h) ^ (N - 1) * (v / i h ^ N)) σ := by
  rw [Cx.apply_map_eq_rescale]
  have h1 := adjoin_root_le_comap_compRescale_pow q Cx.hq x ε Cx.hT Cx.D N (by have := Cx.hN; omega) hb
  have h2 := map_mem_nonconstCoeffMulSubalgebra i h1
  rw [map_pow] at h2
  have hle : (Algebra.adjoin k (insert θ (Set.range x))).map i ≤
      Algebra.adjoin k (i '' (Algebra.adjoin k (s : Set K) : Set K) ∪ {v / i h ^ N}) :=
    le_trans (Subalgebra.map_mono Cx.adjoin_root_le_adjoin) Cx.map_adjoin_le
  exact rescale_mem_nonconstCoeffMulSubalgebra_mul Cx.div_pow_mem_adjoin (nonconstCoeffMulSubalgebra_mono hle h2)

theorem C_inv_mul_mem_and_constantCoeff_eq_one :
    C (i h)⁻¹ * ψ (i h) ∈ nonconstCoeffMulSubalgebra (Algebra.adjoin k (i '' (Algebra.adjoin k (s : Set K) : Set K) ∪ {v / i h ^ N}))
      (v / i h ^ N) σ ∧ constantCoeff (C (i h)⁻¹ * ψ (i h)) = 1 := by
  have h1 := Cx.map_mem_nonconstCoeffMulSubalgebra_of_mem_adjoin Cx.D.mem_adjoin
  have e : (i h) ^ (N - 1) * (v / i h ^ N) = ((v / i h ^ N) * (i h) ^ (N - 2)) * i h := by
    have e0 : N - 1 = N - 2 + 1 := by have := Cx.hN; omega
    rw [e0, pow_succ]; ring
  rw [e] at h1
  have hc : (v / i h ^ N) * (i h) ^ (N - 2) ∈
      Algebra.adjoin k (i '' (Algebra.adjoin k (s : Set K) : Set K) ∪ {v / i h ^ N}) :=
    Subalgebra.mul_mem _ Cx.div_pow_mem_adjoin (Subalgebra.pow_mem _ (Cx.map_mem_adjoin Cx.mem_adjoin_finset) _)
  obtain ⟨h2, h3⟩ := C_inv_mul_mem_nonconstCoeffMulSubalgebra hc Cx.map_ne_zero h1 (Cx.hψ.1 _)
  exact ⟨nonconstCoeffMulSubalgebra_mul_le (Subalgebra.pow_mem _ (Cx.map_mem_adjoin Cx.mem_adjoin_finset) _) h2, h3⟩

theorem map_div_pow_eq : ψ (v / i h ^ N) = C (v / i h ^ N) * (C (i h)⁻¹ * ψ (i h))⁻¹ ^ N := by
  obtain ⟨hU, hU1⟩ := Cx.C_inv_mul_mem_and_constantCoeff_eq_one
  set U := C (i h)⁻¹ * ψ (i h) with hUdef
  have hUU : U * U⁻¹ = 1 := MvPowerSeries.mul_inv_cancel U (by rw [hU1]; exact one_ne_zero)
  have hih : ψ (i h) = C (i h) * U := by
    rw [hUdef, ← mul_assoc, ← map_mul, mul_inv_cancel₀ Cx.map_ne_zero, map_one, one_mul]
  have hv : ψ v = C v := Cx.hψ.2.2
  have e1 : ψ (v / i h ^ N) * (C (i h) * U) ^ N = C v := by
    rw [← hih, ← map_pow ψ, ← map_mul ψ, div_mul_cancel₀ _ (pow_ne_zero _ Cx.map_ne_zero), hv]
  have e2 : (C (i h) * U) * (C (i h)⁻¹ * U⁻¹) = 1 := by
    have : (C (i h) * U) * (C (i h)⁻¹ * U⁻¹) = (C (i h) * C (i h)⁻¹) * (U * U⁻¹) := by ring
    rw [this, ← map_mul, mul_inv_cancel₀ Cx.map_ne_zero, map_one, hUU, one_mul]
  calc ψ (v / i h ^ N) = ψ (v / i h ^ N) * ((C (i h) * U) * (C (i h)⁻¹ * U⁻¹)) ^ N := by rw [e2, one_pow, mul_one]
    _ = (ψ (v / i h ^ N) * (C (i h) * U) ^ N) * (C (i h)⁻¹ * U⁻¹) ^ N := by ring
    _ = C v * (C (i h)⁻¹ * U⁻¹) ^ N := by rw [e1]
    _ = C (v / i h ^ N) * U⁻¹ ^ N := by
      rw [mul_pow, ← mul_assoc, ← map_pow, ← map_mul, div_eq_mul_inv, inv_pow]

theorem adjoin_le_comap_nonconstCoeffMulSubalgebra : Algebra.adjoin k (i '' (Algebra.adjoin k (s : Set K) : Set K) ∪ {v / i h ^ N}) ≤
    (nonconstCoeffMulSubalgebra (Algebra.adjoin k (i '' (Algebra.adjoin k (s : Set K) : Set K) ∪ {v / i h ^ N})) (v / i h ^ N) σ).comap ψ := by
  apply Algebra.adjoin_le
  rintro _ (⟨a, ha, rfl⟩ | hu)
  · exact Cx.apply_map_mem_nonconstCoeffMulSubalgebra ha
  · rw [Set.mem_singleton_iff] at hu; subst hu
    refine (Subalgebra.mem_comap _ _ _).2 ?_
    rw [Cx.map_div_pow_eq]
    obtain ⟨hU, hU1⟩ := Cx.C_inv_mul_mem_and_constantCoeff_eq_one
    exact Subalgebra.mul_mem _ (C_mem_nonconstCoeffMulSubalgebra _ Cx.div_pow_mem_adjoin) (Subalgebra.pow_mem _ (inv_mem_nonconstCoeffMulSubalgebra_and_mul_inv hU hU1).1 _)

theorem preservesCoeffs : PreservesCoeffs ψ (Algebra.adjoin k (i '' (Algebra.adjoin k (s : Set K) : Set K) ∪ {v / i h ^ N}) : Set K') :=
  fun f hf => (Cx.adjoin_le_comap_nonconstCoeffMulSubalgebra hf).1

theorem coeff_div_mem_adjoin : ∀ f ∈ Algebra.adjoin k (i '' (Algebra.adjoin k (s : Set K) : Set K) ∪ {v / i h ^ N}), ∀ d, d ≠ 0 →
    coeff d (ψ f) / (v / i h ^ N) ∈ Algebra.adjoin k (i '' (Algebra.adjoin k (s : Set K) : Set K) ∪ {v / i h ^ N}) := by
  intro f hf d hd
  obtain ⟨a, ha, hae⟩ := (Cx.adjoin_le_comap_nonconstCoeffMulSubalgebra hf).2 d hd
  have hae' : coeff d (ψ f) = v / i h ^ N * a := hae
  rw [hae', mul_div_cancel_left₀ _ Cx.div_pow_ne_zero]; exact ha

theorem mapsToUnitMultiple : MapsToUnitMultiple (Algebra.adjoin k (i '' (Algebra.adjoin k (s : Set K) : Set K) ∪ {v / i h ^ N}) : Set K') ψ
    (v / i h ^ N) := by
  obtain ⟨hU, hU1⟩ := Cx.C_inv_mul_mem_and_constantCoeff_eq_one
  obtain ⟨hUi, hUU⟩ := inv_mem_nonconstCoeffMulSubalgebra_and_mul_inv hU hU1
  refine ⟨(C (i h)⁻¹ * ψ (i h))⁻¹ ^ N, fun d => (Subalgebra.pow_mem _ hUi N).1 d, ?_, Cx.map_div_pow_eq⟩
  rw [map_pow, MvPowerSeries.constantCoeff_inv, hU1, inv_one, one_pow]

theorem mapsToUnitMultiple_of_div_mem {f : K} (hf : f ∈ Algebra.adjoin k (s : Set K)) (hf0 : f ≠ 0) (hhf : h / f ∈ Algebra.adjoin k (s : Set K)) :
    MapsToUnitMultiple (Algebra.adjoin k (i '' (Algebra.adjoin k (s : Set K) : Set K) ∪ {v / i h ^ N}) : Set K') ψ (i f) := by
  have hif : i f ≠ 0 := by rw [_root_.map_ne_zero]; exact hf0
  refine ⟨C (i f)⁻¹ * ψ (i f), fun d => ?_, ?_, ?_⟩
  · by_cases hd : d = 0
    · subst hd
      rw [coeff_C_mul, coeff_zero_eq_constantCoeff_apply, Cx.hψ.1, inv_mul_cancel₀ hif]
      exact Subalgebra.one_mem _
    · rw [coeff_C_mul, Cx.hψ.2.1]
      have hdeg : Finsupp.degree d ≠ 0 := by rwa [Ne, Finsupp.degree_eq_zero_iff]
      have h1 := compRescale_pow_mem_mvPowerSeriesCoeffIn_adjoin q Cx.hq x ε Cx.hT s Cx.D Cx.hθA Cx.hxA m Cx.hm (N - 1) (by have := Cx.hN; omega) f hf d
      rw [compRescale_apply, coeff_rescale_const] at h1
      have key : (i f)⁻¹ * (v ^ Finsupp.degree d * i (coeff d (q f))) =
          (v / i h ^ N) ^ Finsupp.degree d * (i (h / f) * (i h) ^ (Finsupp.degree d - 1) *
            i ((h ^ (N - 1)) ^ Finsupp.degree d * coeff d (q f))) := by
        have hv : v = (v / i h ^ N) * (i h) ^ N := by rw [div_mul_cancel₀ _ (pow_ne_zero _ Cx.map_ne_zero)]
        have hN1 : (i h) ^ N = (i h) ^ (N - 1) * i h := by rw [← pow_succ]; congr 1; have := Cx.hN; omega
        have hd1 : (i h) ^ Finsupp.degree d = (i h) ^ (Finsupp.degree d - 1) * i h := by
          rw [← pow_succ]; congr 1; omega
        conv_lhs => rw [hv]
        simp only [map_mul, map_pow, map_div₀]
        rw [hN1, mul_pow, mul_pow, hd1]
        field_simp
      rw [key]
      refine Subalgebra.mul_mem _ (Subalgebra.pow_mem _ Cx.div_pow_mem_adjoin _) (Subalgebra.mul_mem _
        (Subalgebra.mul_mem _ (Cx.map_mem_adjoin hhf) (Subalgebra.pow_mem _ (Cx.map_mem_adjoin Cx.mem_adjoin_finset) _)) (Cx.map_mem_adjoin h1))
  · rw [map_mul, constantCoeff_C, Cx.hψ.1, inv_mul_cancel₀ hif]
  · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hif, map_one, one_mul]

end SimpleRootRescaleData

end Desingularization.SemistableReduction.CubeTranslations.ScaledBallCarried
