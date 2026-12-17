import Desingularization.SemistableReduction.TaylorPolydiscs.NewtonSimpleRootLifting
import Desingularization.CompleteValuedFields.SupNormMul
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.BoundedAtRadius

open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem exists_bound_norm_linearMap_apply {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
    (K : Subfield H) (hK : IsClosed (K : Set H)) (hK1 : ∃ c ∈ K, 0 < ‖c‖ ∧ ‖c‖ < 1)
    (A : IntermediateField K H) [FiniteDimensional K A] (f : A →ₗ[K] K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : A, ‖((f z : K) : H)‖ ≤ C * ‖(z : H)‖ := by
  obtain ⟨c, hcK, hc0, hc1⟩ := hK1
  let _ : NontriviallyNormedField K := NontriviallyNormedField.ofNormNeOne
    ⟨⟨c, hcK⟩, fun h => by simp [Subtype.ext_iff] at h; simp [h] at hc0, ne_of_lt hc1⟩
  have : CompleteSpace K := IsClosed.completeSpace_coe (hs := hK)
  have hsm : ∀ (a : K) (z : A), ‖a • z‖ ≤ ‖a‖ * ‖z‖ := by
    intro a z
    show ‖((a • z : A) : H)‖ ≤ ‖(a : H)‖ * ‖(z : H)‖
    rw [IntermediateField.coe_smul, Algebra.smul_def, norm_mul]; rfl
  let _ : NormedSpace K A := { norm_smul_le := hsm }
  have hcont : Continuous f := LinearMap.continuous_of_finiteDimensional f
  let F : A →L[K] K := ⟨f, hcont⟩
  exact ⟨‖F‖, norm_nonneg _, fun z => F.le_opNorm z⟩

theorem norm_coeff_mul_pow_le_of_finiteDimensional {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {j : ℕ}
    (K : Subfield H) (hK : IsClosed (K : Set H)) (hK1 : ∃ c ∈ K, 0 < ‖c‖ ∧ ‖c‖ < 1)
    (A : IntermediateField K H) [FiniteDimensional K A]
    (φ : A →+* MvPowerSeries (Fin j) H) (μ : H) (ν : ℝ) (hμ : ‖μ‖ = ν) (hν : 0 < ν)
    (hφK : ∀ (y : K) (I : Fin j →₀ ℕ), ‖coeff I (φ (algebraMap K A y))‖ * ν ^ I.degree ≤ ‖(y : H)‖)
    (hbdd : ∀ z : A, ∃ C : ℝ, ∀ I : Fin j →₀ ℕ, ‖coeff I (φ z)‖ * ν ^ I.degree ≤ C) :
    ∀ (z : A) (I : Fin j →₀ ℕ), ‖coeff I (φ z)‖ * ν ^ I.degree ≤ ‖(z : H)‖ := by
  classical
  set ψ : A →+* MvPowerSeries (Fin j) H := (rescale (fun _ => μ)).comp φ with hψ
  have hcoeff : ∀ (z : A) (I : Fin j →₀ ℕ),
      ‖coeff I (ψ z)‖ = ‖coeff I (φ z)‖ * ν ^ I.degree := by
    intro z I
    simp only [hψ, RingHom.comp_apply, coeff_rescale, norm_mul]
    rw [mul_comm]; congr 1
    rw [Finsupp.prod, norm_prod]
    simp_rw [norm_pow, hμ]
    rw [Finset.prod_pow_eq_pow_sum, Finsupp.degree]; rfl
  have hB : ∀ z, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (ψ z) := fun z => by
    obtain ⟨C, hC⟩ := hbdd z
    exact ⟨C, fun I => (hcoeff z I).le.trans (hC I)⟩
  have hKb : ∀ y : K, Desingularization.NonarchimedeanAnalysis.supNorm (ψ (algebraMap K A y)) ≤ ‖(y : H)‖ := fun y =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) fun I => by rw [hcoeff]; exact hφK y I
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : A, Desingularization.NonarchimedeanAnalysis.supNorm (ψ z) ≤ C * ‖(z : H)‖ := by
    let b := Module.finBasis K A
    have hcb := fun i => exists_bound_norm_linearMap_apply K hK hK1 A (b.coord i)
    choose D hD0 hD using hcb
    refine ⟨∑ i, D i * Desingularization.NonarchimedeanAnalysis.supNorm (ψ (b i)), Finset.sum_nonneg fun i _ =>
      mul_nonneg (hD0 i) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _), fun z => ?_⟩
    have hz : ψ z = ∑ i, ψ (algebraMap K A (b.repr z i)) * ψ (b i) := by
      conv_lhs => rw [← b.sum_repr z]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_mul]
    have hzn : 0 ≤ ‖(z : H)‖ := norm_nonneg _
    apply Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (mul_nonneg (Finset.sum_nonneg fun i _ =>
      mul_nonneg (hD0 i) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)) hzn)
    intro I
    rw [hz, map_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have h1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hB (algebraMap K A (b.repr z i))) (hB (b i))) I
    have h2 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (hB (algebraMap K A (b.repr z i))) (hB (b i))
    have h3 := hKb (b.repr z i)
    have h4 : ‖((b.repr z i : K) : H)‖ ≤ D i * ‖(z : H)‖ := by
      have := hD i z; rwa [Module.Basis.coord_apply] at this
    calc ‖coeff I (ψ (algebraMap K A (b.repr z i)) * ψ (b i))‖
        ≤ Desingularization.NonarchimedeanAnalysis.supNorm (ψ (algebraMap K A (b.repr z i))) * Desingularization.NonarchimedeanAnalysis.supNorm (ψ (b i)) := h1.trans h2
      _ ≤ (D i * ‖(z : H)‖) * Desingularization.NonarchimedeanAnalysis.supNorm (ψ (b i)) :=
          mul_le_mul_of_nonneg_right (h3.trans h4) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
      _ = D i * Desingularization.NonarchimedeanAnalysis.supNorm (ψ (b i)) * ‖(z : H)‖ := by ring
  have hSupNormLe : ∀ z : A, Desingularization.NonarchimedeanAnalysis.supNorm (ψ z) ≤ ‖(z : H)‖ := by
    intro z
    have hpow : ∀ n : ℕ, Desingularization.NonarchimedeanAnalysis.supNorm (ψ z) ^ n ≤ C * ‖(z : H)‖ ^ n := by
      intro n
      rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pow (hB z) n, ← map_pow]
      have := hC (z ^ n)
      rwa [IntermediateField.coe_pow, norm_pow] at this
    by_contra hlt'
    have hlt := not_le.mp hlt'
    set s := Desingularization.NonarchimedeanAnalysis.supNorm (ψ z)
    set t := ‖(z : H)‖
    have ht0 : 0 ≤ t := norm_nonneg _
    rcases eq_or_lt_of_le ht0 with ht | ht
    · have := hpow 1
      rw [← ht] at this hlt
      simp at this
      linarith
    · have h1 : 1 < s / t := (one_lt_div ht).mpr hlt
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C h1
      have := hpow n
      rw [div_pow, lt_div_iff₀ (pow_pos ht n)] at hn
      linarith
  intro z I
  rw [← hcoeff]
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hB z) I).trans (hSupNormLe z)

end Desingularization.SemistableReduction.UniversalPolydiscs.BoundedAtRadius
