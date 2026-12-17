import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.PolynomialSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ScaledBallCarried
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ : Type}

theorem polynomialSubalgebra_le_mvPowerSeriesCoeffsIn (S : Subalgebra vk.integer K') : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra S σ ≤ mvPowerSeriesCoeffsIn S σ := by
  classical
  apply Algebra.adjoin_le
  rintro _ (⟨s, hs, rfl⟩ | ⟨j, rfl⟩)
  · exact C_mem_mvPowerSeriesCoeffsIn hs
  · intro d
    rw [coeff_X]; split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _

def quotientByConstOneSubalgebra (Bc : Subalgebra vk.integer (MvPowerSeries σ K')) : Subalgebra vk.integer (MvPowerSeries σ K') where
  carrier := {F | ∃ P₁ ∈ Bc, ∃ P₂ ∈ Bc, constantCoeff P₂ = 1 ∧ P₂ * F = P₁}
  mul_mem' := by
    rintro F G ⟨P₁, h1, P₂, h2, hu, he⟩ ⟨Q₁, k1, Q₂, k2, ku, ke⟩
    refine ⟨P₁ * Q₁, Subalgebra.mul_mem _ h1 k1, P₂ * Q₂, Subalgebra.mul_mem _ h2 k2, ?_, ?_⟩
    · rw [map_mul, hu, ku, one_mul]
    · rw [← he, ← ke]; ring
  add_mem' := by
    rintro F G ⟨P₁, h1, P₂, h2, hu, he⟩ ⟨Q₁, k1, Q₂, k2, ku, ke⟩
    refine ⟨P₁ * Q₂ + Q₁ * P₂, Subalgebra.add_mem _ (Subalgebra.mul_mem _ h1 k2) (Subalgebra.mul_mem _ k1 h2),
      P₂ * Q₂, Subalgebra.mul_mem _ h2 k2, ?_, ?_⟩
    · rw [map_mul, hu, ku, one_mul]
    · rw [← he, ← ke]; ring
  algebraMap_mem' := fun c => ⟨_, Subalgebra.algebraMap_mem Bc c, 1, Subalgebra.one_mem _, map_one _, one_mul _⟩

theorem mem_mvPowerSeriesCoeffsIn_of_mem_quotientByConstOneSubalgebra {S : Subalgebra vk.integer K'} {F : MvPowerSeries σ K'} (hF : F ∈ quotientByConstOneSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra S σ)) : F ∈ mvPowerSeriesCoeffsIn S σ := by
  obtain ⟨P₁, h1, P₂, h2, hu, he⟩ := hF
  have hP2 : P₂ ∈ mvPowerSeriesNonconstCoeffsMul S 1 σ := ⟨polynomialSubalgebra_le_mvPowerSeriesCoeffsIn S h2, fun d _ => ⟨_, polynomialSubalgebra_le_mvPowerSeriesCoeffsIn S h2 d, (one_mul _).symm⟩⟩
  obtain ⟨hi, hm⟩ := inv_mem_mvPowerSeriesNonconstCoeffsMul hP2 hu
  have e : F = P₂⁻¹ * P₁ := by rw [← he, ← mul_assoc, mul_comm P₂⁻¹, hm, one_mul]
  rw [e]
  exact Subalgebra.mul_mem _ (mvPowerSeriesNonconstCoeffsMul_le_mvPowerSeriesCoeffsIn _ _ hi) (polynomialSubalgebra_le_mvPowerSeriesCoeffsIn S h1)

theorem exists_mul_mem_of_mem_quotientByConstOneSubalgebra (Bc : Subalgebra vk.integer (MvPowerSeries σ K')) (F : ℕ → MvPowerSeries σ K') (hF : ∀ l, F l ∈ quotientByConstOneSubalgebra Bc)
    (n : ℕ) : ∃ D ∈ Bc, constantCoeff D = 1 ∧ ∀ l < n, D * F l ∈ Bc := by
  induction n with
  | zero => exact ⟨1, Subalgebra.one_mem _, map_one _, fun l hl => absurd hl (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨D, hD, hD1, hDl⟩ := ih
    obtain ⟨P₁, h1, P₂, h2, hu, he⟩ := hF n
    refine ⟨D * P₂, Subalgebra.mul_mem _ hD h2, by rw [map_mul, hD1, hu, one_mul], fun l hl => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
    · have h3 := Subalgebra.mul_mem _ (hDl l hl) h2
      have e : D * P₂ * F l = D * F l * P₂ := by ring
      rw [e]; exact h3
    · rw [mul_assoc, he]; exact Subalgebra.mul_mem _ hD h1

theorem mapsCoeffsInto_adjoin_of_mul_eq_polynomial (q : PowerSeriesHom vk K' σ) (Sg : Set K')
    (hR : ∀ f ∈ Sg, ∃ P₁ ∈ Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra (Algebra.adjoin vk.integer Sg) σ, ∃ P₂ ∈ Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra (Algebra.adjoin vk.integer Sg) σ,
      constantCoeff P₂ = 1 ∧ P₂ * q f = P₁) : MapsCoeffsInto q (Algebra.adjoin vk.integer Sg) := by
  have h1 : Algebra.adjoin vk.integer Sg ≤
      (mvPowerSeriesCoeffsIn (Algebra.adjoin vk.integer Sg) σ).comap (AlgHom.restrictScalars vk.integer q) := by
    apply Algebra.adjoin_le
    intro f hf
    show q f ∈ mvPowerSeriesCoeffsIn (Algebra.adjoin vk.integer Sg) σ
    exact mem_mvPowerSeriesCoeffsIn_of_mem_quotientByConstOneSubalgebra (hR f hf)
  exact fun f hf d => h1 hf d

structure RescaledExtensionHypotheses (q : PowerSeriesHom vk K σ) (Sg : Set K) (θ : K) (g : Polynomial K) (h h' : K) (s : Finset K)
    (m N : ℕ) (i : K →ₐ[k] K') (v : K') (ψ : PowerSeriesHom vk K' σ) : Prop where
  hq : IsDeformationMap q
  hT : MapsCoeffsInto q (Algebra.adjoin vk.integer Sg)
  D : MonicRootData (vk := vk) Sg θ g h h'
  hθA : θ ∈ Algebra.adjoin vk.integer (s : Set K)
  hxA : ∀ f ∈ Sg, f ∈ Algebra.adjoin vk.integer (s : Set K)
  hm : ∀ z ∈ s, h ^ m * z ∈ Algebra.adjoin vk.integer (insert θ Sg)
  hN : m + 3 ≤ N
  H : IsPurelyTranscendentalBy i ![v]
  hψ : IsScaledExtension i v q ψ
  hR : ∀ f ∈ Sg, ∃ P₁ ∈ Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra (Algebra.adjoin vk.integer Sg) σ, ∃ P₂ ∈ Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra (Algebra.adjoin vk.integer Sg) σ,
    constantCoeff P₂ = 1 ∧ P₂ * q f = P₁

namespace RescaledExtensionHypotheses
variable {q : PowerSeriesHom vk K σ} {Sg : Set K} {θ : K} {g : Polynomial K} {h h' : K} {s : Finset K}
  {m N : ℕ} {i : K →ₐ[k] K'} {v : K'} {ψ : PowerSeriesHom vk K' σ} (Cx : RescaledExtensionHypotheses q Sg θ g h h' s m N i v ψ)
include Cx

theorem map_h_ne_zero : i h ≠ 0 := by rw [map_ne_zero]; exact Cx.D.h0
theorem v_ne_zero : v ≠ 0 := by simpa using Cx.H.1.ne_zero 0
theorem div_pow_ne_zero : v / i h ^ N ≠ 0 := div_ne_zero Cx.v_ne_zero (pow_ne_zero _ Cx.map_h_ne_zero)
theorem adjoin_insert_le_adjoin : Algebra.adjoin vk.integer (insert θ Sg) ≤ Algebra.adjoin vk.integer (s : Set K) :=
  Algebra.adjoin_le (Set.insert_subset Cx.hθA (Cx.hxA))
theorem h_mem_adjoin : h ∈ Algebra.adjoin vk.integer (s : Set K) := Cx.adjoin_insert_le_adjoin Cx.D.mem_adjoin_insert
theorem map_adjoin_le_adjoin_image_union : (Algebra.adjoin vk.integer (s : Set K)).map (i.restrictScalars vk.integer) ≤
    Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N}) := by
  rintro _ ⟨a, ha, rfl⟩; exact Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)
theorem map_mem_adjoin_of_mem {a : K} (ha : a ∈ Algebra.adjoin vk.integer (s : Set K)) :
    i a ∈ Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N}) :=
  Cx.map_adjoin_le_adjoin_image_union ⟨a, ha, rfl⟩
theorem div_pow_mem_adjoin : v / i h ^ N ∈ Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N}) :=
  Algebra.subset_adjoin (Or.inr rfl)

theorem map_eq_rescale_map_rescaleComp (f : K) : ψ (i f) = rescale (fun _ => v / i h ^ N) (MvPowerSeries.map (i : K →+* K') (rescaleComp q (h ^ N) f)) := by
  ext d
  rw [Cx.hψ.2.1, coeff_rescale_const, MvPowerSeries.coeff_map, rescaleComp_apply, coeff_rescale_const]
  simp only [RingHom.coe_coe, map_mul, map_pow]
  rw [← mul_assoc, ← mul_pow, div_mul_cancel₀ _ (pow_ne_zero _ Cx.map_h_ne_zero)]

theorem map_mem_mvPowerSeriesNonconstCoeffsMul_of_mem {f : K} (hf : f ∈ Algebra.adjoin vk.integer (s : Set K)) :
    ψ (i f) ∈ mvPowerSeriesNonconstCoeffsMul (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N})) (v / i h ^ N) σ := by
  rw [Cx.map_eq_rescale_map_rescaleComp]
  have h1 := rescaleComp_pow_mem_mvPowerSeriesCoeffsIn_adjoin q Cx.hq Sg Cx.hT s Cx.D Cx.hθA Cx.hxA m Cx.hm N (by have := Cx.hN; omega) f hf
  exact rescale_mem_mvPowerSeriesNonconstCoeffsMul_of_mem (mvPowerSeriesCoeffsIn_mono Cx.map_adjoin_le_adjoin_image_union (map_mem_mvPowerSeriesCoeffsIn i h1)) Cx.div_pow_mem_adjoin

theorem map_mem_mvPowerSeriesNonconstCoeffsMul_of_mem_adjoin_insert {b : K} (hb : b ∈ Algebra.adjoin vk.integer (insert θ Sg)) :
    ψ (i b) ∈ mvPowerSeriesNonconstCoeffsMul (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N}))
      ((i h) ^ (N - 1) * (v / i h ^ N)) σ := by
  rw [Cx.map_eq_rescale_map_rescaleComp]
  have h1 := adjoin_insert_root_le_comap_rescaleComp_pow q Cx.hq Sg Cx.hT Cx.D N (by have := Cx.hN; omega) hb
  have h2 := map_mem_mvPowerSeriesNonconstCoeffsMul i h1
  rw [map_pow] at h2
  have hle : (Algebra.adjoin vk.integer (insert θ Sg)).map (i.restrictScalars vk.integer) ≤
      Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N}) :=
    le_trans (Subalgebra.map_mono Cx.adjoin_insert_le_adjoin) Cx.map_adjoin_le_adjoin_image_union
  exact rescale_mem_mvPowerSeriesNonconstCoeffsMul Cx.div_pow_mem_adjoin (mvPowerSeriesNonconstCoeffsMul_mono hle h2)

theorem inv_mul_map_mem_and_constantCoeff_eq_one :
    C (i h)⁻¹ * ψ (i h) ∈ mvPowerSeriesNonconstCoeffsMul (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N}))
      (v / i h ^ N) σ ∧ constantCoeff (C (i h)⁻¹ * ψ (i h)) = 1 := by
  have h1 := Cx.map_mem_mvPowerSeriesNonconstCoeffsMul_of_mem_adjoin_insert Cx.D.mem_adjoin_insert
  have e : (i h) ^ (N - 1) * (v / i h ^ N) = ((v / i h ^ N) * (i h) ^ (N - 2)) * i h := by
    have e0 : N - 1 = N - 2 + 1 := by have := Cx.hN; omega
    rw [e0, pow_succ]; ring
  rw [e] at h1
  have hc : (v / i h ^ N) * (i h) ^ (N - 2) ∈
      Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N}) :=
    Subalgebra.mul_mem _ Cx.div_pow_mem_adjoin (Subalgebra.pow_mem _ (Cx.map_mem_adjoin_of_mem Cx.h_mem_adjoin) _)
  obtain ⟨h2, h3⟩ := C_inv_mul_mem_mvPowerSeriesNonconstCoeffsMul hc Cx.map_h_ne_zero h1 (Cx.hψ.1 _)
  exact ⟨mvPowerSeriesNonconstCoeffsMul_mul_le (Subalgebra.pow_mem _ (Cx.map_mem_adjoin_of_mem Cx.h_mem_adjoin) _) h2, h3⟩

theorem map_div_pow_eq : ψ (v / i h ^ N) = C (v / i h ^ N) * (C (i h)⁻¹ * ψ (i h))⁻¹ ^ N := by
  obtain ⟨hU, hU1⟩ := Cx.inv_mul_map_mem_and_constantCoeff_eq_one
  set U := C (i h)⁻¹ * ψ (i h) with hUdef
  have hUU : U * U⁻¹ = 1 := MvPowerSeries.mul_inv_cancel U (by rw [hU1]; exact one_ne_zero)
  have hih : ψ (i h) = C (i h) * U := by
    rw [hUdef, ← mul_assoc, ← map_mul, mul_inv_cancel₀ Cx.map_h_ne_zero, map_one, one_mul]
  have hv : ψ v = C v := Cx.hψ.2.2
  have e1 : ψ (v / i h ^ N) * (C (i h) * U) ^ N = C v := by
    rw [← hih, ← map_pow ψ, ← map_mul ψ, div_mul_cancel₀ _ (pow_ne_zero _ Cx.map_h_ne_zero), hv]
  have e2 : (C (i h) * U) * (C (i h)⁻¹ * U⁻¹) = 1 := by
    have : (C (i h) * U) * (C (i h)⁻¹ * U⁻¹) = (C (i h) * C (i h)⁻¹) * (U * U⁻¹) := by ring
    rw [this, ← map_mul, mul_inv_cancel₀ Cx.map_h_ne_zero, map_one, hUU, one_mul]
  calc ψ (v / i h ^ N) = ψ (v / i h ^ N) * ((C (i h) * U) * (C (i h)⁻¹ * U⁻¹)) ^ N := by rw [e2, one_pow, mul_one]
    _ = (ψ (v / i h ^ N) * (C (i h) * U) ^ N) * (C (i h)⁻¹ * U⁻¹) ^ N := by ring
    _ = C v * (C (i h)⁻¹ * U⁻¹) ^ N := by rw [e1]
    _ = C (v / i h ^ N) * U⁻¹ ^ N := by
      rw [mul_pow, ← mul_assoc, ← map_pow, ← map_mul, div_eq_mul_inv, inv_pow]

theorem adjoin_le_comap_mvPowerSeriesNonconstCoeffsMul : Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N}) ≤
    (mvPowerSeriesNonconstCoeffsMul (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N})) (v / i h ^ N) σ).comap (AlgHom.restrictScalars vk.integer ψ) := by
  apply Algebra.adjoin_le
  rintro _ (⟨a, ha, rfl⟩ | hu)
  · exact Cx.map_mem_mvPowerSeriesNonconstCoeffsMul_of_mem ha
  · rw [Set.mem_singleton_iff] at hu; subst hu
    refine (Subalgebra.mem_comap _ _ _).2 ?_
    rw [AlgHom.restrictScalars_apply, Cx.map_div_pow_eq]
    obtain ⟨hU, hU1⟩ := Cx.inv_mul_map_mem_and_constantCoeff_eq_one
    exact Subalgebra.mul_mem _ (C_mem_mvPowerSeriesNonconstCoeffsMul _ Cx.div_pow_mem_adjoin) (Subalgebra.pow_mem _ (inv_mem_mvPowerSeriesNonconstCoeffsMul hU hU1).1 _)

theorem mapsCoeffsInto_adjoin : MapsCoeffsInto ψ (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N}) : Set K') :=
  fun f hf => (Cx.adjoin_le_comap_mvPowerSeriesNonconstCoeffsMul hf).1

theorem coeff_map_div_mem_adjoin : ∀ f ∈ Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N}), ∀ d, d ≠ 0 →
    coeff d (ψ f) / (v / i h ^ N) ∈ Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N}) := by
  intro f hf d hd
  obtain ⟨a, ha, hae⟩ := (Cx.adjoin_le_comap_mvPowerSeriesNonconstCoeffsMul hf).2 d hd
  have hae' : coeff d (ψ f) = v / i h ^ N * a := hae
  rw [hae', mul_div_cancel_left₀ _ Cx.div_pow_ne_zero]; exact ha

theorem scalesByUnit_div_pow : ScalesByUnit (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N}) : Set K') ψ
    (v / i h ^ N) := by
  obtain ⟨hU, hU1⟩ := Cx.inv_mul_map_mem_and_constantCoeff_eq_one
  obtain ⟨hUi, hUU⟩ := inv_mem_mvPowerSeriesNonconstCoeffsMul hU hU1
  refine ⟨(C (i h)⁻¹ * ψ (i h))⁻¹ ^ N, fun d => (Subalgebra.pow_mem _ hUi N).1 d, ?_, Cx.map_div_pow_eq⟩
  rw [map_pow, MvPowerSeries.constantCoeff_inv, hU1, inv_one, one_pow]

theorem scalesByUnit_map_of_div_mem {f : K} (hf : f ∈ Algebra.adjoin vk.integer (s : Set K)) (hf0 : f ≠ 0) (hhf : h / f ∈ Algebra.adjoin vk.integer (s : Set K)) :
    ScalesByUnit (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N}) : Set K') ψ (i f) := by
  have hif : i f ≠ 0 := by rw [map_ne_zero]; exact hf0
  refine ⟨C (i f)⁻¹ * ψ (i f), fun d => ?_, ?_, ?_⟩
  · by_cases hd : d = 0
    · subst hd
      rw [coeff_C_mul, coeff_zero_eq_constantCoeff_apply, Cx.hψ.1, inv_mul_cancel₀ hif]
      exact Subalgebra.one_mem _
    · rw [coeff_C_mul, Cx.hψ.2.1]
      have hdeg : Finsupp.degree d ≠ 0 := by rwa [Ne, Finsupp.degree_eq_zero_iff]
      have h1 := rescaleComp_pow_mem_mvPowerSeriesCoeffsIn_adjoin q Cx.hq Sg Cx.hT s Cx.D Cx.hθA Cx.hxA m Cx.hm (N - 1) (by have := Cx.hN; omega) f hf d
      rw [rescaleComp_apply, coeff_rescale_const] at h1
      have key : (i f)⁻¹ * (v ^ Finsupp.degree d * i (coeff d (q f))) =
          (v / i h ^ N) ^ Finsupp.degree d * (i (h / f) * (i h) ^ (Finsupp.degree d - 1) *
            i ((h ^ (N - 1)) ^ Finsupp.degree d * coeff d (q f))) := by
        have hv : v = (v / i h ^ N) * (i h) ^ N := by rw [div_mul_cancel₀ _ (pow_ne_zero _ Cx.map_h_ne_zero)]
        have hN1 : (i h) ^ N = (i h) ^ (N - 1) * i h := by rw [← pow_succ]; congr 1; have := Cx.hN; omega
        have hd1 : (i h) ^ Finsupp.degree d = (i h) ^ (Finsupp.degree d - 1) * i h := by
          rw [← pow_succ]; congr 1; omega
        conv_lhs => rw [hv]
        simp only [map_mul, map_pow, map_div₀]
        rw [hN1, mul_pow, mul_pow, hd1]
        field_simp
      rw [key]
      refine Subalgebra.mul_mem _ (Subalgebra.pow_mem _ Cx.div_pow_mem_adjoin _) (Subalgebra.mul_mem _
        (Subalgebra.mul_mem _ (Cx.map_mem_adjoin_of_mem hhf) (Subalgebra.pow_mem _ (Cx.map_mem_adjoin_of_mem Cx.h_mem_adjoin) _)) (Cx.map_mem_adjoin_of_mem h1))
  · rw [map_mul, constantCoeff_C, Cx.hψ.1, inv_mul_cancel₀ hif]
  · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hif, map_one, one_mul]

end RescaledExtensionHypotheses

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ScaledBallCarried
