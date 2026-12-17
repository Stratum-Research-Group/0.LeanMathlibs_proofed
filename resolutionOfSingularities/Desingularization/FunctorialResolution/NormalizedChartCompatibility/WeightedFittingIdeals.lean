import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.TorusGradedCharts
import Desingularization.FunctorialResolution.JetTubes.ChartFittingNorms.FittingIdealsOfCharts
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.NormalizedChartCompatibility

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.ChainConstruction Polynomial

noncomputable section

lemma ideal_map_finset_sum {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {ι : Type*} (s : Finset ι) (I : ι → Ideal R) :
    (∑ i ∈ s, I i).map f = ∑ i ∈ s, (I i).map f := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a t ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.add_eq_sup, Submodule.add_eq_sup,
      Ideal.map_sup, ih]

lemma ideal_finset_sum_mono {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (I J : ι → Ideal R) (h : ∀ i ∈ s, I i ≤ J i) :
    ∑ i ∈ s, I i ≤ ∑ i ∈ s, J i := by
  exact Finset.sum_le_sum h

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K)

section

variable {n₁ n₁' n₂ n₂' : ℕ} {a₁ a₂ b₁ b₂ : K} (h₁ : a₁ ∈ Q.piece (n₁ + 1, 0)) (h₂ : a₂ ∈ Q.piece (0, n₁' + 1))
  (h₁' : b₁ ∈ Q.piece (n₂ + 1, 0)) (h₂' : b₂ ∈ Q.piece (0, n₂' + 1))

abbrev ChartOverlap : Type u := Localization.Away (algebraMap Q.bigradedAlgebra (Q.Chart h₁' h₂') (Q.generator h₁ * Q.generator h₂))

lemma algebraMap_chartOverlap_eq (s : Q.bigradedAlgebra) : algebraMap Q.bigradedAlgebra (ChartOverlap Q h₁ h₂ h₁' h₂') s =
    algebraMap (Q.Chart h₁' h₂') (ChartOverlap Q h₁ h₂ h₁' h₂') (algebraMap Q.bigradedAlgebra (Q.Chart h₁' h₂') s) := by
  exact IsScalarTower.algebraMap_apply _ _ _ s

lemma isUnit_algebraMap_chartOverlap_left : IsUnit (algebraMap Q.bigradedAlgebra (ChartOverlap Q h₁ h₂ h₁' h₂') (Q.generator h₁ * Q.generator h₂)) := by
  rw [algebraMap_chartOverlap_eq Q h₁ h₂ h₁' h₂']
  exact IsLocalization.Away.algebraMap_isUnit _

lemma isUnit_algebraMap_chartOverlap_right : IsUnit (algebraMap Q.bigradedAlgebra (ChartOverlap Q h₁ h₂ h₁' h₂') (Q.generator h₁' * Q.generator h₂')) := by
  rw [algebraMap_chartOverlap_eq Q h₁ h₂ h₁' h₂']
  exact (IsLocalization.Away.algebraMap_isUnit _).map _

def toChartOverlap : Q.Chart h₁ h₂ →+* ChartOverlap Q h₁ h₂ h₁' h₂' :=
  IsLocalization.Away.lift (Q.generator h₁ * Q.generator h₂) (isUnit_algebraMap_chartOverlap_left Q h₁ h₂ h₁' h₂')

lemma toChartOverlap_algebraMap_eq (s : Q.bigradedAlgebra) : toChartOverlap Q h₁ h₂ h₁' h₂' (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) s) =
    algebraMap Q.bigradedAlgebra (ChartOverlap Q h₁ h₂ h₁' h₂') s := by
  exact IsLocalization.Away.lift_eq _ _ s

lemma toChartOverlap_algebraMap (s : Q.bigradedAlgebra) : toChartOverlap Q h₁ h₂ h₁' h₂' (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) s) =
    algebraMap (Q.Chart h₁' h₂') (ChartOverlap Q h₁ h₂ h₁' h₂') (algebraMap Q.bigradedAlgebra (Q.Chart h₁' h₂') s) := by
  rw [toChartOverlap_algebraMap_eq, algebraMap_chartOverlap_eq]

private lemma mul_eq_mul_of_inverse_cross {R : Type*} [CommRing R] {y y' a b z z' : R}
    (ha : z * a = 1) (hb : z' * b = 1) (hc : y * z' = y' * z) : y * a = y' * b := by
  linear_combination (-(y * a)) * hb + (b * y') * ha + (a * b) * hc

lemma toChartOverlap_chartParameter : toChartOverlap Q h₁ h₂ h₁' h₂' (Q.chartParameter h₁ h₂) =
    algebraMap (Q.Chart h₁' h₂') (ChartOverlap Q h₁ h₂ h₁' h₂') (Q.chartParameter h₁' h₂') := by
  unfold BigradedData.chartParameter
  rw [map_mul, map_mul (algebraMap (Q.Chart h₁' h₂') (ChartOverlap Q h₁ h₂ h₁' h₂'))]
  refine mul_eq_mul_of_inverse_cross
    (z := algebraMap Q.bigradedAlgebra (ChartOverlap Q h₁ h₂ h₁' h₂') (Q.generator h₁ * Q.generator h₂))
    (z' := algebraMap Q.bigradedAlgebra (ChartOverlap Q h₁ h₂ h₁' h₂') (Q.generator h₁' * Q.generator h₂'))
    ?_ ?_ ?_
  · rw [← toChartOverlap_algebraMap_eq Q h₁ h₂ h₁' h₂', ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  · rw [algebraMap_chartOverlap_eq Q h₁ h₂ h₁' h₂', ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  · rw [toChartOverlap_algebraMap_eq Q h₁ h₂ h₁' h₂', ← algebraMap_chartOverlap_eq Q h₁ h₂ h₁' h₂',
      ← map_mul, ← map_mul,
      Desingularization.FunctorialResolution.JetTubes.ChartFittingNorms.chart_generator_cross]

private lemma isLocalization_away_of_away_mul {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] (x y : R)
    [IsLocalization.Away x S] [IsLocalization.Away (y * x) T] :
    IsLocalization.Away (algebraMap R S y) T := by
  have hyxT : IsUnit (algebraMap R T y * algebraMap R T x) := by
    rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (y * x)
  refine IsLocalization.Away.mk _ ?_ ?_ ?_
  · rw [← IsScalarTower.algebraMap_apply]; exact isUnit_of_mul_isUnit_left hyxT
  · intro z
    obtain ⟨n, a, h⟩ := IsLocalization.Away.surj (y * x) z
    refine ⟨n, algebraMap R S a * IsLocalization.Away.invSelf x ^ n, ?_⟩
    have hinv : algebraMap R T x * algebraMap S T (IsLocalization.Away.invSelf x) = 1 := by
      rw [IsScalarTower.algebraMap_apply R S T x, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    have h2 : algebraMap R T x ^ n * algebraMap S T (IsLocalization.Away.invSelf x) ^ n = 1 := by
      rw [← mul_pow, hinv, one_pow]
    rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      ← h, map_mul, mul_pow]
    linear_combination (-(z * algebraMap R T y ^ n)) * h2
  · intro a b hab
    obtain ⟨i, a', ha⟩ := IsLocalization.Away.surj x a
    obtain ⟨j, b', hb⟩ := IsLocalization.Away.surj x b
    have h1 : algebraMap R T (a' * x ^ j) = algebraMap R T (b' * x ^ i) := by
      simp only [IsScalarTower.algebraMap_apply R S T, map_mul, map_pow, ← ha, ← hb]
      rw [hab]
      ring
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (y * x) h1
    have h2 := congrArg (algebraMap R S) hn
    simp only [map_mul, map_pow, ← ha, ← hb] at h2
    refine ⟨n, ?_⟩
    have hu : IsUnit (algebraMap R S x ^ (n + i + j)) := (IsLocalization.Away.algebraMap_isUnit x).pow _
    apply hu.mul_left_cancel
    calc algebraMap R S x ^ (n + i + j) * (algebraMap R S y ^ n * a)
        = (algebraMap R S y * algebraMap R S x) ^ n * (a * algebraMap R S x ^ i * algebraMap R S x ^ j) := by ring
      _ = (algebraMap R S y * algebraMap R S x) ^ n * (b * algebraMap R S x ^ j * algebraMap R S x ^ i) := h2
      _ = algebraMap R S x ^ (n + i + j) * (algebraMap R S y ^ n * b) := by ring

theorem map_chartFittingIdeal_toChartOverlap (k : Type u) [Field k] [Algebra k A] (hA : Algebra.FiniteType k A) (hSS : Q.bigradedAlgebra.FG) (D : ℕ) :
    (chartFittingIdeal k Q h₁ h₂ D).map (toChartOverlap Q h₁ h₂ h₁' h₂') =
      (chartFittingIdeal k Q h₁' h₂' D).map (algebraMap (Q.Chart h₁' h₂') (ChartOverlap Q h₁ h₂ h₁' h₂')) := by
  letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
  letI : Algebra k[X] (Q.Chart h₁ h₂) := (aeval (Q.chartParameter h₁ h₂)).toAlgebra
  letI : Algebra k (Q.Chart h₁' h₂') := ((algebraMap A (Q.Chart h₁' h₂')).comp (algebraMap k A)).toAlgebra
  letI : Algebra k[X] (Q.Chart h₁' h₂') := (aeval (Q.chartParameter h₁' h₂')).toAlgebra
  letI : Algebra (Q.Chart h₁ h₂) (ChartOverlap Q h₁ h₂ h₁' h₂') := (toChartOverlap Q h₁ h₂ h₁' h₂').toAlgebra
  have key : (toChartOverlap Q h₁ h₂ h₁' h₂').comp (algebraMap k[X] (Q.Chart h₁ h₂)) =
      (algebraMap (Q.Chart h₁' h₂') (ChartOverlap Q h₁ h₂ h₁' h₂')).comp (algebraMap k[X] (Q.Chart h₁' h₂')) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · show toChartOverlap Q h₁ h₂ h₁' h₂' (aeval (Q.chartParameter h₁ h₂) (Polynomial.C a)) =
        algebraMap (Q.Chart h₁' h₂') (ChartOverlap Q h₁ h₂ h₁' h₂') (aeval (Q.chartParameter h₁' h₂') (Polynomial.C a))
      rw [aeval_C, aeval_C]
      show toChartOverlap Q h₁ h₂ h₁' h₂' (algebraMap A (Q.Chart h₁ h₂) (algebraMap k A a)) =
        algebraMap (Q.Chart h₁' h₂') (ChartOverlap Q h₁ h₂ h₁' h₂') (algebraMap A (Q.Chart h₁' h₂') (algebraMap k A a))
      rw [IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart h₁ h₂),
        IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart h₁' h₂'), toChartOverlap_algebraMap]
    · show toChartOverlap Q h₁ h₂ h₁' h₂' (aeval (Q.chartParameter h₁ h₂) X) =
        algebraMap (Q.Chart h₁' h₂') (ChartOverlap Q h₁ h₂ h₁' h₂') (aeval (Q.chartParameter h₁' h₂') X)
      rw [aeval_X, aeval_X, toChartOverlap_chartParameter]
  haveI : IsScalarTower k[X] (Q.Chart h₁ h₂) (ChartOverlap Q h₁ h₂ h₁' h₂') :=
    IsScalarTower.of_algebraMap_eq'
      ((IsScalarTower.algebraMap_eq k[X] (Q.Chart h₁' h₂') (ChartOverlap Q h₁ h₂ h₁' h₂')).trans key.symm)
  haveI : IsScalarTower Q.bigradedAlgebra (Q.Chart h₁ h₂) (ChartOverlap Q h₁ h₂ h₁' h₂') :=
    IsScalarTower.of_algebraMap_eq (fun s => (toChartOverlap_algebraMap_eq Q h₁ h₂ h₁' h₂' s).symm)
  haveI : IsLocalization.Away (Q.generator h₁' * Q.generator h₂' * (Q.generator h₁ * Q.generator h₂))
      (ChartOverlap Q h₁ h₂ h₁' h₂') :=
    IsLocalization.Away.mul' (S := Q.Chart h₁' h₂') (ChartOverlap Q h₁ h₂ h₁' h₂') _ _
  haveI : IsLocalization.Away (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁' * Q.generator h₂'))
      (ChartOverlap Q h₁ h₂ h₁' h₂') :=
    isLocalization_away_of_away_mul (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂) _
  haveI : Module.Finite (Q.Chart h₁ h₂) Ω[Q.Chart h₁ h₂⁄k[X]] :=
    Desingularization.FunctorialResolution.JetTubes.ChartFittingNorms.chart_finiteType hA hSS h₁ h₂
  haveI : Module.Finite (Q.Chart h₁' h₂') Ω[Q.Chart h₁' h₂'⁄k[X]] :=
    Desingularization.FunctorialResolution.JetTubes.ChartFittingNorms.chart_finiteType hA hSS h₁' h₂'
  unfold chartFittingIdeal
  rw [← Desingularization.FunctorialResolution.JetTubes.ChartFittingNorms.fittingIdeal_localization
    (R := k[X]) (C := Q.Chart h₁' h₂') (D := ChartOverlap Q h₁ h₂ h₁' h₂')
    (Submonoid.powers (algebraMap Q.bigradedAlgebra (Q.Chart h₁' h₂') (Q.generator h₁ * Q.generator h₂))) D]
  exact (Desingularization.FunctorialResolution.JetTubes.ChartFittingNorms.fittingIdeal_localization
    (R := k[X]) (C := Q.Chart h₁ h₂) (D := ChartOverlap Q h₁ h₂ h₁' h₂')
    (Submonoid.powers (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁' * Q.generator h₂'))) D).symm

theorem map_weightedFittingIdeal_toChartOverlap (k : Type u) [Field k] [Algebra k A] (hA : Algebra.FiniteType k A) (hSS : Q.bigradedAlgebra.FG) (s : Finset ℕ)
    (e : ℕ → K) :
    (weightedFittingIdeal k Q h₁ h₂ s e).map (toChartOverlap Q h₁ h₂ h₁' h₂') =
      (weightedFittingIdeal k Q h₁' h₂' s e).map (algebraMap (Q.Chart h₁' h₂') (ChartOverlap Q h₁ h₂ h₁' h₂')) := by
  unfold weightedFittingIdeal
  rw [ideal_map_finset_sum, ideal_map_finset_sum]
  refine Finset.sum_congr rfl (fun D _ => ?_)
  simp only [Ideal.map_mul, Ideal.map_span, Set.image_singleton]
  rw [toChartOverlap_algebraMap, toChartOverlap_chartParameter,
    map_chartFittingIdeal_toChartOverlap Q h₁ h₂ h₁' h₂' k hA hSS D]

end

section

open Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts

variable {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (0 + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, 0 + 1))

lemma gradingCoaction_algebraMap_degreeZero (v : K) : chartCoaction Q h₁ h₂ (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (degreeZeroElement Q v)) =
    algebraMap (Q.Chart h₁ h₂) (AddMonoidAlgebra (Q.Chart h₁ h₂) (ℤ × ℤ)) (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (degreeZeroElement Q v)) := by
  unfold degreeZeroElement
  split_ifs with hv
  · have h0 := chartCoaction_degreeZero_element Q h₁ h₂ (j := 0) (x := v) hv
    simp only [pow_zero, mul_one] at h0
    rw [h0, AddMonoidAlgebra.coe_algebraMap]
    rfl
  · simp

lemma map_weightedFittingIdeal_homogeneous_le (k : Type u) [Field k] [Algebra k A] [Algebra.FiniteType k A] (hFG : Q.bigradedAlgebra.FG) (s : Finset ℕ)
    (e : ℕ → K) :
    (weightedFittingIdeal k Q h₁ h₂ s e).map (chartCoaction Q h₁ h₂) ≤
      (weightedFittingIdeal k Q h₁ h₂ s e).map (algebraMap _ (AddMonoidAlgebra (Q.Chart h₁ h₂) (ℤ × ℤ))) := by
  unfold weightedFittingIdeal
  rw [ideal_map_finset_sum, ideal_map_finset_sum]
  refine ideal_finset_sum_mono _ _ _ (fun D _ => ?_)
  rw [Ideal.map_mul (chartCoaction Q h₁ h₂)
      (Ideal.span {algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (degreeZeroElement Q (e D))}),
    Ideal.map_mul (algebraMap (Q.Chart h₁ h₂) (AddMonoidAlgebra (Q.Chart h₁ h₂) (ℤ × ℤ)))
      (Ideal.span {algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (degreeZeroElement Q (e D))})]
  refine Ideal.mul_mono ?_ (map_chartCoaction_exceptional_mul_fitting_le Q h₁ h₂ k hFG D)
  rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
    gradingCoaction_algebraMap_degreeZero]

theorem map_comap_weightedFittingIdeal (k : Type u) [Field k] [Algebra k A] [Algebra.FiniteType k A] (hFG : Q.bigradedAlgebra.FG) (s : Finset ℕ)
    (e : ℕ → K) {R₀ : Type*} [CommRing R₀] (ρ : R₀ →+* Q.Chart h₁ h₂)
    (hρ : ∀ z : Q.Chart h₁ h₂, (∃ (j : ℕ) (x : K) (hx : x ∈ Q.piece (j, j)),
      z = algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂) ^ j) ↔
        z ∈ Set.range ρ) :
    Ideal.map ρ (Ideal.comap ρ (weightedFittingIdeal k Q h₁ h₂ s e)) = weightedFittingIdeal k Q h₁ h₂ s e := by
  have hu : IsUnit (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂)) :=
    IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul] at hu
  exact map_comap_eq_of_homogeneous (chartCoaction_isTorusCoaction Q h₁ h₂)
    (isUnit_firstGenerator Q h₁ h₂).unit (isUnit_of_mul_isUnit_right hu).unit
    (chartCoaction_firstGenerator Q h₁ h₂) (chartCoaction_secondGenerator Q h₁ h₂) ρ
    (fun z hz => (chartCoaction_eq_single_zero_iff Q h₁ h₂ ρ hρ z).1 hz) _
    (map_weightedFittingIdeal_homogeneous_le Q h₁ h₂ k hFG s e)

end

end

end Desingularization.FunctorialResolution.NormalizedChartCompatibility
