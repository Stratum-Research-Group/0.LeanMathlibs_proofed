import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.RemainderTerms
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightFiltration
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.MonomialGeneration
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators (mem_weightZeroPart_iff weightZeroPart_le hasWeight_congr hasWeight_mul hasWeight_pow hasWeight_zpow zpow_mem_of_isUnitIn smul_eq_coe_mul)
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']
variable {p ee : ℕ} [Fact p.Prime] {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'} (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.HomogeneousCoordinates (K' := K') p ee T E r f)

theorem mul_mem_coordinateIdealSet {a x : K''} (ha : a ∈ E) (hx : x ∈ coordinateIdealSet H) : a * x ∈ coordinateIdealSet H := by
  have := Submodule.smul_mem (Submodule.span E (Set.range H.x ∪ Set.range H.y)) (⟨a, ha⟩ : E) hx
  rwa [Subalgebra.smul_def, smul_eq_mul] at this

def weightZeroCoordinateIdeal : Ideal (weightZeroPart (K' := K') E) where
  carrier := {b | (b : K'') ∈ coordinateIdealSet H}
  add_mem' := fun ha hb => by
    simp only [Set.mem_ofPred_eq, Subalgebra.coe_add]
    exact (Submodule.span E (Set.range H.x ∪ Set.range H.y)).add_mem ha hb
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, ZeroMemClass.coe_zero]
    exact (Submodule.span E (Set.range H.x ∪ Set.range H.y)).zero_mem
  smul_mem' := fun c b hb => by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul]
    exact mul_mem_coordinateIdealSet H (weightZeroPart_le E c.2) hb

theorem coordinateMonomial_and_weight_add_single_nat (α : Fin H.s ⊕ Fin H.cc → ℕ) (i : Fin H.s ⊕ Fin H.cc) (n : ℕ) :
    coordinateMonomial H (α + Pi.single i n) = coordinateMonomial H α * coordinates H i ^ n ∧ coordinateMonomialWeight H (α + Pi.single i n) = coordinateMonomialWeight H α + n * coordinateWeight H i := by
  classical
  constructor
  · simp only [coordinateMonomial, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  · simp only [coordinateMonomialWeight, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp

theorem span_remainderTerms_le_smul (ht : Transcendental K' T) {c : K'} (hu : IsUnitIn E (algebraMap K' K'' c * T ^ r)) (hr : 0 < r)
    (D : ℕ) (hD : (H.s + H.cc) * (r - 1) < D) (l : ℤ) (P : Submodule (weightZeroPart (K' := K') E) K'')
    (hP : ∀ g ∈ E, HasWeight (K' := K') T l g → g ∈ P) :
    Submodule.span (weightZeroPart (K' := K') E) (remainderTerms H D l) ≤ weightZeroCoordinateIdeal H • P := by
  classical
  have hT := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.ne_zero_of_transcendental ht
  rw [Submodule.span_le]
  rintro g ⟨α, hα, e, heE, hew, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, r ≤ α i := by
    by_contra h
    push Not at h
    have h1 : ∑ j, α j ≤ Finset.univ.card • (r - 1) :=
      Finset.sum_le_card_nsmul _ _ _ fun j _ => Nat.le_sub_one_of_lt (h j)
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, smul_eq_mul] at h1
    omega
  set α' : Fin H.s ⊕ Fin H.cc → ℕ := Function.update α i (α i - r)
  have hαα : α = α' + Pi.single i r := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [α']; omega
    · simp [α', hj]
  obtain ⟨hmon, hwt⟩ := coordinateMonomial_and_weight_add_single_nat H α' i r
  rw [← hαα] at hmon hwt
  set u : K'' := algebraMap K' K'' c * T ^ r
  have hu0 : u ≠ 0 := hu.2.1
  have huw : HasWeight (K' := K') T r u := ⟨c, by simp [u, zpow_natCast]⟩
  set d := coordinateWeight H i
  set b : K'' := coordinates H i ^ r * u ^ (-d)
  set g' : K'' := u ^ d * coordinateMonomial H α' * e
  have hbg : coordinateMonomial H α * e = b * g' := by
    simp only [b, g', hmon, zpow_neg]
    field_simp
  have hbE : b ∈ E := E.mul_mem (E.pow_mem (coordinates_mem H i) _) (zpow_mem_of_isUnitIn hu _)
  have hbw : HasWeight (K' := K') T 0 b := hasWeight_congr (by ring) (hasWeight_mul hT (hasWeight_pow (hasWeight_coordinates H i) r) (hasWeight_zpow huw (-d)))
  have hb0 : b ∈ weightZeroPart (K' := K') E := (mem_weightZeroPart_iff (T := T)).2 ⟨hbE, hbw⟩
  have hbm : (⟨b, hb0⟩ : weightZeroPart (K' := K') E) ∈ weightZeroCoordinateIdeal H := by
    show b ∈ coordinateIdealSet H
    have hr1 : coordinates H i ^ r = coordinates H i ^ (r - 1) * coordinates H i := by
      rw [← pow_succ]; congr 1; omega
    have hb' : b = (coordinates H i ^ (r - 1) * u ^ (-d)) * coordinates H i := by
      simp only [b, hr1]; ring
    rw [hb']
    exact mul_mem_coordinateIdealSet H (E.mul_mem (E.pow_mem (coordinates_mem H i) _) (zpow_mem_of_isUnitIn hu _)) (coordinates_mem_coordinateIdealSet H i)
  have hg'E : g' ∈ E := E.mul_mem (E.mul_mem (zpow_mem_of_isUnitIn hu _) (coordinateMonomial_mem H α')) heE
  have hg'w : HasWeight (K' := K') T l g' := by
    refine hasWeight_congr ?_ (hasWeight_mul hT (hasWeight_mul hT (hasWeight_zpow huw d) (hasWeight_coordinateMonomial H hT α')) hew)
    rw [hwt]; ring
  have := Submodule.smul_mem_smul hbm (hP g' hg'E hg'w)
  rw [smul_eq_coe_mul] at this
  rw [hbg]; exact this

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.MonomialGeneration
