import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LocalizedQuotientModel
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayCharts
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace LocalizedQuotientPresentation
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem exists_common_denominator {A R : Subalgebra Λ K} (hloc : IsLocalizationOf A R) {ι : Type} [Fintype ι] (x : ι → K) (hx : ∀ i, x i ∈ R) :
    ∃ s ∈ A, IsUnitIn R s ∧ ∀ i, x i ∈ away A s := by
  classical
  choose a ha b hb hbu hab using fun i => hloc.2 (x i) (hx i)
  refine ⟨∏ i, b i, prod_mem fun i _ => hb i, ?_, fun i => ?_⟩
  · exact Finset.prod_induction _ (IsUnitIn R) (fun _ _ h1 h2 => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.mul h1 h2)
      ⟨R.one_mem, one_ne_zero, by simp⟩ fun i _ => hbu i
  · have hs : ∏ j, b j = b i * ∏ j ∈ Finset.univ.erase i, b j :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have hb0 : ∀ j, b j ≠ 0 := fun j => (hbu j).2.1
    have hP0 : ∏ j ∈ Finset.univ.erase i, b j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hb0 j
    have hbi := hb0 i
    have e : x i = (a i * ∏ j ∈ Finset.univ.erase i, b j) * (∏ j, b j)⁻¹ := by
      rw [hab i, hs]; field_simp
    rw [e]
    exact mul_mem (AwayLocalization.le_away A _ (mul_mem (ha i) (prod_mem fun j _ => hb j))) (AwayLocalization.inv_mem_away A _)

theorem away_le_away_mul {A : Subalgebra Λ K} {s b : K} (hb : b ∈ A) (h0 : s * b ≠ 0) : away A s ≤ away A (s * b) := by
  refine AwayLocalization.away_le (AwayLocalization.le_away A _) ?_
  have hb0 : b ≠ 0 := right_ne_zero_of_mul h0
  have e : s⁻¹ = b * (s * b)⁻¹ := by rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hb0, mul_one]
  rw [e]; exact Subalgebra.mul_mem _ (AwayLocalization.le_away A _ hb) (AwayLocalization.inv_mem_away A _)

noncomputable def awayQuotientMapOfLe (A : Subalgebra Λ K) {s t e : K} (hle : away A s ≤ away A t) (he : e ∈ away A s) :
    away A s ⧸ Ideal.span {(⟨e, he⟩ : away A s)} →+* away A t ⧸ Ideal.span {(⟨e, hle he⟩ : away A t)} :=
  Ideal.quotientMap _ (Subalgebra.inclusion hle).toRingHom (by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_comap.mpr (Ideal.subset_span rfl))

theorem awayQuotientMapOfLe_mk (A : Subalgebra Λ K) {s t e : K} (hle : away A s ≤ away A t) (he : e ∈ away A s) (x : away A s) :
    awayQuotientMapOfLe A hle he (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (Subalgebra.inclusion hle x) :=
  Ideal.quotientMap_mk

theorem mul_pow_mem_away_of_mul_pow_mul_mem {A : Subalgebra Λ K} {s b y : K} (hs0 : s ≠ 0) (m : ℕ) (hm : (s * b) ^ m * y ∈ A) :
    y * b ^ m ∈ away A s := by
  have h1 : s ^ m * (s⁻¹) ^ m = 1 := by rw [← mul_pow, mul_inv_cancel₀ hs0, one_pow]
  have e : y * b ^ m = ((s * b) ^ m * y) * (s⁻¹) ^ m := by linear_combination (-(y * b ^ m)) * h1
  rw [e]; exact mul_mem (AwayLocalization.le_away A _ hm) (pow_mem (AwayLocalization.inv_mem_away A _) m)

theorem isLocalization_away_awayQuotientMapOfLe (A : Subalgebra Λ K) {s b e : K} (hs : s ∈ A) (hb : b ∈ A) (h0 : s * b ≠ 0) (he : e ∈ away A s) :
    @IsLocalization.Away _ _ (Ideal.Quotient.mk (Ideal.span {(⟨e, he⟩ : away A s)}) ⟨b, AwayLocalization.le_away A s hb⟩) _ _
      (awayQuotientMapOfLe A (away_le_away_mul hb h0) he).toAlgebra := by
  letI := (awayQuotientMapOfLe A (away_le_away_mul hb h0) he).toAlgebra
  have hs0 : s ≠ 0 := left_ne_zero_of_mul h0
  have hb0 : b ≠ 0 := right_ne_zero_of_mul h0
  have hsbA : s * b ∈ A := A.mul_mem hs hb
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · rintro ⟨_, m, rfl⟩
    show IsUnit (awayQuotientMapOfLe A (away_le_away_mul hb h0) he
      ((Ideal.Quotient.mk (Ideal.span {(⟨e, he⟩ : away A s)}) (⟨b, AwayLocalization.le_away A s hb⟩ : away A s)) ^ m))
    rw [map_pow, awayQuotientMapOfLe_mk]
    refine IsUnit.pow m ?_
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ ⟨s * (s * b)⁻¹,
      mul_mem (AwayLocalization.le_away A _ hs) (AwayLocalization.inv_mem_away A _)⟩) ?_
    rw [← map_mul, ← map_one (Ideal.Quotient.mk _)]
    exact congrArg _ (Subtype.ext (by show b * (s * (s * b)⁻¹) = 1; field_simp))
  · intro z
    obtain ⟨⟨y, hy⟩, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨m, hm⟩ := (AwayLocalization.mem_away_iff hsbA h0).1 hy
    refine ⟨(Ideal.Quotient.mk _ ⟨y * b ^ m, mul_pow_mem_away_of_mul_pow_mul_mem hs0 m hm⟩,
      ⟨(Ideal.Quotient.mk _ ⟨b, AwayLocalization.le_away A s hb⟩) ^ m, m, rfl⟩), ?_⟩
    show _ * awayQuotientMapOfLe A _ he (Ideal.Quotient.mk _ ⟨b, _⟩ ^ m) = awayQuotientMapOfLe A _ he (Ideal.Quotient.mk _ ⟨y * b ^ m, _⟩)
    rw [← map_pow, awayQuotientMapOfLe_mk, awayQuotientMapOfLe_mk, ← map_mul]
    exact congrArg _ (Subtype.ext (by simp))
  · intro x y hxy
    obtain ⟨⟨x0, hx0⟩, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨⟨y0, hy0⟩, rfl⟩ := Ideal.Quotient.mk_surjective y
    change awayQuotientMapOfLe A _ he _ = awayQuotientMapOfLe A _ he _ at hxy
    rw [awayQuotientMapOfLe_mk, awayQuotientMapOfLe_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hxy
    obtain ⟨⟨w, hw⟩, hw'⟩ := hxy
    obtain ⟨m, hm⟩ := (AwayLocalization.mem_away_iff hsbA h0).1 hw
    refine ⟨⟨(Ideal.Quotient.mk _ ⟨b, AwayLocalization.le_away A s hb⟩) ^ m, m, rfl⟩, ?_⟩
    show Ideal.Quotient.mk (Ideal.span {(⟨e, he⟩ : away A s)}) (⟨b, AwayLocalization.le_away A s hb⟩ : away A s) ^ m *
        Ideal.Quotient.mk (Ideal.span {(⟨e, he⟩ : away A s)}) (⟨x0, hx0⟩ : away A s) =
      Ideal.Quotient.mk (Ideal.span {(⟨e, he⟩ : away A s)}) (⟨b, AwayLocalization.le_away A s hb⟩ : away A s) ^ m *
        Ideal.Quotient.mk (Ideal.span {(⟨e, he⟩ : away A s)}) (⟨y0, hy0⟩ : away A s)
    rw [← map_pow, ← map_mul, ← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton']
    refine ⟨⟨w * b ^ m, mul_pow_mem_away_of_mul_pow_mul_mem hs0 m hm⟩, ?_⟩
    apply Subtype.ext
    have h1 := congrArg Subtype.val hw'
    simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_pow] at h1 ⊢
    show w * b ^ m * e = b ^ m * x0 - b ^ m * y0
    have h2 : w * e = x0 - y0 := h1
    linear_combination b ^ m * h2

end
end LocalizedQuotientPresentation
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
