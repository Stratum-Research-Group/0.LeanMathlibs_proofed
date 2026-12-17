import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousRegularParameters
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.LargestHomogeneousSubideal
import Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.ParameterPrimes
import Desingularization.FunctorialResolution.GradedLaurentCharts.RegularParameterQuotients
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
namespace Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.SpansUpToUnits
universe u

section

open IsLocalRing

section

section

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsDomain A]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.exists_mem_span_singleton_eq {g : A} (hg : g ≠ 0) {G : Set A} (h : Ideal.span {g} = Ideal.span G) :
    ∃ x ∈ G, Ideal.span {x} = Ideal.span {g} := by
  classical
  have hgG : g ∈ Submodule.span A G := by
    show g ∈ Ideal.span G
    rw [← h]; exact Ideal.mem_span_singleton_self g
  obtain ⟨n, f, x, hsum⟩ := Submodule.mem_span_set'.1 hgG
  have hb : ∀ i, ∃ b : A, b * g = (x i : A) := fun i => by
    have : (x i : A) ∈ Ideal.span {g} := by rw [h]; exact Ideal.subset_span (x i).2
    exact Ideal.mem_span_singleton'.1 this
  choose b hb using hb
  have hone : ∑ i, f i * b i = 1 := by
    have e1 : (∑ i, f i * b i) * g = 1 * g := by
      rw [Finset.sum_mul, one_mul]
      conv_rhs => rw [← hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_eq_mul, ← hb i]; ring
    exact mul_right_cancel₀ hg e1
  have hex : ∃ i, f i * b i ∉ maximalIdeal A := by
    by_contra hne
    have hne' : ∀ i, f i * b i ∈ maximalIdeal A := fun i => not_not.1 fun h' => hne ⟨i, h'⟩
    have : (1 : A) ∈ maximalIdeal A := hone ▸ Ideal.sum_mem _ fun i _ => hne' i
    exact (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).2 this)
  obtain ⟨i, hi⟩ := hex
  have hu : IsUnit (b i) := isUnit_of_mul_isUnit_right (not_not.1 ((mem_maximalIdeal _).not.1 hi))
  refine ⟨x i, (x i).2, ?_⟩
  rw [← hb i]
  exact Ideal.span_singleton_mul_left_unit hu g

end

section

variable {S : Type u} [CommRing S] {P : Ideal S} [P.IsPrime]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.exists_lift_up_to_units {m : ℕ} (z : Fin m → Localization.AtPrime P) :
    ∃ y : Fin m → S, ∀ j, ∃ w : (Localization.AtPrime P)ˣ, algebraMap S _ (y j) = w * z j := by
  have h := fun j => IsLocalization.mk'_surjective P.primeCompl (z j)
  choose p hp using h
  refine ⟨fun j => (p j).1, fun j => ⟨(IsLocalization.map_units (Localization.AtPrime P) (p j).2).unit, ?_⟩⟩
  rw [IsUnit.unit_spec, ← hp j]
  exact (IsLocalization.mk'_spec' (Localization.AtPrime P) (p j).1 (p j).2).symm

variable {B : Type u} [CommRing B]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.span_range_eq_of_associated {m : ℕ} {w z : Fin m → B} (h : ∀ j, ∃ u : Bˣ, w j = u * z j) :
    Ideal.span (Set.range w) = Ideal.span (Set.range z) := by
  choose u hu using h
  apply le_antisymm
  · rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩
    rw [hu j]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  · rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩
    have : z j = ((u j)⁻¹ : Bˣ) * w j := by rw [hu j, ← mul_assoc, Units.inv_mul, one_mul]
    rw [this]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.span_prod_eq_of_associated {m : ℕ} {w z : Fin m → B} (h : ∀ j, ∃ u : Bˣ, w j = u * z j) (T : Finset (Fin m)) :
    Ideal.span {∏ j ∈ T, w j} = Ideal.span {∏ j ∈ T, z j} := by
  choose u hu using h
  have : ∏ j ∈ T, w j = ((∏ j ∈ T, u j : Bˣ) : B) * ∏ j ∈ T, z j := by
    rw [Units.coe_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => hu j
  rw [this]
  exact Ideal.span_singleton_mul_left_unit (Units.isUnit _) _

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.span_prod_eq_of_span_eq {ι : Type*} {w z : ι → B} (h : ∀ j, Ideal.span {w j} = Ideal.span {z j}) (T : Finset ι) :
    Ideal.span {∏ j ∈ T, w j} = Ideal.span {∏ j ∈ T, z j} := by
  rw [← Ideal.prod_span_singleton, ← Ideal.prod_span_singleton]
  exact Finset.prod_congr rfl fun j _ => h j

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.span_range_eq_of_span_eq {ι : Type*} {w z : ι → B} (h : ∀ j, Ideal.span {w j} = Ideal.span {z j}) :
    Ideal.span (Set.range w) = Ideal.span (Set.range z) := by
  apply le_antisymm
  · rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩
    have : w j ∈ Ideal.span {z j} := by rw [← h j]; exact Ideal.mem_span_singleton_self _
    exact (Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_range_self j))) this
  · rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩
    have : z j ∈ Ideal.span {w j} := by rw [h j]; exact Ideal.mem_span_singleton_self _
    exact (Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_range_self j))) this

variable [IsRegularLocalRing (Localization.AtPrime P)] {d : ℕ} {y : Fin d → S}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.mem_span_prod_of_mem_span_parameters (hrsp : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y) (T : Finset (Fin d)) :
    ∀ x : Localization.AtPrime P, (∀ j ∈ T, x ∈ Ideal.span {algebraMap S _ (y j)}) →
      x ∈ Ideal.span {∏ j ∈ T, algebraMap S (Localization.AtPrime P) (y j)} := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro x _
    rw [Finset.prod_empty, Ideal.span_singleton_one]; exact Submodule.mem_top
  | insert a T ha ih =>
    intro x hx
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (ih x fun j hj => hx j (Finset.mem_insert_of_mem hj))
    have hxa := hx a (Finset.mem_insert_self a T)
    have hp := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.span_parameter_isPrime hrsp a
    rw [← hc] at hxa
    rcases hp.mem_or_mem hxa with h | h
    · obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 h
      rw [Finset.prod_insert ha]
      exact Ideal.mem_span_singleton'.2 ⟨e, by rw [← hc, ← he]; ring⟩
    · exfalso
      obtain ⟨t, htT, ht⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hp)).1 h
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.parameter_not_mem_span_other hrsp (a := a) (b := t) (fun h' => ha (by rw [h']; exact htT)) ht

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.radical_span_prod_parameters (hrsp : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y) (T : Finset (Fin d)) :
    (Ideal.span {∏ j ∈ T, algebraMap S (Localization.AtPrime P) (y j)}).radical =
      Ideal.span {∏ j ∈ T, algebraMap S (Localization.AtPrime P) (y j)} := by
  apply le_antisymm _ Ideal.le_radical
  intro x hx
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.mem_span_prod_of_mem_span_parameters hrsp T x fun j hj => ?_
  obtain ⟨n, hn⟩ := hx
  have hp := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.span_parameter_isPrime hrsp j
  have hle : Ideal.span {∏ i ∈ T, algebraMap S (Localization.AtPrime P) (y i)} ≤
      Ideal.span {algebraMap S (Localization.AtPrime P) (y j)} :=
    Ideal.span_singleton_le_span_singleton.2
      (Finset.dvd_prod_of_mem (fun i => algebraMap S (Localization.AtPrime P) (y i)) hj)
  exact hp.mem_of_pow_mem n (hle hn)

end

end

end

end Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.SpansUpToUnits
