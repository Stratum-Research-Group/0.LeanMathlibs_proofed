import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.CotangentParameters
import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousRegularParameters
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.LargestHomogeneousSubideal
import Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.ParameterPrimes
import Desingularization.FunctorialResolution.GradedLaurentCharts.RegularParameterQuotients
import Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.SpansUpToUnits
import Desingularization.FunctorialResolution.SncCharts.Definitions
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
namespace Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.HomogeneousParameters
universe u

section

open IsLocalRing

def _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.HomogeneousSncGood : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (r : ℕ) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (hπ : π ∈ R),
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R → IsNoetherianRing R → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous π → (Ideal.span {(⟨π, hπ⟩ : R)}).IsRadical →
    (∀ (P : Ideal R) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P → (⟨π, hπ⟩ : R) ∉ P →
      IsRegularLocalRing (Localization.AtPrime P)) →
    (∀ (P : Ideal R) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P → (⟨π, hπ⟩ : R) ∈ P →
      _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime P) (Ideal.span {algebraMap R (Localization.AtPrime P) ⟨π, hπ⟩}) Fin.elim0) →
    _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.IsSncGradedChart R π (Fin.elim0 : Fin 0 → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.exists_homogeneous_associate (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) {π : R} (hπh : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) {P : Ideal R} [P.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime P)] {m : ℕ} {y : Fin m → R} (hrsp : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y)
    {S : Finset (Fin m)}
    (hrad : (Ideal.span {algebraMap R (Localization.AtPrime P) π}).radical =
      (Ideal.span {∏ j ∈ S, algebraMap R (Localization.AtPrime P) (y j)}).radical) {j : Fin m} (hj : j ∈ S) :
    ∃ h : R, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∧ Ideal.span {algebraMap R (Localization.AtPrime P) h} =
      Ideal.span {algebraMap R (Localization.AtPrime P) (y j)} := by
  classical
  have hp : (Ideal.span {algebraMap R (Localization.AtPrime P) (y j)}).IsPrime := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.span_parameter_isPrime hrsp j
  have hqP := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.comap_span_parameter_le hrsp j
  have hle0 : Ideal.span {∏ i ∈ S, algebraMap R (Localization.AtPrime P) (y i)} ≤
      Ideal.span {algebraMap R (Localization.AtPrime P) (y j)} :=
    Ideal.span_singleton_le_span_singleton.2
      (Finset.dvd_prod_of_mem (fun i => algebraMap R (Localization.AtPrime P) (y i)) hj)
  have hπp : algebraMap R (Localization.AtPrime P) π ∈ Ideal.span {algebraMap R (Localization.AtPrime P) (y j)} := by
    have h1 : algebraMap R (Localization.AtPrime P) π ∈
        (Ideal.span {algebraMap R (Localization.AtPrime P) π}).radical :=
      Ideal.le_radical (Ideal.mem_span_singleton_self _)
    rw [hrad] at h1
    obtain ⟨n, hn⟩ := h1
    exact hp.mem_of_pow_mem n (hle0 hn)
  have hqprime : ((Ideal.span {algebraMap R (Localization.AtPrime P) (y j)}).comap
      (algebraMap R (Localization.AtPrime P))).IsPrime := Ideal.comap_isPrime _ _
  have hqsP := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.largestHomogeneousSubideal_isPrime hR hqprime
  have hqsH := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.isHomogeneousIdeal_largestHomogeneousSubideal hR ((Ideal.span {algebraMap R (Localization.AtPrime P) (y j)}).comap
      (algebraMap R (Localization.AtPrime P)))
  have hqsq := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.largestHomogeneousSubideal_le hR ((Ideal.span {algebraMap R (Localization.AtPrime P) (y j)}).comap
      (algebraMap R (Localization.AtPrime P)))
  obtain ⟨n0, hn0⟩ := hπh
  have hπqs := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_largestHomogeneousSubideal hR hn0 (show π ∈ (Ideal.span {algebraMap R (Localization.AtPrime P) (y j)}).comap
      (algebraMap R (Localization.AtPrime P)) from hπp)
  have hdisj : Disjoint (P.primeCompl : Set R) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.largestHomogeneousSubideal hR ((Ideal.span {algebraMap R (Localization.AtPrime P) (y j)}).comap
      (algebraMap R (Localization.AtPrime P))) : Set R) :=
    Set.disjoint_left.2 fun x hx hxq => hx (hqP (hqsq hxq))
  have hqsL := IsLocalization.isPrime_of_isPrime_disjoint P.primeCompl (Localization.AtPrime P) _ hqsP hdisj
  have hle := Ideal.map_le_iff_le_comap.2 hqsq
  have hπL := Ideal.mem_map_of_mem (algebraMap R (Localization.AtPrime P)) hπqs
  have hprodL : ∏ i ∈ S, algebraMap R (Localization.AtPrime P) (y i) ∈
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.largestHomogeneousSubideal hR ((Ideal.span {algebraMap R (Localization.AtPrime P) (y j)}).comap
        (algebraMap R (Localization.AtPrime P)))).map (algebraMap R (Localization.AtPrime P)) := by
    have h1 : ∏ i ∈ S, algebraMap R (Localization.AtPrime P) (y i) ∈
        (Ideal.span {∏ i ∈ S, algebraMap R (Localization.AtPrime P) (y i)}).radical :=
      Ideal.le_radical (Ideal.mem_span_singleton_self _)
    rw [← hrad] at h1
    obtain ⟨n, hn⟩ := h1
    exact hqsL.mem_of_pow_mem n ((Ideal.span_le.2 (Set.singleton_subset_iff.2 hπL)) hn)
  obtain ⟨i, hiS, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hqsL)).1 hprodL
  have hij : i = j := by
    by_contra hne
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.parameter_not_mem_span_other hrsp (a := j) (b := i) (Ne.symm hne) (hle hi)
  rw [hij] at hi
  have heq := le_antisymm (Ideal.span_le.2 (Set.singleton_subset_iff.2 hi)) hle
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneousIdeal_eq_span_homogeneous R hR _ hqsH, Ideal.map_span] at heq
  obtain ⟨x, ⟨h, ⟨-, hhh⟩, rfl⟩, hx⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.exists_mem_span_singleton_eq (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.parameter_ne_zero hrsp j) heq
  exact ⟨h, hhh, hx⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.exists_homogeneous_parameters (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (hN : IsNoetherianRing R) {π : R} (hπh : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
    (hrad : (Ideal.span {π}).IsRadical) {P : Ideal R} [P.IsPrime] (hP : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P)
    [IsRegularLocalRing (Localization.AtPrime P)] {m : ℕ} {y0 : Fin m → R} (hrsp : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y0)
    {S : Finset (Fin m)}
    (hrad0 : (Ideal.span {algebraMap R (Localization.AtPrime P) π}).radical =
      (Ideal.span {∏ j ∈ S, algebraMap R (Localization.AtPrime P) (y0 j)}).radical) :
    ∃ (d : ℕ) (y : Fin d → R) (S' : Finset (Fin d)), (∀ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y ∧
      Ideal.span {algebraMap R (Localization.AtPrime P) π} =
        Ideal.span {algebraMap R (Localization.AtPrime P) (∏ j ∈ S', y j)} := by
  classical
  have hh := fun j (hj : j ∈ S) => _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.exists_homogeneous_associate hR hπh hrsp hrad0 hj
  choose h hhh hhs using hh
  let y1 : Fin m → R := fun j => if hj : j ∈ S then h j hj else y0 j
  have hy1 : ∀ j, Ideal.span {algebraMap R (Localization.AtPrime P) (y1 j)} =
      Ideal.span {algebraMap R (Localization.AtPrime P) (y0 j)} := fun j => by
    by_cases hj : j ∈ S
    · simp only [y1, dif_pos hj]; exact hhs j hj
    · simp only [y1, dif_neg hj]
  have hrsp1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y1 :=
    ⟨(_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.span_range_eq_of_span_eq (w := fun j => algebraMap R (Localization.AtPrime P) (y1 j))
      (z := fun j => algebraMap R (Localization.AtPrime P) (y0 j)) hy1).trans hrsp.1, hrsp.2⟩
  have hprod := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.span_prod_eq_of_span_eq (w := fun j => algebraMap R (Localization.AtPrime P) (y1 j))
      (z := fun j => algebraMap R (Localization.AtPrime P) (y0 j)) hy1 S
  have hπspan : Ideal.span {algebraMap R (Localization.AtPrime P) π} =
      Ideal.span {∏ j ∈ S, algebraMap R (Localization.AtPrime P) (y1 j)} := by
    have e1 : Ideal.span {algebraMap R (Localization.AtPrime P) π} =
        (Ideal.span {π}).map (algebraMap R (Localization.AtPrime P)) := by
      rw [Ideal.map_span, Set.image_singleton]
    have e2 : (Ideal.span {algebraMap R (Localization.AtPrime P) π}).radical =
        Ideal.span {algebraMap R (Localization.AtPrime P) π} := by
      rw [e1, ← IsLocalization.map_radical P.primeCompl (Localization.AtPrime P), hrad.radical]
    rw [← e2, hrad0, _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.radical_span_prod_parameters hrsp S]
    exact hprod.symm
  let e : Fin S.card → R := fun i => y1 (S.equivFin.symm i)
  have he : ∀ i, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (e i : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := fun i => by
    have hi := (S.equivFin.symm i).2
    simp only [e, y1, dif_pos hi]
    exact hhh _ hi
  have hex : ∃ (d : ℕ) (y : Fin d → R) (σ : Fin S.card → Fin d), Function.Injective σ ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y ∧
      ∀ i, y (σ i) = e i :=
    ⟨m, y1, fun i => (S.equivFin.symm i : Fin m), Subtype.val_injective.comp S.equivFin.symm.injective,
      hrsp1, fun i => rfl⟩
  obtain ⟨d, y, σ, hσ, hrspy, hyσ, hyh⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.exists_homogeneous_regularParameters_extending k K r R hR hN P hP inferInstance S.card e he hex
  refine ⟨d, y, Finset.univ.map ⟨σ, hσ⟩, hyh, hrspy, ?_⟩
  rw [hπspan, map_prod, Finset.prod_map]
  refine congrArg (fun x => Ideal.span {x}) ?_
  have h2 : ∏ j ∈ S, algebraMap R (Localization.AtPrime P) (y1 j) =
      ∏ i : Fin S.card, algebraMap R (Localization.AtPrime P) (y1 (S.equivFin.symm i)) := by
    rw [← Finset.prod_coe_sort S]
    exact Fintype.prod_equiv S.equivFin _ _ (fun x => by simp)
  rw [h2]
  refine Finset.prod_congr rfl fun i _ => ?_
  show _ = algebraMap R (Localization.AtPrime P) (y (σ i))
  rw [hyσ i]

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.forall_homogeneous_snc_good : _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.HomogeneousSncGood.{u} := by
  intro k K _ _ _ r R π hπ hR hN hπh hrad hreg hsnc
  refine ⟨hR, hN, hπ, hπh, fun i => i.elim0, fun P _ hP => ?_⟩
  have key : IsRegularLocalRing (Localization.AtPrime P) ∧ ∃ (m : ℕ) (y0 : Fin m → R) (S : Finset (Fin m)),
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y0 ∧ (Ideal.span {algebraMap R (Localization.AtPrime P) ⟨π, hπ⟩}).radical =
        (Ideal.span {∏ j ∈ S, algebraMap R (Localization.AtPrime P) (y0 j)}).radical := by
    by_cases hπP : (⟨π, hπ⟩ : R) ∈ P
    · have hs := hsnc P hP hπP
      obtain ⟨_, m, z, hz, hdim, S, -, hradz, -⟩ := hs
      have := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isRegularLocalRing_of_parameters z hz hdim
      obtain ⟨y0, hy0⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.exists_lift_up_to_units z
      exact ⟨this, m, y0, S, ⟨(_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.span_range_eq_of_associated hy0).trans hz, hdim⟩,
        hradz.trans (congrArg Ideal.radical (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.span_prod_eq_of_associated hy0 S).symm)⟩
    · have := hreg P hP hπP
      obtain ⟨d, t, -, -, -, ht, hdim⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.exists_regularParameters_extending
        (Subtype.val : maximalIdeal (Localization.AtPrime P) → Localization.AtPrime P) (fun x => x.2)
        (by rw [Subtype.range_val]; exact Ideal.span_eq _)
        (Fin.elim0 : Fin 0 → maximalIdeal (Localization.AtPrime P)) (linearIndependent_empty_type)
      obtain ⟨y0, hy0⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.exists_lift_up_to_units (fun j => ((t j : maximalIdeal (Localization.AtPrime P)) : Localization.AtPrime P))
      refine ⟨this, d, y0, ∅, ⟨(_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.span_range_eq_of_associated hy0).trans ht, hdim⟩, ?_⟩
      have hu : IsUnit (algebraMap R (Localization.AtPrime P) ⟨π, hπ⟩) :=
        (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime P) P _).2 hπP
      rw [Finset.prod_empty, Ideal.span_singleton_eq_top.2 hu, Ideal.span_singleton_one]
  obtain ⟨hregL, m, y0, S, hrsp, hrad0⟩ := key
  obtain ⟨d, y, S', hyh, hrspy, hspan⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.exists_homogeneous_parameters hR hN hπh hrad hP hrsp hrad0
  refine ⟨hregL, d, y, S', hyh, hrspy, fun _ => ?_, fun i => i.1.elim0, fun i => i.1.elim0,
    fun i => i.1.elim0, fun i => i.1.elim0⟩
  rw [hspan, map_prod]

end

end Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.HomogeneousParameters
