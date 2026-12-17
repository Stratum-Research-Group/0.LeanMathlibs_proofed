import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.HomogeneousComponents
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialChartParameters
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialCharts
namespace Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartProducts.QuotientProducts
open IsLocalRing

universe u

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartProducts.span_algebraMap_incl_eq (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Z : Ideal R) (c : K) (n : Fin r → ℤ) (Q : Ideal (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n))
    [Q.IsPrime] (a b : R)
    (h : Ideal.span {(algebraMap R (Localization.AtPrime (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n))) a)} =
      Ideal.span {(algebraMap R (Localization.AtPrime (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n))) b)}) :
    Ideal.span {(algebraMap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) (Localization.AtPrime Q) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n a))} =
      Ideal.span {(algebraMap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) (Localization.AtPrime Q) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n b))} := by
  have h2 := congrArg (Ideal.map (Localization.localRingHom (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n)) Q
    (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n : R →+* _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) rfl)) h
  have e1 := Localization.localRingHom_to_map (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n)) Q (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n : R →+* _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) rfl a
  have e2 := Localization.localRingHom_to_map (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n)) Q (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n : R →+* _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) rfl b
  rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton, e1, e2] at h2
  exact h2

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartProducts.inclusion_eq_quotient_mul (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Z : Ideal R) {c : K} (n : Fin r → ℤ) (hc : c ≠ 0)
    (hg : (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) {x : R} (hx : x ∈ Z) :
    _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n x = _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartQuotient R Z c n hx * _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n ⟨_, hg⟩ := by
  apply Subtype.ext
  show (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n * AddMonoidAlgebra.single n c
  rw [mul_assoc, mul_comm (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n), _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.single_mul_monomialInverse hc, mul_one]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartProducts.algebraMap_prod_eq_prod_quotients_mul_pow (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Z : Ideal R) {c : K} (n : Fin r → ℤ) (hc : c ≠ 0)
    (hg : (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (Q : Ideal (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n)) [Q.IsPrime] {d : ℕ}
    (y' : Fin d → R) (S : Finset (Fin d)) (s : ℕ) (hS : S.card = s) (ε : Fin d ≃ Fin d)
    (hε : ∀ j, ε j ∈ S ↔ j.val < s) (hZ' : ∀ j : Fin d, j.val < s → y' (ε j) ∈ Z) :
    algebraMap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) (Localization.AtPrime Q) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n (∏ m ∈ S, y' m)) =
      (∏ j ∈ Finset.univ.filter (fun j : Fin d => j.val < s),
        (if h : j.val < s then algebraMap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) (Localization.AtPrime Q) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartQuotient R Z c n (hZ' j h)) else 1)) *
      algebraMap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) (Localization.AtPrime Q) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n ⟨_, hg⟩) ^ s := by
  have hst : ∀ j, j ∈ Finset.univ.filter (fun j : Fin d => j.val < s) ↔ ε j ∈ S := by
    intro j; rw [Finset.mem_filter, hε]; simp
  have hcard : (Finset.univ.filter (fun j : Fin d => j.val < s)).card = s := by
    exact (Finset.card_equiv ε hst).trans hS
  rw [map_prod, map_prod]
  rw [← Finset.prod_equiv ε hst (fun j _ => rfl)]
  have hpow : algebraMap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) (Localization.AtPrime Q) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n ⟨_, hg⟩) ^ s =
      ∏ j ∈ Finset.univ.filter (fun j : Fin d => j.val < s),
        algebraMap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) (Localization.AtPrime Q) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n ⟨_, hg⟩) := by
    rw [Finset.prod_const, hcard]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun j hj => ?_)
  have hj' : j.val < s := (Finset.mem_filter.1 hj).2
  rw [dif_pos hj', _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartProducts.inclusion_eq_quotient_mul R Z n hc hg (hZ' j hj'), map_mul]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartProducts.isUnit_finset_prod {L : Type u} [CommRing L] {ι : Type} (T : Finset ι) (f : ι → L) (h : ∀ j ∈ T, IsUnit (f j)) :
    IsUnit (∏ j ∈ T, f j) :=
  Finset.prod_induction f IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one h

open Classical in
theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartProducts.associated_prod_quotients (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Z : Ideal R) {c : K} (n : Fin r → ℤ)
    (hg : (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (Q : Ideal (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n)) [Q.IsPrime] {d : ℕ}
    (y' : Fin d → R) (s : ℕ) (ε : Fin d ≃ Fin d) (i0 : Fin d) (hi0 : i0.val < s)
    (hZ' : ∀ j : Fin d, j.val < s → y' (ε j) ∈ Z) (hi0Q : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartQuotient R Z c n (hZ' i0 hi0) ∉ Q) :
    Associated
      (∏ j ∈ Finset.univ.filter (fun j : Fin d => j.val < s),
        (if h : j.val < s then algebraMap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) (Localization.AtPrime Q) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartQuotient R Z c n (hZ' j h)) else 1))
      (algebraMap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) (Localization.AtPrime Q)
        (∏ j ∈ Finset.univ.filter (fun j => _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R Z c n hg y' ε s i0 hZ' j ∈ Q ∧ j.val < s ∧ j ≠ i0),
          _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R Z c n hg y' ε s i0 hZ' j)) := by
  set T := Finset.univ.filter (fun j : Fin d => j.val < s) with hT
  set D : Fin d → Localization.AtPrime Q := fun j =>
    if h : j.val < s then algebraMap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) (Localization.AtPrime Q) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartQuotient R Z c n (hZ' j h)) else 1 with hD
  have hi0T : i0 ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi0⟩
  rw [← Finset.mul_prod_erase T D hi0T]
  have hDG : ∏ j ∈ T.erase i0, D j =
      ∏ j ∈ T.erase i0, algebraMap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) (Localization.AtPrime Q) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R Z c n hg y' ε s i0 hZ' j) := by
    refine Finset.prod_congr rfl (fun j hj => ?_)
    have hj1 := Finset.ne_of_mem_erase hj
    have hj2 : j.val < s := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hj)).2
    have hG : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R Z c n hg y' ε s i0 hZ' j = _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartQuotient R Z c n (hZ' j hj2) := by
      rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters, dif_pos ⟨hj2, hj1⟩]
    simp only [hD, dif_pos hj2, hG]
  rw [hDG, ← Finset.prod_filter_mul_prod_filter_not (T.erase i0)
    (fun j => _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R Z c n hg y' ε s i0 hZ' j ∈ Q)]
  have hSb : (T.erase i0).filter (fun j => _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R Z c n hg y' ε s i0 hZ' j ∈ Q) =
      Finset.univ.filter (fun j => _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R Z c n hg y' ε s i0 hZ' j ∈ Q ∧ j.val < s ∧ j ≠ i0) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, hT, Finset.mem_univ, true_and]
    tauto
  rw [hSb, map_prod]
  have hu1 : IsUnit (D i0) := by
    simp only [hD, dif_pos hi0]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff _ Q _).2 hi0Q
  have hu2 : IsUnit (∏ j ∈ (T.erase i0).filter (fun j => _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R Z c n hg y' ε s i0 hZ' j ∉ Q),
      algebraMap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) (Localization.AtPrime Q) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R Z c n hg y' ε s i0 hZ' j)) :=
    _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartProducts.isUnit_finset_prod _ _ (fun j hj => (IsLocalization.AtPrime.isUnit_to_map_iff _ Q _).2 (Finset.mem_filter.1 hj).2)
  have e : D i0 * ((∏ j ∈ Finset.univ.filter (fun j => _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R Z c n hg y' ε s i0 hZ' j ∈ Q ∧ j.val < s ∧ j ≠ i0),
      algebraMap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) (Localization.AtPrime Q) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R Z c n hg y' ε s i0 hZ' j)) *
      ∏ j ∈ (T.erase i0).filter (fun j => _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R Z c n hg y' ε s i0 hZ' j ∉ Q),
      algebraMap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) (Localization.AtPrime Q) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R Z c n hg y' ε s i0 hZ' j)) =
      (D i0 * ∏ j ∈ (T.erase i0).filter (fun j => _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R Z c n hg y' ε s i0 hZ' j ∉ Q),
        algebraMap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) (Localization.AtPrime Q) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R Z c n hg y' ε s i0 hZ' j)) *
      ∏ j ∈ Finset.univ.filter (fun j => _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R Z c n hg y' ε s i0 hZ' j ∈ Q ∧ j.val < s ∧ j ≠ i0),
        algebraMap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) (Localization.AtPrime Q) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R Z c n hg y' ε s i0 hZ' j) := by ring
  rw [e]
  exact associated_unit_mul_left _ _ (hu1.mul hu2)

end

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

open Classical in
theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.span_prod_monomialChartParameters (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Z : Ideal R) {c : K} (n : Fin r → ℤ) (hc : c ≠ 0)
    (hg : (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (Q : Ideal (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n)) [Q.IsPrime] {d : ℕ}
    (y' : Fin d → R) (S : Finset (Fin d)) (s : ℕ) (hS : S.card = s) (ε : Fin d ≃ Fin d)
    (hε : ∀ j, ε j ∈ S ↔ j.val < s) (i0 : Fin d) (hi0 : i0.val < s)
    (hZ' : ∀ j : Fin d, j.val < s → y' (ε j) ∈ Z) (hi0Q : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartQuotient R Z c n (hZ' i0 hi0) ∉ Q)
    (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (hπR : π ∈ R)
    (hπS : Ideal.span {(algebraMap R (Localization.AtPrime (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n))) ⟨π, hπR⟩)} =
      Ideal.span {(algebraMap R (Localization.AtPrime (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n))) (∏ j ∈ S, y' j))})
    (π' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (hπ' : π' ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) (hπ'e : π' * (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ s = π) :
    Ideal.span {(algebraMap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) (Localization.AtPrime Q) ⟨π', hπ'⟩)} =
      Ideal.span {(algebraMap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) (Localization.AtPrime Q)
        (∏ j ∈ Finset.univ.filter (fun j => _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R Z c n hg y' ε s i0 hZ' j ∈ Q ∧ j.val < s ∧ j ≠ i0),
          _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R Z c n hg y' ε s i0 hZ' j))} := by
  have h1 := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartProducts.span_algebraMap_incl_eq R Z c n Q ⟨π, hπR⟩ (∏ j ∈ S, y' j) hπS
  have hπi : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n ⟨π, hπR⟩ = ⟨π', hπ'⟩ * _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n ⟨_, hg⟩ ^ s := Subtype.ext hπ'e.symm
  rw [hπi, map_mul, map_pow, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartProducts.algebraMap_prod_eq_prod_quotients_mul_pow R Z n hc hg Q y' S s hS ε hε hZ'] at h1
  have hg0 : algebraMap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) (Localization.AtPrime Q) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n ⟨_, hg⟩) ^ s ≠ 0 := by
    refine pow_ne_zero _ ?_
    intro h0
    have h0' := IsLocalization.injective (Localization.AtPrime Q) Q.primeCompl_le_nonZeroDivisors
      (h0.trans (map_zero _).symm)
    have h0'' := congrArg Subtype.val h0'
    have h3 : (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = 0 := h0''
    simp only [AddMonoidAlgebra.single_eq_zero] at h3
    exact hc h3
  have h2 := (Ideal.span_singleton_eq_span_singleton.1 h1).of_mul_right (Associated.refl _) hg0
  exact Ideal.span_singleton_eq_span_singleton.2 (h2.trans (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartProducts.associated_prod_quotients R Z n hg Q y' s ε i0 hi0 hZ' hi0Q))

end

end Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartProducts.QuotientProducts
