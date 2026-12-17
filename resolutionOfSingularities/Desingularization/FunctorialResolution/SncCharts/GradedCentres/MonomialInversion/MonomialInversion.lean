import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInverseBasics
import Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.Localization.LocalizationOfCentres
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.DivisorBranchCount
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousElements
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.HomogeneousCentreIdeals
namespace Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.MonomialInversion
open IsLocalRing AddMonoidAlgebra

universe u

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

noncomputable abbrev _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.adjoinInverse (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (c : K) (n : Fin r → ℤ) : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :=
  Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n})

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.le_adjoinInverse (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (c : K) (n : Fin r → ℤ) : R ≤ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.adjoinInverse R c n :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.monomialInverse_mem (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (c : K) (n : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.adjoinInverse R c n :=
  Algebra.subset_adjoin (Or.inr rfl)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.single_mul_monomialInverse (c : K) (n : Fin r → ℤ) (hc : c ≠ 0) : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n = 1 := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse
  rw [single_mul_single, add_neg_cancel, mul_inv_cancel₀ hc, AddMonoidAlgebra.one_def]

noncomputable abbrev _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.algebraAdjoinInverse (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (c : K) (n : Fin r → ℤ) : Algebra R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.adjoinInverse R c n) :=
  (Subalgebra.inclusion (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.le_adjoinInverse R c n)).toRingHom.toAlgebra

attribute [local instance] _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.algebraAdjoinInverse

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.coe_algebraMap_adjoinInverse (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (c : K) (n : Fin r → ℤ) (x : R) :
    ((algebraMap R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.adjoinInverse R c n) x : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.adjoinInverse R c n) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := rfl

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.exists_mul_pow_mem (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (c : K) (n : Fin r → ℤ) (hc : c ≠ 0)
    (hg : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (hx : x ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.adjoinInverse R c n) :
    ∃ m : ℕ, x * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ m ∈ R := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨0, by rw [pow_zero, mul_one]; exact hx⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨1, by rw [pow_one, mul_comm, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.single_mul_monomialInverse c n hc]; exact R.one_mem⟩
  | algebraMap a => exact ⟨0, by rw [pow_zero, mul_one]; exact R.algebraMap_mem a⟩
  | add x y _ _ hx hy =>
    refine hx.elim fun m1 h1 => hy.elim fun m2 h2 => ⟨m1 + m2, ?_⟩
    have e : (x + y) * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ (m1 + m2) =
        x * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ m1 * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ m2 +
          y * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ m2 * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ m1 := by ring
    rw [e]
    exact R.add_mem (R.mul_mem h1 (R.pow_mem hg m2)) (R.mul_mem h2 (R.pow_mem hg m1))
  | mul x y _ _ hx hy =>
    refine hx.elim fun m1 h1 => hy.elim fun m2 h2 => ⟨m1 + m2, ?_⟩
    have e : (x * y) * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ (m1 + m2) =
        (x * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ m1) * (y * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ m2) := by ring
    rw [e]
    exact R.mul_mem h1 h2

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.algebraMap_single_mul_monomialInverse (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (c : K) (n : Fin r → ℤ) (hc : c ≠ 0)
    (hg : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) :
    algebraMap R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.adjoinInverse R c n) ⟨single n c, hg⟩ * ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.monomialInverse_mem R c n⟩ = 1 :=
  Subtype.ext (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.single_mul_monomialInverse c n hc)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.isLocalization_adjoinInverse (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (c : K) (n : Fin r → ℤ) (hc : c ≠ 0)
    (hg : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) :
    IsLocalization (Submonoid.powers (⟨single n c, hg⟩ : R)) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.adjoinInverse R c n) := by
  refine (isLocalization_iff_isLocalizationMap _ _).2 ⟨?_, ?_, ?_⟩
  · rintro ⟨_, m, rfl⟩
    rw [map_pow]
    exact IsUnit.pow m ⟨⟨_, _, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.algebraMap_single_mul_monomialInverse R c n hc hg, by rw [mul_comm]; exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.algebraMap_single_mul_monomialInverse R c n hc hg⟩, rfl⟩
  · intro z
    have h := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.exists_mul_pow_mem R c n hc hg z.1 z.2
    refine h.elim fun m hm => ⟨(⟨_, hm⟩, ⟨⟨single n c, hg⟩ ^ m, m, rfl⟩), ?_⟩
    apply Subtype.ext
    show (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * ((⟨single n c, hg⟩ ^ m : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ m
    rfl
  · intro x y hxy
    refine ⟨1, ?_⟩
    have h1 := congrArg Subtype.val hxy
    have : x = y := Subtype.ext h1
    rw [this]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.isGradedSubalgebra_adjoinInverse (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (c : K) (n : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.adjoinInverse R c n) := by
  classical
  refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.adjoin_graded _ ?_
  rintro x (hx | hx) m
  · exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.le_adjoinInverse R c n (hR x hx m)
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse
    rw [coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h; exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.monomialInverse_mem R c n
    · rw [single_zero]; exact Subalgebra.zero_mem _

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.isHomogeneousIdeal_comap (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (c : K) (n : Fin r → ℤ) {Q : Ideal (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.adjoinInverse R c n)}
    (hQ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.adjoinInverse R c n) Q) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (Q.comap (algebraMap R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.adjoinInverse R c n))) := by
  intro f hf m hm
  exact hQ (algebraMap R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.adjoinInverse R c n) f) hf m (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.le_adjoinInverse R c n hm)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.isHomogeneousIdeal_map (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (c : K) (n : Fin r → ℤ) {P : Ideal R}
    (hP : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.adjoinInverse R c n) (P.map (algebraMap R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.adjoinInverse R c n))) := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneousIdeal_eq_span_homogeneous R hR P hP, Ideal.map_span]
  refine _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneousIdeal_span _ (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.isGradedSubalgebra_adjoinInverse R hR c n) _ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hx.2

end

section

attribute [local instance] _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.algebraAdjoinInverse

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre_map_monomialInversion : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentreCommutesWithMonomialInversion.{u} := by
  intro k _ K _ _ r R _ π s c n hc hg hR hπ hle
  change _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.adjoinInverse R c n) π s = (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s).map (algebraMap R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.adjoinInverse R c n))
  have hL := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.isLocalization_adjoinInverse R c n hc hg
  set h : R := ⟨AddMonoidAlgebra.single n c, hg⟩ with hh
  set ι := algebraMap R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.adjoinInverse R c n) with hι
  have hπ' : π ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.adjoinInverse R c n := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.le_adjoinInverse R c n hπ
  have hspan : Ideal.span {(⟨π, hπ'⟩ : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.adjoinInverse R c n)} = (Ideal.span {(⟨π, hπ⟩ : R)}).map ι := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  have nbr_eq : ∀ (Q : Ideal (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.adjoinInverse R c n)) [Q.IsPrime], _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.adjoinInverse R c n) π Q = _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount R π (Ideal.comap ι Q) := by
    intro Q _
    rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount_eq_minimalPrimeCountAt _ π hπ' Q, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount_eq_minimalPrimeCountAt R π hπ (Ideal.comap ι Q), hspan, _root_.Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.Localization.minimalPrimeCountAt_localization (Submonoid.powers h)]
  apply le_antisymm
  · intro x hx
    have hm := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.exists_mul_pow_mem R c n hc hg x.1 x.2
    refine hm.elim fun m hmR => ?_
    set a : R := ⟨(x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * AddMonoidAlgebra.single n c ^ m, hmR⟩ with ha
    have hιa : ι a = x * ι h ^ m := Subtype.ext rfl
    have hah : a * h ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s := by
      refine Submodule.mem_sInf.2 ?_
      rintro P ⟨hP, hPh, hs⟩
      by_cases hhP : h ∈ P
      · exact Ideal.mul_mem_left P a hhP
      · refine Ideal.mul_mem_right h P ?_
        have hd : Disjoint (Submonoid.powers h : Set R) P :=
          (Ideal.disjoint_powers_iff_notMem h hP.isRadical).2 hhP
        have hP' := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers h) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.adjoinInverse R c n) P hP hd
        have hcm := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers h) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.adjoinInverse R c n) hP hd
        have hxP : x ∈ Ideal.map ι P := by
          refine Submodule.mem_sInf.1 hx (Ideal.map ι P) ⟨hP', _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.isHomogeneousIdeal_map R hR c n hPh, ?_⟩
          rw [nbr_eq]
          have e : Ideal.comap ι (Ideal.map ι P) = P := hcm
          simp only [e]
          exact hs
        have hmem : ι a ∈ Ideal.map ι P := by
          rw [hιa]; exact Ideal.mul_mem_right _ _ hxP
        have e : Ideal.comap ι (Ideal.map ι P) = P := hcm
        rw [← e]
        exact hmem
    have hu : ι h * ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.monomialInverse_mem R c n⟩ = 1 := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.algebraMap_single_mul_monomialInverse R c n hc hg
    set u : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.adjoinInverse R c n := ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.monomialInverse_mem R c n⟩ with huu
    have hx' : x = ι (a * h) * u ^ (m + 1) := by
      calc x = x * (ι h * u) ^ (m + 1) := by rw [hu, one_pow, mul_one]
        _ = (x * ι h ^ m) * ι h * u ^ (m + 1) := by ring
        _ = ι (a * h) * u ^ (m + 1) := by rw [map_mul, hιa]
    rw [hx']
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem ι hah)
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    refine Submodule.mem_sInf.2 ?_
    rintro Q ⟨hQ, hQh, hs⟩
    have : x ∈ Ideal.comap ι Q := by
      refine Submodule.mem_sInf.1 hx (Ideal.comap ι Q) ⟨Ideal.comap_isPrime ι Q, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.isHomogeneousIdeal_comap R c n hQh, ?_⟩
      rw [← nbr_eq]
      exact hs
    exact this

end

end Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.MonomialInversion
