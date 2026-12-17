import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInverseBasics
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividingPowers
namespace Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DenominatorsOutsidePrimes
universe u

section

open AddMonoidAlgebra

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}

def _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.HasDenominatorOutside {A C : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hAC : A ≤ C) (Q : Ideal C) (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) : Prop :=
  ∃ t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r, ∃ ht : t ∈ A, (⟨t, hAC ht⟩ : C) ∉ Q ∧ t * x ∈ A

section

variable {A C : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hAC : A ≤ C) {Q : Ideal C} (hQ : Q.IsPrime)
include hQ

private theorem hasDenominatorOutside_of_mem {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : x ∈ A) : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.HasDenominatorOutside hAC Q x :=
  ⟨1, A.one_mem, fun h => hQ.ne_top ((Ideal.eq_top_iff_one Q).2 h), by rw [one_mul]; exact hx⟩

private theorem mul_not_mem_of_not_mem {t t' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (ht : t ∈ A) (ht' : t' ∈ A) (h1 : (⟨t, hAC ht⟩ : C) ∉ Q)
    (h2 : (⟨t', hAC ht'⟩ : C) ∉ Q) : (⟨t * t', hAC (A.mul_mem ht ht')⟩ : C) ∉ Q := fun h =>
  (hQ.mem_or_mem (show (⟨t, hAC ht⟩ : C) * ⟨t', hAC ht'⟩ ∈ Q from h)).elim h1 h2

private theorem hasDenominatorOutside_add {x y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.HasDenominatorOutside hAC Q x) (hy : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.HasDenominatorOutside hAC Q y) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.HasDenominatorOutside hAC Q (x + y) :=
  hx.elim fun t ht => ht.elim fun htA ht2 => hy.elim fun t' ht' => ht'.elim fun htA' ht2' =>
    ⟨t * t', A.mul_mem htA htA', mul_not_mem_of_not_mem hAC hQ htA htA' ht2.1 ht2'.1, by
      have e : t * t' * (x + y) = t' * (t * x) + t * (t' * y) := by ring
      rw [e]; exact A.add_mem (A.mul_mem htA' ht2.2) (A.mul_mem htA ht2'.2)⟩

private theorem hasDenominatorOutside_mul {x y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.HasDenominatorOutside hAC Q x) (hy : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.HasDenominatorOutside hAC Q y) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.HasDenominatorOutside hAC Q (x * y) :=
  hx.elim fun t ht => ht.elim fun htA ht2 => hy.elim fun t' ht' => ht'.elim fun htA' ht2' =>
    ⟨t * t', A.mul_mem htA htA', mul_not_mem_of_not_mem hAC hQ htA htA' ht2.1 ht2'.1, by
      have e : t * t' * (x * y) = (t * x) * (t' * y) := by ring
      rw [e]; exact A.mul_mem ht2.2 ht2'.2⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.hasDenominatorOutside_awayFromMonomial {B : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hB : ∀ x ∈ B, _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.HasDenominatorOutside hAC Q x) {c : K} {n : Fin r → ℤ}
    (hc : c ≠ 0)
    (hg : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ B) (hgC : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ C) (hgQ : (⟨_, hgC⟩ : C) ∉ Q) :
    ∀ x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted B c n, _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.HasDenominatorOutside hAC Q x := by
  have hinv : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.HasDenominatorOutside hAC Q (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) := by
    refine (hB _ hg).elim fun t ht => ht.elim fun htA ht2 => ?_
    refine ⟨t * single n c, ht2.2, ?_, by rw [mul_assoc, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.single_mul_monomialInverse hc, mul_one]; exact htA⟩
    intro h
    exact (hQ.mem_or_mem (show (⟨t, hAC htA⟩ : C) * ⟨_, hgC⟩ ∈ Q from h)).elim ht2.1 hgQ
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hx.elim (fun h => hB x h) (fun h => (Set.mem_singleton_iff.1 h) ▸ hinv)
  | algebraMap a => exact hasDenominatorOutside_of_mem hAC hQ (A.algebraMap_mem a)
  | add x y _ _ hx hy => exact hasDenominatorOutside_add hAC hQ hx hy
  | mul x y _ _ hx hy => exact hasDenominatorOutside_mul hAC hQ hx hy

end

private theorem nonempty_localization_equiv_comap_of_injective {A C : Type u} [CommRing A] [CommRing C] [IsDomain C] (φ : A →+* C)
    (hφ : Function.Injective φ) (Q : Ideal C) [hQ : Q.IsPrime]
    (hC : ∀ c : C, ∃ t a : A, φ t ∉ Q ∧ φ t * c = φ a) :
    Nonempty (Localization.AtPrime Q ≃+* Localization.AtPrime (Q.comap φ)) := by
  classical
  letI : Algebra A (Localization.AtPrime Q) :=
    ((algebraMap C (Localization.AtPrime Q)).comp φ).toAlgebra
  have hmap : ∀ a : A, algebraMap A (Localization.AtPrime Q) a =
      algebraMap C (Localization.AtPrime Q) (φ a) :=
    fun _ => rfl
  have hinj : Function.Injective (algebraMap C (Localization.AtPrime Q)) :=
    IsLocalization.injective (M := Q.primeCompl) _ (Ideal.primeCompl_le_nonZeroDivisors Q)
  haveI : IsLocalization (Q.comap φ).primeCompl (Localization.AtPrime Q) := by
    rw [isLocalization_iff]
    refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ?_⟩
    · rw [hmap]
      exact IsLocalization.map_units (Localization.AtPrime Q) (⟨φ y, y.2⟩ : Q.primeCompl)
    · obtain ⟨⟨c, d⟩, hcd⟩ := IsLocalization.surj Q.primeCompl z
      obtain ⟨t1, a1, ht1Q, ha1⟩ := hC c
      obtain ⟨t2, a2, ht2Q, ha2⟩ := hC d.1
      have hm : t1 * a2 ∉ Q.comap φ := by
        intro h
        rw [Ideal.mem_comap, map_mul, ← ha2] at h
        rcases hQ.mem_or_mem h with h | h
        · exact ht1Q h
        · exact (hQ.mem_or_mem h).elim ht2Q d.2
      refine ⟨(t2 * a1, ⟨_, hm⟩), ?_⟩
      simp only [hmap, map_mul, ← ha1, ← ha2]
      have hcd' : z * algebraMap C (Localization.AtPrime Q) d.1 =
          algebraMap C (Localization.AtPrime Q) c := hcd
      rw [← hcd']
      ring
    · refine ⟨1, ?_⟩
      rw [hmap, hmap] at hxy
      rw [hφ (hinj hxy)]
  exact ⟨(IsLocalization.algEquiv (Q.comap φ).primeCompl (Localization.AtPrime Q)
    (Localization.AtPrime (Q.comap φ))).toRingEquiv⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.nonempty_localization_equiv_comap {A C : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hAC : A ≤ C) (Q : Ideal C) [hQ : Q.IsPrime]
    (hC : ∀ x ∈ C, _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.HasDenominatorOutside hAC Q x) :
    Nonempty (Localization.AtPrime Q ≃+*
      Localization.AtPrime (Q.comap (Subalgebra.inclusion hAC))) := by
  refine nonempty_localization_equiv_comap_of_injective (Subalgebra.inclusion hAC : A →+* C) (Subalgebra.inclusion_injective hAC) Q
    (fun c => ?_)
  obtain ⟨t, ht, htQ, hta⟩ := hC c c.2
  exact ⟨⟨t, ht⟩, ⟨_, hta⟩, htQ, rfl⟩

end

end Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DenominatorsOutsidePrimes
