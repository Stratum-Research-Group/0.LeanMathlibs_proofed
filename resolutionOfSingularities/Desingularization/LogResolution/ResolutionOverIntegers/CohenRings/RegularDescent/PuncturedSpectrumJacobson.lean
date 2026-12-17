import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.ExcellenceHypotheses
open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace PuncturedSpectrumPrimes

variable {A : Type u} [CommRing A]

theorem map_mk_lt_map_mk {Q I J : Ideal A} (hI : Q ≤ I) (hJ : Q ≤ J) (h : I < J) :
    I.map (Ideal.Quotient.mk Q) < J.map (Ideal.Quotient.mk Q) := by
  refine lt_of_le_of_ne (Ideal.map_mono h.le) fun e => h.ne ?_
  have := congrArg (Ideal.comap (Ideal.Quotient.mk Q)) e
  rwa [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,
    Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
    sup_eq_left.2 hI, sup_eq_left.2 hJ] at this

theorem not_lt_lt_of_mem_minimalPrimes_sup_span [IsNoetherianRing A] {Q a s : Ideal A} {z : A} [Q.IsPrime] [a.IsPrime]
    (hs : s ∈ (Q ⊔ Ideal.span {z}).minimalPrimes) (h1 : Q < a) (h2 : a < s) : False := by
  have hsP : s.IsPrime := hs.1.1
  have hQs : Q ≤ s := le_sup_left.trans hs.1.2
  have hker : RingHom.ker (Ideal.Quotient.mk Q) = Q := Ideal.mk_ker
  have : (Q.map (Ideal.Quotient.mk Q)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (hker.le)
  have : (a.map (Ideal.Quotient.mk Q)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (hker.le.trans h1.le)
  have : (s.map (Ideal.Quotient.mk Q)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (hker.le.trans hQs)
  have e1 := Ideal.height_add_one_le_of_lt_of_isPrime (map_mk_lt_map_mk le_rfl h1.le h1)
  have e2 := Ideal.height_add_one_le_of_lt_of_isPrime (map_mk_lt_map_mk h1.le hQs h2)
  have e3 := Ideal.map_height_le_one_of_mem_minimalPrimes hs
  have e4 : (1 : ℕ∞) ≤ (a.map (Ideal.Quotient.mk Q)).height := le_trans le_add_self e1
  have e5 : (1 : ℕ∞) + 1 ≤ 1 := le_trans (by gcongr) (e2.trans e3)
  exact absurd e5 (by decide)

theorem exists_maximal_punctured_prime_not_mem [IsLocalRing A] [IsNoetherianRing A] (P : Ideal A) (hP : P.IsPrime)
    (hPm : P ≠ maximalIdeal A) (x : A) (hxP : x ∉ P) :
    ∃ Q ∈ {Q : Ideal A | Q.IsPrime ∧ P ≤ Q ∧ Q ≠ maximalIdeal A ∧
      ∀ Q' : Ideal A, Q'.IsPrime → Q ≤ Q' → Q' = Q ∨ Q' = maximalIdeal A}, x ∉ Q := by
  obtain ⟨Q, ⟨hQp, hPQ, hxQ, hQm⟩, hmax⟩ :=
    (set_has_maximal_iff_noetherian (R := A) (M := A)).2 inferInstance
      {Q : Ideal A | Q.IsPrime ∧ P ≤ Q ∧ x ∉ Q ∧ Q ≠ maximalIdeal A} ⟨P, hP, le_rfl, hxP, hPm⟩
  refine ⟨Q, ⟨hQp, hPQ, hQm, ?_⟩, hxQ⟩
  intro Q' hQ' hle
  by_contra hcon
  obtain ⟨h1, h2⟩ := not_or.1 hcon
  have : Ideal.IsPrime Q := hQp
  have : Q'.IsPrime := hQ'
  have hlt : Q < Q' := lt_of_le_of_ne hle (Ne.symm h1)
  have hxQ' : x ∈ Q' := by
    by_contra h
    exact hmax Q' ⟨hQ', hPQ.trans hle, h, h2⟩ hlt
  have hQ'm : Q' < maximalIdeal A := lt_of_le_of_ne (le_maximalIdeal hQ'.ne_top) h2
  have hJQ' : Q ⊔ Ideal.span {x} ≤ Q' := sup_le hle ((Ideal.span_singleton_le_iff_mem _).2 hxQ')
  have hrm : ∀ r ∈ Ideal.minimalPrimes (Q ⊔ Ideal.span {x}), r ≠ maximalIdeal A := by
    rintro r hr rfl
    exact hQ'm.not_ge (hr.2 ⟨hQ', hJQ'⟩ hQ'm.le)
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing A (Q ⊔ Ideal.span {x})
  have hnot : ¬ ((maximalIdeal A : Set A) ⊆ ⋃ r ∈ Ideal.minimalPrimes (Q ⊔ Ideal.span {x}), (r : Set A)) := by
    intro hsub
    obtain ⟨r, hr, hmr⟩ := (Ideal.subset_union_prime_finite hfin (f := id) ⊥ ⊥
      (fun i hi _ _ => hi.1.1)).1 hsub
    exact hrm r hr ((maximalIdeal.isMaximal A).eq_of_le hr.1.1.ne_top hmr).symm
  obtain ⟨y, hym, hy⟩ := Set.not_subset.1 hnot
  have hy' : ∀ r ∈ Ideal.minimalPrimes (Q ⊔ Ideal.span {x}), y ∉ r :=
    fun r hr hyr => hy (Set.mem_biUnion hr hyr)
  have hJtop : Q ⊔ Ideal.span {x} ≠ ⊤ := ne_top_of_le_ne_top hQ'.ne_top hJQ'
  obtain ⟨⟨r0, hr0⟩⟩ := Ideal.nonempty_minimalPrimes hJtop
  have hyQ : y ∉ Q := fun h => hy' r0 hr0 (le_sup_left.trans hr0.1.2 h)
  have hKm : Q ⊔ Ideal.span {y} ≤ maximalIdeal A :=
    sup_le (le_maximalIdeal hQp.ne_top) ((Ideal.span_singleton_le_iff_mem _).2 hym)
  obtain ⟨s, hs, -⟩ := Ideal.exists_minimalPrimes_le hKm
  have hsP : s.IsPrime := hs.1.1
  have hys : y ∈ s := le_sup_right.trans hs.1.2 (Ideal.mem_span_singleton_self y)
  have hQs : Q < s := lt_of_le_of_ne (le_sup_left.trans hs.1.2) (fun e => hyQ (by rw [e]; exact hys))
  have hsm : s ≠ maximalIdeal A := by
    rintro rfl
    exact not_lt_lt_of_mem_minimalPrimes_sup_span hs hlt hQ'm
  have hxs : x ∈ s := by
    by_contra h
    exact hmax s ⟨hsP, hPQ.trans hQs.le, h, hsm⟩ hQs
  have hJs : Q ⊔ Ideal.span {x} ≤ s := sup_le hQs.le ((Ideal.span_singleton_le_iff_mem _).2 hxs)
  obtain ⟨r, hr, hrs⟩ := Ideal.exists_minimalPrimes_le hJs
  have := hr.1.1
  have hxr : x ∈ r := le_sup_right.trans hr.1.2 (Ideal.mem_span_singleton_self x)
  have hQr : Q < r := lt_of_le_of_ne (le_sup_left.trans hr.1.2) (fun e => hxQ (by rw [e]; exact hxr))
  rcases lt_or_eq_of_le hrs with h | h
  · exact not_lt_lt_of_mem_minimalPrimes_sup_span hs hQr h
  · exact hy' r hr (h ▸ hys)

end PuncturedSpectrumPrimes

theorem puncturedSpectrumJacobson : PuncturedSpectrumJacobson.{u} := by
  intro A _ _ _ P hP hPm
  refine le_antisymm (le_sInf fun Q hQ => hQ.2.1) ?_
  intro x hx
  by_contra hxP
  obtain ⟨Q, hQS, hxQ⟩ := PuncturedSpectrumPrimes.exists_maximal_punctured_prime_not_mem P hP hPm x hxP
  exact hxQ (Submodule.mem_sInf.1 hx Q hQS)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
