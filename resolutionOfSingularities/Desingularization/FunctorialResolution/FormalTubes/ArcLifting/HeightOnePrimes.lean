import Mathlib
universe u

namespace Desingularization.FunctorialResolution.FormalTubes.ArcLifting

open Ideal

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

lemma no_prime_between_of_minimal_over_span {p q r : Ideal A} [p.IsPrime] [q.IsPrime] [r.IsPrime] (hpq : p < q) (hqr : q < r) (x : A)
    (hr : r ∈ (p ⊔ span {x}).minimalPrimes) : False := by
  have h1 := Ideal.map_height_le_one_of_mem_minimalPrimes hr
  have hsurj : Function.Surjective (Ideal.Quotient.mk p) := Ideal.Quotient.mk_surjective
  have hk : RingHom.ker (Ideal.Quotient.mk p) = p := Ideal.mk_ker
  have hmapLt : ∀ {I J : Ideal A}, p ≤ I → p ≤ J → I < J →
      I.map (Ideal.Quotient.mk p) < J.map (Ideal.Quotient.mk p) := by
    intro I J hI hJ hIJ
    refine lt_of_le_of_ne (Ideal.map_mono hIJ.le) fun h => hIJ.ne ?_
    have h' := congrArg (Ideal.comap (Ideal.Quotient.mk p)) h
    rwa [Ideal.comap_map_of_surjective' _ hsurj, Ideal.comap_map_of_surjective' _ hsurj, hk,
      sup_eq_left.mpr hI, sup_eq_left.mpr hJ] at h'
  haveI : (p.map (Ideal.Quotient.mk p)).IsPrime :=
    Ideal.map_isPrime_of_surjective hsurj (hk.le)
  haveI : (q.map (Ideal.Quotient.mk p)).IsPrime :=
    Ideal.map_isPrime_of_surjective hsurj (hk.le.trans hpq.le)
  haveI : (r.map (Ideal.Quotient.mk p)).IsPrime :=
    Ideal.map_isPrime_of_surjective hsurj (hk.le.trans (hpq.trans hqr).le)
  haveI := Ideal.finiteHeight_of_isNoetherianRing (q.map (Ideal.Quotient.mk p))
  haveI := Ideal.finiteHeight_of_isNoetherianRing (r.map (Ideal.Quotient.mk p))
  have a := Ideal.height_strict_mono_of_isPrime_of_isPrime (hmapLt le_rfl hpq.le hpq)
  have b := Ideal.height_strict_mono_of_isPrime_of_isPrime
    (hmapLt hpq.le (hpq.trans hqr).le hqr)
  have hq0 : (q.map (Ideal.Quotient.mk p)).height = 0 :=
    Order.lt_one_iff.mp (lt_of_lt_of_le b h1)
  rw [hq0] at a
  exact absurd a (by simp)

theorem exists_prime_height_le_one_not_mem (M : Ideal A) [M.IsPrime] (T : A) (hT : T ∈ M) (hTn : T ∈ nonZeroDivisors A) :
    ∃ p : Ideal A, p.IsPrime ∧ p ≤ M ∧ T ∉ p ∧ (M.map (Ideal.Quotient.mk p)).height ≤ 1 := by
  classical
  obtain ⟨p0, hp0, hp0M⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal A) ≤ M)
  have hp0T : T ∉ p0 := fun h =>
    Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hp0) h hTn
  obtain ⟨p, ⟨hpP, hpM, hpT⟩, hpmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian A A)
      {P : Ideal A | P.IsPrime ∧ P ≤ M ∧ T ∉ P} ⟨p0, hp0.1.1, hp0M, hp0T⟩
  haveI := hpP
  refine ⟨p, hpP, hpM, hpT, ?_⟩
  apply Ideal.map_height_le_one_of_mem_minimalPrimes (x := T)
  have hle : p ⊔ span {T} ≤ M := sup_le hpM ((span_singleton_le_iff_mem M).mpr hT)
  by_contra hM
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing A (p ⊔ span {T})
  have hy : ∃ y ∈ M, ∀ P ∈ Ideal.minimalPrimes (p ⊔ span {T} : Ideal A), y ∉ P := by
    by_contra hno
    push Not at hno
    obtain ⟨P, hP, hMP⟩ := (Ideal.subset_union_prime_finite hfin (f := fun P : Ideal A => P) M M
      (fun i hi _ _ => hi.1.1)).mp (fun y hyM => by
        obtain ⟨P, hP, hyP⟩ := hno y hyM
        simp only [Set.mem_iUnion]
        exact ⟨P, hP, hyP⟩)
    have hPM : P ≤ M := hP.2 ⟨‹M.IsPrime›, hle⟩ hMP
    exact hM (by rwa [le_antisymm hMP hPM])
  obtain ⟨y, hyM, hyF⟩ := hy
  obtain ⟨P0, hP0, -⟩ := Ideal.exists_minimalPrimes_le hle
  have hyp : y ∉ p := fun h => hyF P0 hP0 ((le_sup_left.trans hP0.1.2) h)
  have hle2 : p ⊔ span {y} ≤ M := sup_le hpM ((span_singleton_le_iff_mem M).mpr hyM)
  obtain ⟨Q, hQ, hQM⟩ := Ideal.exists_minimalPrimes_le hle2
  haveI hQP : Q.IsPrime := hQ.1.1
  have hyQ : y ∈ Q := hQ.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self y))
  have hTQ : T ∉ Q := by
    intro hTQ
    have hle3 : p ⊔ span {T} ≤ Q :=
      sup_le (le_sup_left.trans hQ.1.2) ((span_singleton_le_iff_mem Q).mpr hTQ)
    obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le hle3
    haveI : P.IsPrime := hP.1.1
    have hpP' : p < P := lt_of_le_of_ne (le_sup_left.trans hP.1.2) fun h =>
      hpT (by rw [h]; exact hP.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self T)))
    have hPQ' : P < Q := lt_of_le_of_ne hPQ fun h => hyF P hP (by rw [h]; exact hyQ)
    exact no_prime_between_of_minimal_over_span hpP' hPQ' y hQ
  exact hpmax Q ⟨hQP, hQM, hTQ⟩
    (lt_of_le_of_ne (le_sup_left.trans hQ.1.2) fun h => hyp (by rw [h]; exact hyQ))

end Desingularization.FunctorialResolution.FormalTubes.ArcLifting
