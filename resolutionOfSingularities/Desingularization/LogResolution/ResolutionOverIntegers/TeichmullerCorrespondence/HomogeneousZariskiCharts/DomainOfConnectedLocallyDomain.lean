import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.IdempotentComponentsModP
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Localization.AtPrime.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
universe u
namespace IdempotentsUnderCoaction

theorem isDomainOfConnectedLocallyDomain : IsDomainOfConnectedLocallyDomain.{u} := by
  intro R _ _ _ hidem hloc
  have hker : ∀ (Q : Ideal R) [Q.IsPrime] (P : Ideal R), P.IsPrime → P ≤ Q →
      RingHom.ker (algebraMap R (Localization.AtPrime Q)) ≤ P := by
    intro Q _ P hP hPQ x hx
    rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff Q.primeCompl] at hx
    obtain ⟨⟨s, hs⟩, hsx⟩ := hx
    have h0 : s * x ∈ P := by rw [show s * x = 0 from hsx]; exact P.zero_mem
    exact (hP.mem_or_mem h0).resolve_left (fun h => hs (hPQ h))
  have hkerP : ∀ (Q : Ideal R) [Q.IsPrime],
      (RingHom.ker (algebraMap R (Localization.AtPrime Q))).IsPrime := by
    intro Q _
    haveI := hloc Q
    exact RingHom.ker_isPrime _
  have hmin_eq : ∀ P ∈ minimalPrimes R, ∀ (Q : Ideal R) [Q.IsPrime], P ≤ Q →
      P = RingHom.ker (algebraMap R (Localization.AtPrime Q)) := by
    intro P hP Q _ hPQ
    have hle := hker Q P hP.1.1 hPQ
    exact le_antisymm (hP.2 ⟨hkerP Q, bot_le⟩ hle) hle
  have hcomax : ∀ P ∈ minimalPrimes R, ∀ P' ∈ minimalPrimes R, P ≠ P' → P ⊔ P' = ⊤ := by
    intro P hP P' hP' hne
    by_contra h
    obtain ⟨Q, hQ, hle⟩ := Ideal.exists_le_maximal _ h
    haveI := hQ.isPrime
    exact hne ((hmin_eq P hP Q (le_sup_left.trans hle)).trans
      (hmin_eq P' hP' Q (le_sup_right.trans hle)).symm)
  have hred : ∀ x : R, IsNilpotent x → x = 0 := by
    intro x hxn
    by_contra hx
    let I : Ideal R := (Submodule.span R ({x} : Set R)).annihilator
    have hI : I ≠ ⊤ := by
      intro h
      have h1 : (1 : R) ∈ I := h ▸ Submodule.mem_top
      rw [Submodule.mem_annihilator_span_singleton, one_smul] at h1
      exact hx h1
    obtain ⟨Q, hQ, hIQ⟩ := Ideal.exists_le_maximal I hI
    haveI := hQ.isPrime
    haveI := hloc Q
    have h0 : algebraMap R (Localization.AtPrime Q) x = 0 := (hxn.map _).eq_zero
    rw [IsLocalization.map_eq_zero_iff Q.primeCompl] at h0
    obtain ⟨⟨s, hs⟩, hsx⟩ := h0
    exact hs (hIQ ((Submodule.mem_annihilator_span_singleton _ _).2 hsx))
  obtain ⟨M, hM⟩ := Ideal.exists_maximal R
  haveI := hM.isPrime
  obtain ⟨P, hP, -⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) (J := M) bot_le
  have hfin := (minimalPrimes.finite_of_isNoetherianRing R).sdiff (t := {P})
  set s := hfin.toFinset
  set I' : Ideal R := ⨅ j ∈ s, j
  have htop : P ⊔ I' = ⊤ := Ideal.sup_iInf_eq_top (J := id) (fun j hj => by
    rw [Set.Finite.mem_toFinset, Set.mem_sdiff, Set.mem_singleton_iff] at hj
    exact hcomax P hP j hj.1 (Ne.symm hj.2))
  have hbot : ∀ x, x ∈ P → x ∈ I' → x = 0 := by
    intro x hxP hxI
    apply hred
    have hx : x ∈ sInf (minimalPrimes R) := by
      rw [Submodule.mem_sInf]
      intro j hj
      by_cases hjP : j = P
      · rw [hjP]; exact hxP
      · have hjs : j ∈ s := by
          rw [Set.Finite.mem_toFinset, Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨hj, hjP⟩
        have := Submodule.mem_iInf _ |>.1 hxI j
        exact (Submodule.mem_iInf _).1 this hjs
    rw [Ideal.sInf_minimalPrimes] at hx
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, hn⟩
  have h1 : (1 : R) ∈ P ⊔ I' := htop ▸ Submodule.mem_top
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h1
  have hab0 : a * b = 0 := hbot _ (P.mul_mem_right b ha) (I'.mul_mem_left a hb)
  have hidema : IsIdempotentElem a := by
    show a * a = a
    calc a * a = a * (a + b) - a * b := by ring
      _ = a := by rw [hab, hab0, mul_one, sub_zero]
  rcases hidem a hidema with rfl | rfl
  · rw [zero_add] at hab
    subst hab
    have hPbot : P = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      exact hbot x hx (by simpa using I'.mul_mem_left x hb)
    haveI : (⊥ : Ideal R).IsPrime := hPbot ▸ hP.1.1
    exact IsDomain.of_bot_isPrime R
  · exact absurd ((Ideal.eq_top_iff_one P).2 ha) hP.1.1.ne_top

end IdempotentsUnderCoaction
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
