import Mathlib
import Foliation.AllRanks.Local.GoodLocus.SpreadingAlongClosedSubset
import Foliation.AllRanks.Local.Uniformization.RegularLocusSpreads
import Foliation.AllRanks.Local.Slicing.BoundaryRegularLocal

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing Statement.RationalCharts

section RE

variable {O O' : Type*} [CommRing O] [IsLocalRing O] [CommRing O'] [IsLocalRing O']

theorem ringEquiv_mem_maximalIdeal_iff (ψ : O ≃+* O') (a : O) : ψ a ∈ maximalIdeal O' ↔ a ∈ maximalIdeal O := by
  simp only [mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]

theorem ringEquiv_mem_maximalIdeal_sq_iff (ψ : O ≃+* O') (a : O) : ψ a ∈ maximalIdeal O' ^ 2 ↔ a ∈ maximalIdeal O ^ 2 := by
  have hm : (maximalIdeal O).map ψ = maximalIdeal O' := by
    ext y
    rw [Ideal.mem_map_of_equiv]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (ringEquiv_mem_maximalIdeal_iff ψ x).2 hx
    · intro hy
      exact ⟨ψ.symm y, by rw [← ringEquiv_mem_maximalIdeal_iff ψ, RingEquiv.apply_symm_apply]; exact hy, by simp⟩
  rw [← hm, ← Ideal.map_pow, Ideal.mem_map_of_equiv]
  constructor
  · rintro ⟨x, hx, e⟩; rwa [ψ.injective e] at hx
  · intro h; exact ⟨a, h, rfl⟩

end RE

section Iso

variable {k B E : Type u} [Field k] [CommRing B] [Algebra k B] [Field E] [Algebra k E]

theorem algEquiv_mem_map_iff {A : Subalgebra k E} (eA : B ≃ₐ[k] A) (R : Ideal B) (x : B) :
    eA x ∈ R.map eA ↔ x ∈ R := by
  rw [Ideal.mem_map_of_equiv]
  constructor
  · rintro ⟨y, hy, e⟩; rwa [eA.injective e] at hy
  · intro h; exact ⟨x, h, rfl⟩

theorem exists_ringEquiv_localization_subalgebra (A : Subalgebra k E) (eA : B ≃ₐ[k] A) (R : Ideal B) [R.IsPrime] :
    ∃ ψ : Localization.AtPrime R ≃+* localizationAt A (R.map eA),
      ∀ b : B, ((ψ (algebraMap B _ b) : localizationAt A (R.map eA)) : E) = ((eA b : A) : E) := by
  have hR' : (R.map eA).IsPrime := Ideal.map_isPrime_of_equiv eA
  letI := (Subalgebra.inclusion (Slicing.le_localizationAt A (R.map eA) hR')).toRingHom.toAlgebra
  haveI := Slicing.isLocalization_localizationAt A (R.map eA) hR'
  have H : R.primeCompl.map (eA : B ≃+* A).toMonoidHom = (R.map eA).primeCompl := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact fun h => hx ((algEquiv_mem_map_iff eA R x).1 h)
    · intro hy
      refine ⟨eA.symm y, fun h => hy ?_, by simp⟩
      have := (algEquiv_mem_map_iff eA R _).2 h
      rwa [AlgEquiv.apply_symm_apply] at this
  refine ⟨IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime R) (localizationAt A (R.map eA)) (eA : B ≃+* A) H,
    fun b => ?_⟩
  rw [IsLocalization.ringEquivOfRingEquiv_eq]
  rfl

end Iso

theorem eventuallyAlongClosure_independent_mod_sq (k : Type u) {B : Type u} [Field k] [CharZero k] [CommRing B] [IsDomain B] [Algebra k B]
    [Algebra.FiniteType k B] (hreg : ∀ (Q : Ideal B) [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime Q))
    (P : Ideal B) [hP : P.IsPrime] {c : ℕ} (f : Fin c → Localization.AtPrime P)
    (hf1 : ∀ i, f i ∈ maximalIdeal (Localization.AtPrime P))
    (hf : ∀ b : Fin c → Localization.AtPrime P, ∑ i, b i * f i ∈ maximalIdeal (Localization.AtPrime P) ^ 2 →
      ∀ i, b i ∈ maximalIdeal (Localization.AtPrime P)) :
    EventuallyAlongClosure P fun Q hQ hPQ => ∀ f' : Fin c → Localization.AtPrime Q, (∀ i, @localizationMapOfLE B _ P Q hP hQ hPQ (f' i) = f i) →
                          ∀ b : Fin c → Localization.AtPrime Q, ∑ i, b i * f' i ∈ maximalIdeal (Localization.AtPrime Q) ^ 2 →
                            ∀ i, b i ∈ maximalIdeal (Localization.AtPrime Q) := by
  classical
  obtain ⟨d, hd, n, hn⟩ := exists_common_denominator P f
  let E := FractionRing B
  let A : Subalgebra k E := (IsScalarTower.toAlgHom k B E).range
  let eA : B ≃ₐ[k] A := AlgEquiv.ofInjective (IsScalarTower.toAlgHom k B E) (IsFractionRing.injective B E)
  have hAfg : A.FG := (Subalgebra.fg_iff_finiteType A).2 (Algebra.FiniteType.equiv inferInstance eA)
  have hP' : (P.map eA).IsPrime := Ideal.map_isPrime_of_equiv eA
  obtain ⟨ψP, hψP⟩ := exists_ringEquiv_localization_subalgebra A eA P
  haveI : IsRegularLocalRing (localizationAt A (P.map eA)) := IsRegularLocalRing.of_ringEquiv ψP
  have hdu : algebraMap B (Localization.AtPrime P) d ∉ maximalIdeal (Localization.AtPrime P) := fun hm =>
    hd ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ P d).1 hm)

  have hnm : ∀ i, algebraMap B (Localization.AtPrime P) (n i) ∈ maximalIdeal (Localization.AtPrime P) := fun i => by
    rw [hn i]; exact Ideal.mul_mem_left _ _ (hf1 i)
  have hnind : ∀ b : Fin c → Localization.AtPrime P,
      ∑ i, b i * algebraMap B _ (n i) ∈ maximalIdeal (Localization.AtPrime P) ^ 2 →
      ∀ i, b i ∈ maximalIdeal (Localization.AtPrime P) := fun b hb i => by
    have := hf (fun i => b i * algebraMap B _ d) (by simpa only [hn, mul_assoc, mul_left_comm] using hb) i
    exact ((maximalIdeal.isMaximal _).isPrime.mem_or_mem this).resolve_right hdu
  have hbd : CodimOne.Local.Statement.IsPartOfRegularSystem (fun i => ψP (algebraMap B _ (n i))) := by
    rw [Slicing.isPartOfRegularSystem_iff]
    refine ⟨fun i => (ringEquiv_mem_maximalIdeal_iff ψP _).2 (hnm i), fun b hb i => ?_⟩
    have := hnind (fun i => ψP.symm (b i)) (by
      rw [← ringEquiv_mem_maximalIdeal_sq_iff ψP]; simpa only [map_sum, map_mul, RingEquiv.apply_symm_apply] using hb) i
    rwa [← ringEquiv_mem_maximalIdeal_iff ψP, RingEquiv.apply_symm_apply] at this
  obtain ⟨g0, hg0, hR⟩ := Uniformization.regularBoundarySpreads k E A hAfg (P.map eA) hP' c (fun i => eA (n i))
    (fun i => ψP (algebraMap B _ (n i))) (fun i => hψP (n i)) hbd
  refine ⟨d * eA.symm g0, fun hm => (hP.mem_or_mem hm).elim hd fun hm => hg0 ?_, fun Q hQ hPQ hn0 f' hf' b hb i => ?_⟩
  · have := (algEquiv_mem_map_iff eA P _).2 hm; rwa [AlgEquiv.apply_symm_apply] at this
  · have hdQ : d ∉ Q := fun h => hn0 (Q.mul_mem_right _ h)
    have hgQ : g0 ∉ Q.map eA := fun h => hn0 (Q.mul_mem_left _ (by
      have := (algEquiv_mem_map_iff eA Q (eA.symm g0)).1 (by rwa [AlgEquiv.apply_symm_apply]); exact this))
    obtain ⟨hregQ, x'', hx'', hbdQ⟩ := hR (Q.map eA) (Ideal.map_isPrime_of_equiv eA) (Ideal.map_mono hPQ) hgQ
    obtain ⟨ψQ, hψQ⟩ := exists_ringEquiv_localization_subalgebra A eA Q
    have hxe : ∀ i, x'' i = ψQ (algebraMap B _ (n i)) := fun i => Subtype.ext ((hx'' i).trans (hψQ (n i)).symm)
    have hnQ : ∀ i, algebraMap B (Localization.AtPrime Q) (n i) = algebraMap B _ d * f' i := fun i => by
      apply localizationMapOfLE_injective hPQ
      rw [map_mul, localizationMapOfLE_algebraMap, localizationMapOfLE_algebraMap, hf' i]; exact hn i
    have hind := ((Slicing.isPartOfRegularSystem_iff x'').1 hbdQ).2
    have := hind (fun i => ψQ (b i)) (by
      have hb' : ∑ i, b i * algebraMap B (Localization.AtPrime Q) (n i) ∈
          maximalIdeal (Localization.AtPrime Q) ^ 2 := by
        simp only [hnQ, mul_left_comm _ (algebraMap B _ d)]
        rw [← Finset.mul_sum]; exact Ideal.mul_mem_left _ _ hb
      rw [← ringEquiv_mem_maximalIdeal_sq_iff ψQ] at hb'
      simpa only [hxe, map_sum, map_mul] using hb') i
    exact (ringEquiv_mem_maximalIdeal_iff ψQ _).1 this

end Foliation.AllRanks.Local.GoodLocus
