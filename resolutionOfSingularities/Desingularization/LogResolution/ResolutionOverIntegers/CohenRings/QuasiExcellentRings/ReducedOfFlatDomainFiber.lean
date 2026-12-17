import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.BlowupFlatBaseChange
open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalResolutionPropertyOfCompletion

theorem exists_mul_eq_zero_of_mem_minimalPrimes {R : Type u} [CommRing R] [IsReduced R] {p : Ideal R}
    (hp : p ∈ minimalPrimes R) {a : R} (ha : a ∈ p) : ∃ t ∉ p, t * a = 0 := by
  have hpr : p.IsPrime := Ideal.IsMinimalPrime.isPrime hp
  have h := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes (A := Localization.AtPrime p) p ⊥ hp
  rw [Ideal.map_bot] at h
  have hm : algebraMap R (Localization.AtPrime p) a ∈ (⊥ : Ideal (Localization.AtPrime p)).radical := by
    rw [h]; exact Ideal.mem_map_of_mem _ ha
  obtain ⟨n, hn⟩ := hm
  rw [Ideal.mem_bot, ← map_pow, IsLocalization.map_eq_zero_iff p.primeCompl] at hn
  obtain ⟨⟨t, ht⟩, htn⟩ := hn
  refine ⟨t, ht, ?_⟩
  apply IsReduced.eq_zero
  refine ⟨n + 1, ?_⟩
  calc (t * a) ^ (n + 1) = t ^ n * a * (t * a ^ n) := by ring
    _ = 0 := by simp only at htn; rw [htn, mul_zero]

theorem isReduced_of_flat_of_isDomain_fiber {R S : Type u} [CommRing R] [CommRing S] [IsNoetherianRing R] [IsReduced R]
    (φ : R →+* S) (hφ : φ.Flat)
    (hfib : ∀ (Q : Ideal S) [Q.IsPrime], Q.comap φ ∈ minimalPrimes R →
      IsDomain (Localization.AtPrime Q ⧸
        (Q.comap φ).map ((algebraMap S (Localization.AtPrime Q)).comp φ))) :
    IsReduced S := by
  refine ⟨fun b hb => ?_⟩
  let annS : Ideal S :=
    { carrier := {c | c * b = 0}
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq] at *; rw [add_mul, hx, hy, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul] at *; rw [mul_assoc, hx, mul_zero] }
  let I : Ideal R := annS.comap φ
  have h1 : ∀ p ∈ minimalPrimes R, ¬ I ≤ p := by
    intro p hp hIp
    have : p.IsPrime := Ideal.IsMinimalPrime.isPrime hp
    have hdis : Disjoint (annS : Set S) (Submonoid.map φ p.primeCompl) := by
      rw [Set.disjoint_left]
      rintro c hc ⟨s, hs, rfl⟩
      exact hs (hIp hc)
    obtain ⟨Q, hQ, hannQ, hQdis⟩ := Ideal.exists_le_prime_disjoint annS _ hdis
    have hcomap : Q.comap φ = p := by
      have hle : Q.comap φ ≤ p := by
        intro a ha
        by_contra hna
        exact Set.disjoint_left.mp hQdis ha ⟨a, hna, rfl⟩
      exact le_antisymm hle (hp.2 ⟨Ideal.comap_isPrime φ Q, bot_le⟩ hle)
    have hdom := hfib Q (by rw [hcomap]; exact hp)
    set ψ := (algebraMap S (Localization.AtPrime Q)).comp φ with hψ
    have hbot : (Q.comap φ).map ψ = ⊥ := by
      rw [hcomap, Ideal.map_eq_bot_iff_le_ker]
      intro a ha
      obtain ⟨t, ht, hta⟩ := exists_mul_eq_zero_of_mem_minimalPrimes hp ha
      rw [RingHom.mem_ker]
      have hu : IsUnit (ψ t) := by
        refine IsLocalization.map_units (M := Q.primeCompl) (Localization.AtPrime Q) ⟨φ t, ?_⟩
        intro h
        exact ht (hcomap ▸ (show t ∈ Q.comap φ from h))
      have : ψ t * ψ a = 0 := by rw [← map_mul, hta, map_zero]
      exact hu.mul_right_eq_zero.mp this
    have hb0 : algebraMap S (Localization.AtPrime Q) b = 0 := by
      have hn : IsNilpotent (Ideal.Quotient.mk ((Q.comap φ).map ψ) (algebraMap S _ b)) :=
        (hb.map _).map _
      have h0 := hn.eq_zero
      rw [Ideal.Quotient.eq_zero_iff_mem, hbot, Ideal.mem_bot] at h0
      exact h0
    rw [IsLocalization.map_eq_zero_iff Q.primeCompl] at hb0
    obtain ⟨⟨m, hm⟩, hmb⟩ := hb0
    exact hm (hannQ hmb)
  have hfin := minimalPrimes.finite_of_isNoetherianRing R
  obtain ⟨a, haI, hamin⟩ : ∃ a ∈ I, ∀ p ∈ minimalPrimes R, a ∉ p := by
    by_contra hcon
    push Not at hcon
    have hsub : (I : Set R) ⊆ ⋃ i ∈ (↑hfin.toFinset : Set (Ideal R)), id i := by
      intro a ha
      obtain ⟨p, hp, hap⟩ := hcon a ha
      exact Set.mem_biUnion (by simpa using hp) hap
    obtain ⟨p, hp, hle⟩ := (Ideal.subset_union_prime (f := id) ⊥ ⊥
      (fun i hi _ _ => Ideal.IsMinimalPrime.isPrime (by simpa using hi))).mp hsub
    exact h1 p (by simpa using hp) hle
  have hnzd : a ∈ nonZeroDivisors R := by
    rw [mem_nonZeroDivisors_iff_right]
    intro c hc
    have hc' : c ∈ (⊥ : Ideal R).radical := by
      rw [← Ideal.sInf_minimalPrimes]
      refine Submodule.mem_sInf.mpr fun (p : Ideal R) hp => ?_
      have : p.IsPrime := Ideal.IsMinimalPrime.isPrime hp
      have hac : a * c ∈ p := by rw [mul_comm, hc]; exact p.zero_mem
      exact (this.mem_or_mem hac).resolve_left (hamin p hp)
    obtain ⟨n, hn⟩ := hc'
    exact IsReduced.eq_zero c ⟨n, hn⟩
  have h2 := BlowupFlatBaseChange.map_mem_nonZeroDivisors_of_flat φ hφ hnzd
  rw [mem_nonZeroDivisors_iff_right] at h2
  exact h2 b (by rw [mul_comm]; exact haI)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalResolutionPropertyOfCompletion
