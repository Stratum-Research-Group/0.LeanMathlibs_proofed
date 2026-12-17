import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisOfRegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FrobeniusPushforward.PBasisRegularity
open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace PBasisLocalization

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.KunzTheorem.FrobeniusPushforwardFiniteness

variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_isPBasis_away_of_isPBasis_localization {B S : Type u} [CommRing B] [CharP B p] [IsNoetherianRing B] (q : Ideal B) [q.IsPrime]
    [CommRing S] [Algebra B S] [IsLocalization.AtPrime S q]
    (hF : (frobenius B p).Finite) {n : ℕ} {τ : Fin n → B}
    (hτ : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (algebraMap B S ∘ τ)) :
    ∃ G ∉ q, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (algebraMap B (Localization.Away G) ∘ τ) := by
  classical
  have : IsLocalRing S := IsLocalization.AtPrime.isLocalRing S q
  have : CharP S p := charP_of_ringHom (algebraMap B S)
  obtain ⟨s, hs⟩ := exists_finset_sum_pow_mul_of_frobenius_finite hF
  have h1 : ∀ a : B, ∃ g : q.primeCompl, ∃ c : (Fin n → Fin p) → B,
      (g : B) ^ p * a = ∑ I, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p τ I * c I ^ p := fun a => by
    obtain ⟨x, hx, -⟩ := hτ (algebraMap B S a)
    obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finite q.primeCompl x
    choose b hb using hm
    have h0 : algebraMap B S ((m : B) ^ p * a) = algebraMap B S (∑ I, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p τ I * b I ^ p) := by
      simp only [map_sum, map_mul, map_pow, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ResiduePIndependence.map_pMonomial, hb, Algebra.smul_def, mul_pow]
      rw [hx, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    obtain ⟨k, hk⟩ := (IsLocalization.eq_iff_exists q.primeCompl S).1 h0
    refine ⟨k * m, fun I => k * b I, ?_⟩
    obtain ⟨r, hr⟩ : ∃ r, p = r + 1 := ⟨p - 1, by have := hp.out.pos; omega⟩
    have e : (k : B) ^ p = (k : B) ^ r * k := by rw [hr, pow_succ]
    calc _ = (k : B) ^ r * ((k : B) * ((m : B) ^ p * a)) := by rw [Submonoid.coe_mul, mul_pow, e]; ring
      _ = _ := by
        rw [hk, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by rw [mul_pow, e]; ring
  choose g c hc using h1
  obtain ⟨K, hK⟩ : (RingHom.ker (algebraMap B S)).FG := IsNoetherian.noetherian _
  have h2 : ∀ x ∈ K, ∃ m : q.primeCompl, (m : B) * x = 0 := fun x hx =>
    (IsLocalization.map_eq_zero_iff q.primeCompl S x).1 (by rw [← RingHom.mem_ker, ← hK]; exact Ideal.subset_span hx)
  choose! z hz using h2
  let G : q.primeCompl := (∏ a ∈ s, g a) * ∏ x ∈ K, z x
  have hzK : ∀ x, algebraMap B S x = 0 → ((∏ x ∈ K, z x : q.primeCompl) : B) * x = 0 := fun x hx => by
    have hx' : x ∈ Ideal.span (K : Set B) := hK ▸ hx
    induction hx' using Submodule.span_induction with
    | mem y hy => rw [← Finset.mul_prod_erase K z hy, Submonoid.coe_mul, mul_right_comm, hz y hy, zero_mul]
    | zero => simp
    | add y y' hy hy' i1 i2 =>
      rw [mul_add, i1 (by rw [← RingHom.mem_ker, ← hK]; exact hy), i2 (by rw [← RingHom.mem_ker, ← hK]; exact hy'), add_zero]
    | smul r y hy i1 => rw [smul_eq_mul, mul_left_comm, i1 (by rw [← RingHom.mem_ker, ← hK]; exact hy), mul_zero]
  refine ⟨(G : B), G.2, ?_⟩
  set S' := Localization.Away (G : B)
  have : Nontrivial S' :=
    (IsLocalization.Away.lift (S := S') (G : B) (g := algebraMap B S) (IsLocalization.map_units S G)).domain_nontrivial
  have : CharP S' p := charP_of_ringHom (algebraMap B S')
  have hG : IsUnit (algebraMap B S' G) := IsLocalization.Away.algebraMap_isUnit (S := S') (G : B)
  simp only [G, Submonoid.coe_mul, map_mul] at hG
  have hG1 := isUnit_of_mul_isUnit_left hG
  have hG2 := isUnit_of_mul_isUnit_right hG
  have hga : ∀ a ∈ s, IsUnit (algebraMap B S' (g a)) := fun a ha =>
    isUnit_of_dvd_unit (map_dvd (algebraMap B S') (by
      rw [Submonoid.coe_finsetProd]; exact Finset.dvd_prod_of_mem (fun x => (g x : B)) ha)) hG1
  refine Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ResiduePIndependence.isPBasis_of_isPIndependent_of_forall_exists_sum _ (isPIndependent_algebraMap_of_isLocalization (Submonoid.powers (G : B)) fun b hb I => ?_) fun x => ?_
  · have h0 := congrArg (algebraMap B S) hb
    simp only [map_sum, map_mul, map_pow, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ResiduePIndependence.map_pMonomial, map_zero] at h0
    have h3 := congrArg (algebraMap B S') (hzK _ (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.isPIndependent_of_isPBasis p hτ _ h0 I))
    rw [map_mul, map_zero] at h3
    exact hG2.mul_right_eq_zero.1 h3
  · obtain ⟨y, w, -, -, rfl⟩ := exists_eq_pow_mul_algebraMap_of_isLocalization (p := p) (Submonoid.powers (G : B)) x
    obtain ⟨e, rfl⟩ := hs y
    let N : Set S' := {f | ∃ a : (Fin n → Fin p) → S', f = ∑ I, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p (algebraMap B S' ∘ τ) I * a I ^ p}
    have hmul : ∀ r f, f ∈ N → r ^ p * f ∈ N := by
      rintro r f ⟨a, rfl⟩
      exact ⟨fun I => r * a I, by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring⟩
    refine hmul _ _ ?_
    rw [map_sum]
    refine Finset.sum_induction _ (· ∈ N) ?_ ⟨0, by simp [hp.out.ne_zero]⟩ fun a ha => ?_
    · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨a + b, by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by rw [Pi.add_apply, add_pow_char, mul_add]⟩
    · rw [map_mul, map_pow]
      refine hmul _ _ ?_
      obtain ⟨r, hr⟩ := (hga a ha).exists_left_inv
      have e1 : algebraMap B S' a = r ^ p * algebraMap B S' ((g a : B) ^ p * a) := by
        rw [map_mul, map_pow, ← mul_assoc, ← mul_pow, hr, one_pow, one_mul]
      rw [e1, hc]
      exact hmul _ _ ⟨fun I => algebraMap B S' (c a I), by simp only [map_sum, map_mul, map_pow, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ResiduePIndependence.map_pMonomial]⟩

end PBasisLocalization

theorem pBasisSpreadsOut (p : ℕ) [Fact p.Prime] : PBasisSpreadsOut.{u} p := by
  intro A _ _ _ P _ D t hF ht
  obtain ⟨G, hG, h⟩ := PBasisLocalization.exists_isPBasis_away_of_isPBasis_localization (p := p) (S := Localization.AtPrime P) P hF (τ := t) (FlatnessAndRegularity.KunzRegularity.isPBasis_of_isPBasisOfRing ht)
  exact ⟨G, hG, PBasisLocalization.isPBasisOfRing_of_isPBasis h⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
