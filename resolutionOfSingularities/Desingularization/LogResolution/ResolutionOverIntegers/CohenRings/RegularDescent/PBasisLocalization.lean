import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ResidueFieldPBasis
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace CompletedCoordinateChart
namespace PBasisLocalization

open IsLocalRing

section

variable (p : ℕ) [hp : Fact p.Prime]

theorem monomial_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {d : ℕ} (t : Fin d → R) (α : Fin d → Fin p) :
    NilpotentLifting.monomial (p := p) (fun i => f (t i)) α = f (NilpotentLifting.monomial t α) := by
  simp [NilpotentLifting.monomial, map_prod, map_pow]

theorem eq_zero_of_sum_pow_mul_monomial_eq_zero {R : Type*} [CommRing R] {d : ℕ} {t : Fin d → R} (ht : IsPBasisOfRing p t)
    (c : (Fin d → Fin p) → R) (hc : ∑ α, c α ^ p * NilpotentLifting.monomial t α = 0) : c = 0 := by
  obtain ⟨c0, -, hu⟩ := ht 0
  rw [hu c hc.symm, hu 0 (by simp [zero_pow hp.out.ne_zero])]

theorem isPBasisOfRing_localization {R S : Type*} [CommRing R] [CommRing S] [CharP S p] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] {d : ℕ} {t : Fin d → R} (ht : IsPBasisOfRing p t) :
    IsPBasisOfRing p (fun i => algebraMap R S (t i)) := by
  classical
  have hzeroS : ∀ c : (Fin d → Fin p) → S,
      ∑ α, c α ^ p * NilpotentLifting.monomial (p := p) (fun i => algebraMap R S (t i)) α = 0 → c = 0 := by
    intro c hc
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples M Finset.univ c
    choose a ha using fun α => hb α (Finset.mem_univ α)
    have h0 : algebraMap R S (∑ α, a α ^ p * NilpotentLifting.monomial t α) = 0 := by
      rw [map_sum]
      simp_rw [map_mul, map_pow, ha, ← monomial_map p, Algebra.smul_def, mul_pow, mul_assoc, ← Finset.mul_sum, hc, mul_zero]
    obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff M S _).1 h0
    have hma : (fun α => (m : R) * a α) = 0 := by
      apply eq_zero_of_sum_pow_mul_monomial_eq_zero p ht
      have : ∑ α, ((m : R) * a α) ^ p * NilpotentLifting.monomial t α = (m : R) ^ (p - 1) * ((m : R) * ∑ α, a α ^ p * NilpotentLifting.monomial t α) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        have key : ((m : R) * a α) ^ p = (m : R) ^ (p - 1) * ((m : R) * a α ^ p) := by
          rw [mul_pow, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]
        rw [key]; ring
      rw [this, hm, mul_zero]
    funext α
    have h1 : (m : R) * a α = 0 := congrFun hma α
    have h2 : algebraMap R S (a α) = 0 := by
      have h3 := congrArg (algebraMap R S) h1
      rw [map_mul, map_zero] at h3
      exact (IsLocalization.map_units S m).mul_right_eq_zero.1 h3
    have h4 : algebraMap R S (b : R) * c α = 0 := by rw [← Algebra.smul_def, ← ha, h2]
    exact (IsLocalization.map_units S b).mul_right_eq_zero.1 h4
  intro z
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective M z
  obtain ⟨c, hc, -⟩ := ht (a * (s : R) ^ (p - 1))
  let c' : (Fin d → Fin p) → S := fun α => algebraMap R S (c α) * IsLocalization.mk' S (1 : R) s
  have hrep : IsLocalization.mk' S a s = ∑ α, c' α ^ p * NilpotentLifting.monomial (p := p) (fun i => algebraMap R S (t i)) α := by
    have hsum : ∑ α, c' α ^ p * NilpotentLifting.monomial (p := p) (fun i => algebraMap R S (t i)) α =
        IsLocalization.mk' S (1 : R) s ^ p * algebraMap R S (a * (s : R) ^ (p - 1)) := by
      rw [hc, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [c', monomial_map p, map_mul, map_pow, mul_pow]; ring
    rw [hsum, map_mul, map_pow]
    have hs1 : IsLocalization.mk' S (1 : R) s * algebraMap R S s = 1 := by
      rw [IsLocalization.mk'_spec, map_one]
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    calc algebraMap R S a * IsLocalization.mk' S (1 : R) s
        = algebraMap R S a * IsLocalization.mk' S (1 : R) s * (IsLocalization.mk' S (1 : R) s * algebraMap R S s) ^ (p - 1) := by
          rw [hs1, one_pow, mul_one]
      _ = IsLocalization.mk' S (1 : R) s ^ ((p - 1) + 1) * (algebraMap R S a * algebraMap R S s ^ (p - 1)) := by ring
      _ = _ := by rw [Nat.sub_add_cancel hp.out.one_lt.le]
  refine ⟨c', hrep, fun y hy => ?_⟩
  have hd : (fun α => y α - c' α) = 0 := by
    apply hzeroS
    simp_rw [sub_pow_char, sub_mul, Finset.sum_sub_distrib]
    rw [← hy, ← hrep, sub_self]
  funext α
  exact sub_eq_zero.1 (congrFun hd α)

theorem isPBasisOfRing_mul_unit_pow {L : Type*} [CommRing L] {d : ℕ} {t : Fin d → L} (ht : IsPBasisOfRing p t)
    (w : Fin d → Lˣ) : IsPBasisOfRing p (fun i => t i * (w i : L) ^ p) := by
  classical
  let U : (Fin d → Fin p) → Lˣ := fun α => ∏ i, w i ^ (α i : ℕ)
  have hmono : ∀ α, NilpotentLifting.monomial (p := p) (fun i => t i * (w i : L) ^ p) α = NilpotentLifting.monomial t α * ((U α : Lˣ) : L) ^ p := by
    intro α
    simp only [NilpotentLifting.monomial, U, Units.coe_prod, Units.val_pow_eq_pow_val, mul_pow, Finset.prod_mul_distrib,
      ← Finset.prod_pow, ← pow_mul, mul_comm p]
  have htr : ∀ c : (Fin d → Fin p) → L, ∑ α, c α ^ p * NilpotentLifting.monomial (p := p) (fun i => t i * (w i : L) ^ p) α =
      ∑ α, (c α * (U α : L)) ^ p * NilpotentLifting.monomial t α := by
    intro c
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hmono, mul_pow]; ring
  intro a
  obtain ⟨c, hc, hu⟩ := ht a
  refine ⟨fun α => c α * ((U α)⁻¹ : Lˣ), ?_, fun y hy => ?_⟩
  · show a = _
    rw [htr, hc]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [mul_assoc, Units.inv_mul, mul_one]
  · have hy' : a = ∑ α, y α ^ p * NilpotentLifting.monomial (p := p) (fun i => t i * (w i : L) ^ p) α := hy
    rw [htr] at hy'
    have := hu _ hy'
    funext α
    have h2 := congrFun this α
    rw [← h2, mul_assoc, Units.mul_inv, mul_one]

end

section

noncomputable def residueFieldEquivOfSurjective {L L2 : Type*} [CommRing L] [CommRing L2] [IsLocalRing L] [IsLocalRing L2]
    (g : L →+* L2) (hg : Function.Surjective g) : ResidueField L ≃+* ResidueField L2 :=
  haveI : IsLocalHom g := IsLocalHom.of_surjective g hg
  RingEquiv.ofBijective (ResidueField.map g) ⟨(ResidueField.map g).injective, fun z => by
    obtain ⟨z, rfl⟩ := residue_surjective z
    obtain ⟨y, rfl⟩ := hg z
    exact ⟨residue L y, by simp⟩⟩

variable {S T : Type*} [CommRing S] [CommRing T] {I : Ideal S} {J : Ideal T}

noncomputable def residueFieldEquivOfQuotientEquiv (e : S ⧸ I ≃+* T ⧸ J) (P : Ideal S) [P.IsPrime] (hIP : I ≤ P)
    (L : Type*) [CommRing L] [Algebra S L] [IsLocalization.AtPrime L P] [IsLocalRing L]
    (L' : Type*) [CommRing L'] [Algebra T L'] [(correspondingIdeal e P).IsPrime] [IsLocalization.AtPrime L' (correspondingIdeal e P)]
    [IsLocalRing L'] : ResidueField L ≃+* ResidueField L' := by
  have hP1 := isPrime_map_quotient_mk hIP
  have hJP : J ≤ correspondingIdeal e P := le_correspondingIdeal e P
  have hP2 := isPrime_map_quotient_mk hJP
  haveI := isLocalization_atPrime_quotient hIP L
  haveI := isLocalization_atPrime_quotient hJP L'
  haveI : IsLocalRing (L ⧸ I.map (algebraMap S L)) :=
    IsLocalization.AtPrime.isLocalRing _ (P.map (Ideal.Quotient.mk I))
  haveI : IsLocalRing (L' ⧸ J.map (algebraMap T L')) :=
    IsLocalization.AtPrime.isLocalRing _ ((correspondingIdeal e P).map (Ideal.Quotient.mk J))
  have H : (P.map (Ideal.Quotient.mk I)).primeCompl.map e.toMonoidHom =
      ((correspondingIdeal e P).map (Ideal.Quotient.mk J)).primeCompl := by
    have hm : ∀ z, z ∈ (correspondingIdeal e P).map (Ideal.Quotient.mk J) ↔ e.symm z ∈ P.map (Ideal.Quotient.mk I) := by
      intro z; rw [map_correspondingIdeal]; rfl
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩ hz
      apply hy
      have := (hm _).1 hz
      simpa using this
    · intro hz
      refine ⟨e.symm z, fun h => hz ((hm z).2 h), by simp⟩
  let E : (L ⧸ I.map (algebraMap S L)) ≃+* (L' ⧸ J.map (algebraMap T L')) :=
    IsLocalization.ringEquivOfRingEquiv _ _ e H
  exact (residueFieldEquivOfSurjective _ Ideal.Quotient.mk_surjective).trans
    ((ResidueField.mapEquiv E).trans (residueFieldEquivOfSurjective _ Ideal.Quotient.mk_surjective).symm)

end

end PBasisLocalization
end CompletedCoordinateChart
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
