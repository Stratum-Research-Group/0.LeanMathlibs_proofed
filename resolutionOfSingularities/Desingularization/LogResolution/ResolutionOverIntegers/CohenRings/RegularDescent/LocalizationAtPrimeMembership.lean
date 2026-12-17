import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.KernelSpanMonomialProduct
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace LocalTiltPresentation

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient

universe u

theorem exists_mul_mem_of_algebraMap_mem_map_atPrime {P : Type*} [CommRing P] (z : Ideal P) [z.IsPrime] (I : Ideal P) {G : P}
    (hG : algebraMap P (Localization.AtPrime z) G ∈ I.map (algebraMap P (Localization.AtPrime z))) :
    ∃ t ∉ z, t * G ∈ I := by
  obtain ⟨⟨i, t⟩, hit⟩ := (IsLocalization.mem_map_algebraMap_iff z.primeCompl _).mp hG
  rw [← map_mul] at hit
  obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists z.primeCompl _).mp hit
  refine ⟨u.1 * t.1, fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim u.2 t.2, ?_⟩
  have : u.1 * t.1 * G = u.1 * i.1 := by rw [← hu]; ring
  rw [this]; exact I.mul_mem_left _ i.2

theorem exists_forall_mul_mem_of_fg {P : Type*} [CommRing P] (z : Ideal P) [z.IsPrime] (K I : Ideal P) (hK : K.FG)
    (h : ∀ e ∈ K, ∃ t ∉ z, t * e ∈ I) : ∃ s ∉ z, ∀ G ∈ K, s * G ∈ I := by
  classical
  obtain ⟨T, rfl⟩ := hK
  have h' : ∀ e ∈ T, ∃ t ∉ z, t * e ∈ I := fun e he => h e (Ideal.subset_span he)
  choose! t ht using h'
  refine ⟨∏ e ∈ T, t e, fun hmem => ?_, fun G hG => ?_⟩
  · obtain ⟨e, he, hez⟩ := (Ideal.IsPrime.prod_mem_iff (p := z)).mp hmem
    exact (ht e he).1 hez
  · induction hG using Submodule.span_induction with
    | mem e he =>
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem t he
      rw [hc, mul_comm (t e) c, mul_assoc]; exact I.mul_mem_left _ (ht e he).2
    | zero => rw [mul_zero]; exact I.zero_mem
    | add a b _ _ ha hb => rw [mul_add]; exact I.add_mem ha hb
    | smul c a _ ha => rw [smul_eq_mul, mul_left_comm]; exact I.mul_mem_left _ ha

theorem exists_mul_mem_of_ker_localizationAtPrime_eq_sup {P : Type*} [CommRing P] [IsNoetherianRing P] (z : Ideal P) [z.IsPrime] {M : Type*}
    [CommRing M] (πB : Localization.AtPrime z →+* M) {k : ℕ} (g : Fin k → P) (w : P)
    (hker : RingHom.ker πB = spanRange (fun j => algebraMap P (Localization.AtPrime z) (g j)) ⊔
      Ideal.span {algebraMap P (Localization.AtPrime z) w})
    (hreg : IsSMulRegular (Localization.AtPrime z ⧸ spanRange (fun j => algebraMap P (Localization.AtPrime z) (g j)))
      (Ideal.Quotient.mk (spanRange (fun j => algebraMap P (Localization.AtPrime z) (g j)))
        (algebraMap P (Localization.AtPrime z) w))) :
    ∃ s ∉ z, (∀ G, πB (algebraMap P _ G) = 0 → s * G ∈ spanRange g ⊔ Ideal.span {w}) ∧
      (∀ G, G * w ∈ spanRange g → s * G ∈ spanRange g) := by
  set B := Localization.AtPrime z
  have hJ : (spanRange g ⊔ Ideal.span {w}).map (algebraMap P B) = RingHom.ker πB := by
    rw [hker, Ideal.map_sup, map_spanRange, Ideal.map_span, Set.image_singleton]
  have hg : (spanRange g).map (algebraMap P B) = spanRange (fun j => algebraMap P B (g j)) := map_spanRange _ _
  obtain ⟨s1, hs1, h1⟩ := exists_forall_mul_mem_of_fg z (RingHom.ker (πB.comp (algebraMap P B)))
    (spanRange g ⊔ Ideal.span {w}) (IsNoetherian.noetherian _) (fun e he => by
      apply exists_mul_mem_of_algebraMap_mem_map_atPrime z
      rw [hJ]; exact he)
  obtain ⟨N, hN⟩ : ∃ N : Ideal P, ∀ d, d ∈ N ↔ d * w ∈ spanRange g :=
    ⟨{ carrier := {d | d * w ∈ spanRange g}
       add_mem' := fun {a b} ha hb => by
         simp only [Set.mem_setOf_eq, add_mul] at *; exact Ideal.add_mem _ ha hb
       zero_mem' := by simp only [Set.mem_setOf_eq, zero_mul]; exact Ideal.zero_mem _
       smul_mem' := fun c d hd => by
         simp only [Set.mem_setOf_eq, smul_eq_mul, mul_assoc] at *; exact Ideal.mul_mem_left _ _ hd },
      fun d => Iff.rfl⟩
  obtain ⟨s2, hs2, h2⟩ := exists_forall_mul_mem_of_fg z N (spanRange g) (IsNoetherian.noetherian _) (fun d hd => by
    apply exists_mul_mem_of_algebraMap_mem_map_atPrime z
    have hdw : d * w ∈ spanRange g := (hN d).mp hd
    rw [hg, ← Ideal.Quotient.eq_zero_iff_mem]
    apply hreg
    simp only [smul_eq_mul, mul_zero]
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, ← hg, mul_comm]
    exact Ideal.mem_map_of_mem _ hdw)
  refine ⟨s1 * s2, fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hs1 hs2, fun G hG => ?_, fun G hG => ?_⟩
  · rw [mul_comm s1, mul_assoc]; exact Ideal.mul_mem_left _ _ (h1 G hG)
  · rw [mul_assoc]; exact Ideal.mul_mem_left _ _ (h2 G ((hN G).mpr hG))

end LocalTiltPresentation
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
