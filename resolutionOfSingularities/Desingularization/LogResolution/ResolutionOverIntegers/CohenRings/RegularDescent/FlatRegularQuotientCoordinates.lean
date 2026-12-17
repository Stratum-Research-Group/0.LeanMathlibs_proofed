import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.RegularityOfLocalizations
universe w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace RegularQuotientFlatDescent

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type w} [CommRing S]

theorem exists_localization_quotient_ringEquiv (C : StrictLogChart p n S) (z : Ideal S) [z.IsPrime] (hFFz : C.definingEquation p ∈ z)
    [(z.map (Ideal.Quotient.mk (Ideal.span {C.definingEquation p}))).IsPrime] :
    ∃ e : (Localization.AtPrime z ⧸ Ideal.span {algebraMap S (Localization.AtPrime z) (C.definingEquation p)}) ≃+*
        Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {C.definingEquation p}))),
      ∀ s : S, e (Ideal.Quotient.mk _ (algebraMap S _ s)) =
        algebraMap (S ⧸ Ideal.span {C.definingEquation p}) _ (Ideal.Quotient.mk _ s) := by
  set K := Ideal.span {C.definingEquation p}
  set L := Localization.AtPrime z
  have hK : K ≤ z := (Ideal.span_singleton_le_iff_mem _).2 hFFz
  have hM : Algebra.algebraMapSubmonoid (S ⧸ K) z.primeCompl =
      (z.map (Ideal.Quotient.mk K)).primeCompl := by
    ext y
    simp only [Algebra.algebraMapSubmonoid, Submonoid.mem_map, Ideal.Quotient.algebraMap_eq,
      Ideal.mem_primeCompl_iff]
    constructor
    · rintro ⟨s, hs, rfl⟩ h
      exact hs ((Ideal.mem_quotient_iff_mem hK).1 h)
    · intro hy
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨s, fun h => hy ((Ideal.mem_quotient_iff_mem hK).2 h), rfl⟩
  have inst : IsLocalization (Algebra.algebraMapSubmonoid (S ⧸ K) z.primeCompl)
      (L ⧸ K.map (algebraMap S L)) := inferInstance
  rw [hM] at inst
  let e := IsLocalization.algEquiv (z.map (Ideal.Quotient.mk K)).primeCompl
    (L ⧸ K.map (algebraMap S L)) (Localization.AtPrime (z.map (Ideal.Quotient.mk K)))
  have hKm : K.map (algebraMap S L) = Ideal.span {algebraMap S L (C.definingEquation p)} := by
    rw [Ideal.map_span, Set.image_singleton]
  refine ⟨(Ideal.quotEquivOfEq hKm.symm).trans e.toRingEquiv, fun s => ?_⟩
  exact Eq.trans rfl (e.commutes (Ideal.Quotient.mk K s))

end RegularQuotientFlatDescent
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
