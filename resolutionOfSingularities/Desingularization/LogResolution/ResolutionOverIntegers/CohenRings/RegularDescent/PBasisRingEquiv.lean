import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.KunzRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.AdicCompletenessFlatness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisPairAdicCompletion
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace DefiningEquationQuotient
open IsLocalRing

variable {p : ℕ} [hp : Fact p.Prime]

theorem isPBasis_of_cohenRingIsPBasis_field {k : Type u} [Field k] [CharP k p] {c : ℕ} {b : Fin c → k} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasis p b) :
    Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p b := by
  rw [Desingularization.LogResolution.PBasisDegree.PDegree.isPBasis_iff]
  exact ⟨(Desingularization.LogResolution.PBasisDegree.PDegree.top_le_span_pMonomial_iff p b).1 (eq_top_iff.1 h.2),
    (Desingularization.LogResolution.PBasisDegree.PDegree.linearIndependent_pMonomial_iff p b).1 h.1⟩

theorem isPBasis_comp_ringEquiv {k k' : Type*} [CommRing k] [CommRing k'] (e : k ≃+* k') {c : ℕ} {b : Fin c → k}
    (h : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p b) : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (fun i => e (b i)) := by
  intro f
  obtain ⟨a, ha, hu⟩ := h (e.symm f)
  refine ⟨fun I => e (a I), ?_, fun a' ha' => ?_⟩
  · apply e.symm.injective
    rw [ha]
    simp only [map_sum, map_mul, map_pow, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial, map_prod, RingEquiv.symm_apply_apply]
  · have key := hu (fun I => e.symm (a' I)) (by
      rw [ha']
      simp only [map_sum, map_mul, map_pow, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial, map_prod, RingEquiv.symm_apply_apply])
    funext I
    rw [← key]
    simp

theorem isPBasis_map_ringEquiv {k k' : Type u} [Field k] [Field k'] [CharP k p] [CharP k' p] (e : k ≃+* k') {c : ℕ}
    {b : Fin c → k} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasis p b) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasis p (fun i => e (b i)) :=
  isPBasis_field_of_base_isPBasis (isPBasis_comp_ringEquiv e (isPBasis_of_cohenRingIsPBasis_field h))

noncomputable def residueFieldQuotientEquiv (T : Type*) [CommRing T] [IsLocalRing T] (I : Ideal T) [IsLocalRing (T ⧸ I)] :
    ResidueField T ≃+* ResidueField (T ⧸ I) := by
  haveI : IsLocalHom (Ideal.Quotient.mk I) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  refine RingEquiv.ofBijective (ResidueField.map (Ideal.Quotient.mk I)) ⟨(ResidueField.map _).injective, ?_⟩
  intro y
  obtain ⟨z, rfl⟩ := residue_surjective y
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨residue T t, ResidueField.map_residue _ _⟩

theorem ne_zero_of_isPBasisOfRing {R : Type u} [CommRing R] [CharP R p] [Nontrivial R] {d : ℕ} {t : Fin d → R}
    (ht : IsPBasisOfRing p t) (i : Fin d) : t i ≠ 0 := by
  obtain ⟨b, hb⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedTaylorPresentation.PBasisKaehler.exists_basis_kaehlerDifferential_of_isPBasisOfRing p t ht
  intro h0
  have hne := b.ne_zero i
  rw [hb i, h0, map_zero] at hne
  exact hne rfl

end DefiningEquationQuotient
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
