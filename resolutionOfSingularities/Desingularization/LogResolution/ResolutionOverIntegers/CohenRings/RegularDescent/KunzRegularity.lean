import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisTheorems
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.PBasisDerivations.PBasisKaehlerDifferential
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.ExcellenceHypotheses
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace DefiningEquationQuotient
open IsLocalRing

variable {p : ℕ} [hp : Fact p.Prime]

theorem isPBasis_field_of_base_isPBasis {k : Type u} [Field k] [CharP k p] {c : ℕ} {b : Fin c → k} (h : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p b) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasis p b := by
  rw [Desingularization.LogResolution.PBasisDegree.PDegree.isPBasis_iff] at h
  exact ⟨(Desingularization.LogResolution.PBasisDegree.PDegree.linearIndependent_pMonomial_iff p b).2 h.2, eq_top_iff.2 ((Desingularization.LogResolution.PBasisDegree.PDegree.top_le_span_pMonomial_iff p b).2 h.1)⟩

noncomputable def equivLocalizationAtMaximalIdeal (R : Type u) [CommRing R] [IsLocalRing R] :
    R ≃+* Localization.AtPrime (maximalIdeal R) :=
  (IsLocalization.atUnits R (maximalIdeal R).primeCompl (S := Localization.AtPrime (maximalIdeal R))
    (fun x hx => by
      rw [IsUnit.mem_submonoid_iff]
      by_contra h
      exact hx ((mem_maximalIdeal x).2 h))).toRingEquiv

theorem isRegularLocalRing_of_kunzRegularity (hK : KunzRegularity.{u} p) (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CharP R p] {n : ℕ} (t : Fin n → R) (ht : IsPBasisOfRing p t) : IsRegularLocalRing R := by
  have := hK R n t ht (maximalIdeal R)
  exact IsRegularLocalRing.of_ringEquiv (equivLocalizationAtMaximalIdeal R).symm

theorem frobenius_finite_residueField (R : Type u) [CommRing R] [IsLocalRing R] [CharP R p] [CharP (ResidueField R) p]
    (hF : (frobenius R p).Finite) : (frobenius (ResidueField R) p).Finite := by
  have h1 : ((residue R).comp (frobenius R p)).Finite :=
    RingHom.Finite.comp (RingHom.Finite.of_surjective _ residue_surjective) hF
  have h2 : (residue R).comp (frobenius R p) = (frobenius (ResidueField R) p).comp (residue R) := by
    ext x; simp [frobenius_def]
  rw [h2] at h1
  exact RingHom.Finite.of_comp_finite h1

end DefiningEquationQuotient
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace DefiningEquationQuotient
open IsLocalRing

variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_residueField_isPBasis_krullDim_add_eq (hK : KunzRegularity.{u} p) (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CharP R p]
    [CharP (ResidueField R) p] {n : ℕ} (t : Fin n → R) (ht : IsPBasisOfRing p t) :
    IsDomain R ∧ ∃ (c : ℕ) (b : Fin c → ResidueField R), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasis p b ∧
      ringKrullDim R + (c : WithBot ℕ∞) = (n : WithBot ℕ∞) := by
  classical
  have hreg := isRegularLocalRing_of_kunzRegularity hK R t ht
  have hdom : IsDomain R := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain R
  refine ⟨hdom, ?_⟩
  have hF : (frobenius R p).Finite := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedTaylorPresentation.PBasisKaehler.finite_frobenius_of_isPBasisOfRing p t ht
  have hFk := frobenius_finite_residueField (p := p) R hF
  obtain ⟨⟨c, Wb, hWb⟩, -⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p (ResidueField R) hFk
  have hfg : (maximalIdeal R).FG := (IsNoetherian.noetherian _)
  obtain ⟨s, hs, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hfg
  set d := s.card with hd
  let u : Fin d → R := fun i => (s.equivFin.symm i : R)
  have hu : Ideal.span (Set.range u) = maximalIdeal R := by
    have : Set.range u = (s : Set R) := by
      ext x; constructor
      · rintro ⟨i, rfl⟩; exact (s.equivFin.symm i).2
      · intro hx; exact ⟨s.equivFin ⟨x, hx⟩, by simp [u]⟩
    rw [this]; exact hspan
  have hdim : ringKrullDim R = (d : WithBot ℕ∞) := by
    rw [← hreg.spanFinrank_maximalIdeal]; exact congrArg (fun k : ℕ => (k : WithBot ℕ∞)) (hs.symm.trans hd)
  choose W hW using fun i => residue_surjective (R := R) (Wb i)
  have hWp : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (residue R ∘ W) := by
    have : residue R ∘ W = Wb := funext hW
    rw [this]; exact hWb
  have hpb := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.isPBasisRegularParamsAppendResidueLift p R hreg hF d c u W hu hdim hWp
  obtain ⟨b1, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedTaylorPresentation.PBasisKaehler.exists_basis_kaehlerDifferential_of_isPBasisOfRing p t ht
  obtain ⟨b2, -⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.kaehlerBasisOfPBasis p R (Fin.append u W) hpb
  have hcard : n = d + c := by
    have e := b1.indexEquiv b2
    simpa using Fintype.card_congr e
  refine ⟨c, Wb, isPBasis_field_of_base_isPBasis hWb, ?_⟩
  rw [hdim, hcard]; push_cast; rfl

end DefiningEquationQuotient
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
