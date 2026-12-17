import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.ExcellenceHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.PBasisDerivations.PBasisKaehlerDifferential
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace CompletedCoordinateChart
namespace PBasisLocalization

open IsLocalRing

variable (p : ℕ) [hp : Fact p.Prime]

theorem finrank_frobenius_range_eq_pow {L : Type*} [CommRing L] [Nontrivial L] [CharP L p] {D : ℕ} {t : Fin D → L}
    (ht : IsPBasisOfRing p t) : Module.finrank (frobenius L p).range L = p ^ D := by
  have h := isPBasisOverPthPowers_of_isPBasisOfRing (p := p) ht
  let B := Module.Basis.mk h.1 h.2.ge
  rw [Module.finrank_eq_card_basis B]
  simp

theorem card_eq_of_isPBasisOfRing {L : Type*} [CommRing L] [Nontrivial L] [CharP L p] {D D' : ℕ} {t : Fin D → L}
    {t' : Fin D' → L} (ht : IsPBasisOfRing p t) (ht' : IsPBasisOfRing p t') : D = D' := by
  have h1 := finrank_frobenius_range_eq_pow p ht
  rw [finrank_frobenius_range_eq_pow p ht'] at h1
  exact (Nat.pow_right_injective hp.out.two_le h1).symm

theorem charP_of_algebra {R L : Type*} [CommRing R] [CommRing L] [Algebra R L] [Nontrivial L] [CharP R p] :
    CharP L p :=
  (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast (algebraMap R L), CharP.cast_eq_zero, map_zero])

theorem exists_isPBasis_residueField_ringKrullDim_add_eq (hK2 : PBasisOfRegularLocalRing.{u} p) (hReg : KunzRegularity.{u} p) (κ : Type u) [Field κ] [CharP κ p]
    (hκ : (frobenius κ p).Finite) (Rb : Type u) [CommRing Rb] [Algebra κ Rb] [Algebra.EssFiniteType κ Rb]
    [IsNoetherianRing Rb] [CharP Rb p] {n : ℕ} (tb : Fin n → Rb) (htb : IsPBasisOfRing p tb) (Q : Ideal Rb)
    [Q.IsPrime] [CharP (ResidueField (Localization.AtPrime Q)) p] :
    ∃ (d : ℕ) (b : Fin d → ResidueField (Localization.AtPrime Q)),
      IsPBasis p b ∧ ringKrullDim (Localization.AtPrime Q) + (d : WithBot ℕ∞) = (n : WithBot ℕ∞) := by
  classical
  let L := Localization.AtPrime Q
  haveI : CharP L p := charP_of_algebra p (R := Rb)
  have hF : (frobenius Rb p).Finite := MixedTaylorPresentation.PBasisKaehler.finite_frobenius_of_isPBasisOfRing p tb htb
  obtain ⟨c, b, hb⟩ := exists_isPBasis_residueField p hF Q L
  refine ⟨c, b, hb, ?_⟩
  haveI hregL : IsRegularLocalRing L := hReg Rb n tb htb Q
  have hfg : Submodule.FG (maximalIdeal L) := IsNoetherian.noetherian (maximalIdeal L)
  obtain ⟨G, hGc, hGs⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hfg
  let u : Fin G.card → L := fun i => (G.equivFin.symm i : L)
  have hu : maximalIdeal L = Ideal.span (Set.range u) := by
    rw [← hGs]
    congr 1
    ext y
    constructor
    · intro hy; exact ⟨G.equivFin ⟨y, hy⟩, by simp [u]⟩
    · rintro ⟨i, rfl⟩; exact (G.equivFin.symm i).2
  have hdim : ringKrullDim L = ((G.card : ℕ∞) : WithBot ℕ∞) := by
    rw [← hregL.spanFinrank_maximalIdeal, ← hGc]; rfl
  choose W hW using fun j => residue_surjective (b j)
  have hbR : RegularParametersPBasis.IsPBasisOverPthPowers p (fun j => residue L (W j)) := by
    have : (fun j => residue L (W j)) = b := funext hW
    rw [this]
    exact isPBasisOverPthPowers_of_isPBasisOfRing (p := p) ((isPBasis_iff_isPBasisOfRing b).1 hb)
  have hdat : RegularParametersPBasis.RegularParametersAndResiduePBasis p κ L G.card c u W :=
    { ffin := hκ, eft := inferInstance, reg := hregL, dim := hdim, rsop := hu, pbasis := hbR }
  have h1 := hK2 κ L G.card c u W hdat
  have h2 : IsPBasisOfRing p (fun i => algebraMap Rb L (tb i)) := isPBasisOfRing_localization p Q.primeCompl htb
  have hcard := card_eq_of_isPBasisOfRing p h2 h1
  rw [hdim, hcard]
  norm_cast

end PBasisLocalization
end CompletedCoordinateChart
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
