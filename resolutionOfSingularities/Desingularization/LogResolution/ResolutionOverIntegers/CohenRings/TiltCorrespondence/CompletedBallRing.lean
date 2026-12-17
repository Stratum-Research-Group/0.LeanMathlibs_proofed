import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltNormComparison
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisPairAdicCompletion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.RestrictedPowerSeries
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.SupBallNormPowEqTiltMaxNorm
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

universe w

noncomputable section

variable {p n : ℕ} {S : Type w} [CommRing S]

abbrev localizedPolynomialRing (n : ℕ) (S : Type w) [CommRing S] : Type w := Localization.Away (1 : MvPolynomial (Fin n) S)

def polynomialToLocalization : MvPolynomial (Fin n) S →+* localizedPolynomialRing n S := algebraMap _ _

def logMonomial (C : StrictLogChart p n S) (γ : Fin n → ℕ) : S := ∏ i, C.coord i ^ γ i

def completionIdeal (C : StrictLogChart p n S) (γ : Fin n → ℕ) : Ideal (localizedPolynomialRing n S) :=
  Ideal.span {(p : localizedPolynomialRing n S), polynomialToLocalization (MvPolynomial.C C.monomial), polynomialToLocalization (MvPolynomial.C (logMonomial C γ))}

abbrev completedBallRing (C : StrictLogChart p n S) (γ : Fin n → ℕ) : Type w := AdicCompletion (completionIdeal C γ) (localizedPolynomialRing n S)

def polynomialToCompletion (C : StrictLogChart p n S) (γ : Fin n → ℕ) : MvPolynomial (Fin n) S →+* completedBallRing C γ :=
  (algebraMap (localizedPolynomialRing n S) (completedBallRing C γ)).comp polynomialToLocalization

def baseToCompletion (C : StrictLogChart p n S) (γ : Fin n → ℕ) : S →+* completedBallRing C γ := (polynomialToCompletion C γ).comp MvPolynomial.C

def ballCoordinate (C : StrictLogChart p n S) (γ : Fin n → ℕ) (i : Fin n) : completedBallRing C γ := polynomialToCompletion C γ (MvPolynomial.X i)

def chartCoordinates (C : StrictLogChart p n S) : Fin (n + n) → MvPolynomial (Fin n) S :=
  Fin.append (fun i => MvPolynomial.C (C.coord i)) (fun j => MvPolynomial.X j)

theorem fg_adicIdeal (C : StrictLogChart p n S) (γ : Fin n → ℕ) : (completionIdeal C γ).FG := by
  classical
  exact ⟨{(p : localizedPolynomialRing n S), polynomialToLocalization (MvPolynomial.C C.monomial), polynomialToLocalization (MvPolynomial.C (logMonomial C γ))}, by simp [completionIdeal]⟩

theorem isAdicComplete_map_adicIdeal (C : StrictLogChart p n S) (γ : Fin n → ℕ) :
    IsAdicComplete ((completionIdeal C γ).map (algebraMap (localizedPolynomialRing n S) (completedBallRing C γ))) (completedBallRing C γ) :=
  AdicCompletion.isAdicComplete_self _ (fg_adicIdeal C γ)

theorem isAdicComplete_of_fg_of_le_map_adicIdeal (C : StrictLogChart p n S) (γ : Fin n → ℕ) (J : Ideal (completedBallRing C γ)) (hJ : J.FG)
    (hle : J ≤ (completionIdeal C γ).map (algebraMap (localizedPolynomialRing n S) (completedBallRing C γ))) : IsAdicComplete J (completedBallRing C γ) :=
  Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdicLimitCongruence.isAdicComplete_of_le_of_fg _ (isAdicComplete_map_adicIdeal C γ) J hJ hle

theorem natCast_p_mem_map_adicIdeal (C : StrictLogChart p n S) (γ : Fin n → ℕ) :
    (p : completedBallRing C γ) ∈ (completionIdeal C γ).map (algebraMap (localizedPolynomialRing n S) (completedBallRing C γ)) := by
  have h := Ideal.mem_map_of_mem (algebraMap (localizedPolynomialRing n S) (completedBallRing C γ)) (Ideal.subset_span (Set.mem_insert _ _) :
    (p : localizedPolynomialRing n S) ∈ completionIdeal C γ)
  rwa [map_natCast] at h

theorem monomial_mem_map_adicIdeal (C : StrictLogChart p n S) (γ : Fin n → ℕ) :
    baseToCompletion C γ C.monomial ∈ (completionIdeal C γ).map (algebraMap (localizedPolynomialRing n S) (completedBallRing C γ)) :=
  Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))

theorem gammaMonomial_mem_map_adicIdeal (C : StrictLogChart p n S) (γ : Fin n → ℕ) :
    baseToCompletion C γ (logMonomial C γ) ∈ (completionIdeal C γ).map (algebraMap (localizedPolynomialRing n S) (completedBallRing C γ)) :=
  Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))

section
variable [hp : Fact p.Prime]

theorem ker_map_mk_span_natCast_eq_span : RingHom.ker (MvPolynomial.map (σ := Fin n) (Ideal.Quotient.mk (Ideal.span {(p : S)}))) =
    Ideal.span {((p : ℕ) : MvPolynomial (Fin n) S)} := by
  refine Ideal.ext fun r => ?_
  rw [RingHom.mem_ker]
  constructor
  · intro h1
    rw [Ideal.mem_span_singleton, ← map_natCast (MvPolynomial.C (σ := Fin n) (R := S)),
      MvPolynomial.C_dvd_iff_dvd_coeff]
    intro e
    have := congrArg (MvPolynomial.coeff e) h1
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton] at this
    exact this
  · intro h
    exact PBasisPair.map_quotientMk_eq_zero_of_mem_span_natCast (p := p) r h

theorem isPBasis_mod_p_coordinates (C : StrictLogChart p n S) :
    NilpotentLifting.IsPBasis p (fun k => Ideal.Quotient.mk (Ideal.span {(p : MvPolynomial (Fin n) S)}) (chartCoordinates C k)) := by
  have hpb : NilpotentLifting.IsPBasis p (fun i => Ideal.Quotient.mk (Ideal.span {(p : S)}) (C.coord i)) := C.fpair.2.2
  apply PBasisPair.isPBasis_mk_of_ker_eq_span (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {(p : S)})))
    (MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective) ker_map_mk_span_natCast_eq_span
  have e : (fun k => MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {(p : S)})) (chartCoordinates C k)) =
      Fin.append (fun i => MvPolynomial.C (Ideal.Quotient.mk (Ideal.span {(p : S)}) (C.coord i)))
        (fun j => (MvPolynomial.X j : MvPolynomial (Fin n) (S ⧸ Ideal.span {(p : S)}))) := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [chartCoordinates, Fin.append_left, MvPolynomial.map_C]
    · simp only [chartCoordinates, Fin.append_right, MvPolynomial.map_X]
  rw [e]
  exact PBasisPair.isPBasis_mvPolynomial_of_natCast_eq_zero PBasisPair.natCast_quotient_span_self_eq_zero hpb

end

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.SupBallNormPowEqTiltMaxNorm
