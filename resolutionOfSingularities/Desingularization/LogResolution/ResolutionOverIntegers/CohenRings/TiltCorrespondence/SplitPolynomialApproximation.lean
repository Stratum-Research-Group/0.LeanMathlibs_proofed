import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltNormComparison
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartMonomialsPBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.VanishingOnBall
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerLift
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CharpolyMulMatrixFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.UntiltNormPowerSums
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.PolynomialApproximationOfTiltValues
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsPolynomialApproximatingTiltValues end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsPolynomialApproximatingTiltValues
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Polynomial

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace ExistsSplitPolynomialApproximatingTilts
end ExistsSplitPolynomialApproximatingTilts

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsSplitPolynomialApproximatingTilts Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsPolynomialApproximatingTiltValues in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsSplitPolynomialApproximatingTilts_of_pBasis (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S]
    (hN : UntiltNormIsValuation V) (hSh : SharpSurjective V) (hEveryPointCorrespondsToTilt : EveryPointCorrespondsToTilt V n S) (hY3 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingMonicHasRoot V)
    (hPB : ChartMonomialsFormPBasis p n S) : ExistsSplitPolynomialApproximatingTilts V n S := by
  classical
  intro hAC C c m
  obtain ⟨x, hx⟩ := hPB C m c
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  set F := expansionPow p m x with hF
  set PS := (mulMatrix (p ^ m) C.coord F).charpoly with hPS
  set D := Fintype.card (Fin n → Fin (p ^ m)) with hD
  refine ⟨D, fun i => PS.coeff (D - 1 - i), Fintype.card_pos, ?_⟩
  intro j τ₀ hL hξ
  set ξ := j (C.definingEquation p) with hξdef
  have : IsDomain (UntiltRing V ξ) := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.isDomain V ξ hN hξ
  set η : S →+* UntiltRing V ξ := (Ideal.Quotient.mk (Ideal.span {ξ})).comp j with hη
  obtain ⟨l, hl, hroot, hpt⟩ := exists_charpoly_mulMatrix_eq_prod_X_sub_eval (hY3 hAC ξ hξ) (q := p ^ m) (fun i => η (C.coord i)) (MvPolynomial.map η F)
  have hPmap : PS.map η = (mulMatrix (p ^ m) (fun i => η (C.coord i)) (MvPolynomial.map η F)).charpoly := by
    rw [← mulMatrix_map, Matrix.charpoly_map]
  let lam : Fin D → WittVector p O := fun k => Function.surjInv Ideal.Quotient.mk_surjective (l k)
  have hlam : ∀ k, Ideal.Quotient.mk (Ideal.span {ξ}) (lam k) = l k := fun k =>
    Function.surjInv_eq Ideal.Quotient.mk_surjective (l k)
  obtain ⟨-, -, -, -, -, -, hcongr, -, -, -, -⟩ := hN ξ hξ
  have hest : ∀ (τ' : S →+* O) (jτ' : S →+* WittVector p O), IsTeichmullerLift C τ' jτ' → DefinesSamePoint j jτ' (C.definingEquation p) →
      ∀ ρ : Fin n → O, (∀ i, ρ i ^ (p ^ m) = τ' (C.coord i)) → ∀ k,
        l k = MvPolynomial.eval (fun i => Ideal.Quotient.mk (Ideal.span {ξ})
          (WittVector.teichmuller p (ρ i))) (MvPolynomial.map η F) →
        untiltNorm V ξ (lam k - WittVector.teichmuller p (τ' c)) ≤ V.v (∏ i, τ₀ i ^ C.α i) ^ m := by
    intro τ' jτ' hT hS ρ hρ k hk
    refine le_of_eq_of_le (hcongr _ _ ?_) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsSplitPolynomialApproximatingTilts.untiltNorm_sum_pow_sub_teichmuller_le hN hL hξ hT hS m x hx ρ hρ)
    rw [sub_sub_sub_cancel_right]
    refine Ideal.Quotient.eq.1 ?_
    rw [hlam, hk, hF, eval_map_expansionPow, map_pow, map_sum]
    simp only [map_mul, map_prod, map_pow, hη, RingHom.comp_apply]
  refine ⟨lam, ?_, ?_, ?_⟩
  · have hmon : (PS.map η).Monic := (Matrix.charpoly_monic _).map η
    have hdeg : (PS.map η).natDegree = D := by rw [hPmap]; exact Matrix.charpoly_natDegree_eq_dim _
    have e1 := X_pow_add_sum_coeff_eq_of_monic _ hmon hdeg
    simp_rw [Polynomial.coeff_map] at e1
    refine e1.trans ?_
    rw [hPmap, hl]
    exact Finset.prod_congr rfl fun k _ => by rw [hlam]
  · intro k
    obtain ⟨θ, hθq, hθF⟩ := hroot k
    have hsh : ∀ i, ∃ σ : O, Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p σ) = θ i := by
      intro i
      obtain ⟨σ, hσ⟩ := hSh ξ hξ (Function.surjInv Ideal.Quotient.mk_surjective (θ i))
      refine ⟨σ, ?_⟩
      rw [← Function.surjInv_eq Ideal.Quotient.mk_surjective (θ i)]
      exact (Ideal.Quotient.eq.2 hσ).symm
    choose σ hσ using hsh
    have hσq : ∀ i, j (C.coord i) - WittVector.teichmuller p (σ i ^ (p ^ m)) ∈ Ideal.span {j (C.definingEquation p)} := by
      intro i
      refine Ideal.Quotient.eq.1 ?_
      rw [map_pow, map_pow, hσ, hθq]
      rfl
    obtain ⟨τ', hτt, hcorr, hsame⟩ := hEveryPointCorrespondsToTilt hAC C j τ₀ (fun i => σ i ^ (p ^ m)) hL hξ hσq
    obtain ⟨jτ', hjτ'⟩ := (existsUniqueTeichmullerLift (p := p) (O := O) n S C τ').exists
    refine ⟨τ', jτ', hcorr.1, hjτ', hsame jτ' hjτ',
      hest τ' jτ' hjτ' (hsame jτ' hjτ') σ (fun i => (hτt i).symm) k ?_⟩
    rw [← hθF]
    have hf : θ = fun i => Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p (σ i)) :=
      funext fun i => (hσ i).symm
    rw [hf]
  · intro τ' jτ' _ hT hS
    set ρ : Fin n → O := fun i => (iterateFrobeniusEquiv O p m).symm (τ' (C.coord i)) with hρdef
    have hρ : ∀ i, ρ i ^ (p ^ m) = τ' (C.coord i) := fun i => by
      rw [← iterateFrobeniusEquiv_def, hρdef, RingEquiv.apply_symm_apply]
    have hθ : ∀ i, (fun i => Ideal.Quotient.mk (Ideal.span {ξ})
        (WittVector.teichmuller p (ρ i))) i ^ (p ^ m) = η (C.coord i) := by
      intro i
      rw [← map_pow, ← map_pow, hρ, ← hT.2 i, hη, RingHom.comp_apply]
      exact (Ideal.Quotient.eq.2 (hS.2 (C.coord i))).symm
    obtain ⟨k, hk⟩ := hpt _ hθ
    exact ⟨k, hest τ' jτ' hT hS ρ hρ k hk⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
