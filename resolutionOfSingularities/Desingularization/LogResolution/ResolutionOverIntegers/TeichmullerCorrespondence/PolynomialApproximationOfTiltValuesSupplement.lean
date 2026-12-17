import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartMonomialPBasisCondition
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsPolynomialApproximatingTiltValues.UntiltNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.TeichmullerLift
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CharpolyMulMatrixFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.PolynomialApproximationOfTiltValues
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuotientByPowSubBasis
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltNormApproximation
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltNormApproximationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Mathlib
namespace Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.PolynomialApproximationOfTiltValuesSupplement
section
open Polynomial

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section

variable {n : ℕ} {S : Type w} [CommRing S]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.existsPolynomialApproximatingTiltValues_of_correspondenceExists (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S]
    (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) (hSh : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SharpSurjective V) (hCE : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceExists V n S) (hY3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRingMonicHasRoot V)
    (hPB : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartMonomialsFormPBasis p n S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsPolynomialApproximatingTiltValues V n S := by
  classical
  intro hAC C c m
  obtain ⟨x, hx⟩ := hPB C m c
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  set F := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsPolynomialApproximatingTiltValues.expansionPow p m x with hF
  set PS := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsPolynomialApproximatingTiltValues.mulMatrix (p ^ m) C.coord F).charpoly with hPS
  set D := Fintype.card (Fin n → Fin (p ^ m)) with hD
  refine ⟨D, fun i => PS.coeff (D - 1 - i), Fintype.card_pos, ?_⟩
  intro j τ₀ hL hξ
  set ξ := j (C.equation p) with hξdef
  have : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ) := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.isDomain V ξ hN hξ
  set η : S →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ := (Ideal.Quotient.mk (Ideal.span {ξ})).comp j with hη
  obtain ⟨l, hl, hroot, hpt⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsPolynomialApproximatingTiltValues.exists_charpoly_mulMatrix_eq_prod_X_sub_eval (hY3 hAC ξ hξ) (q := p ^ m) (fun i => η (C.coord i)) (MvPolynomial.map η F)
  have hPmap : PS.map η = (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsPolynomialApproximatingTiltValues.mulMatrix (p ^ m) (fun i => η (C.coord i)) (MvPolynomial.map η F)).charpoly := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsPolynomialApproximatingTiltValues.mulMatrix_map, Matrix.charpoly_map]
  let lam : Fin D → WittVector p O := fun k => Function.surjInv Ideal.Quotient.mk_surjective (l k)
  have hlam : ∀ k, Ideal.Quotient.mk (Ideal.span {ξ}) (lam k) = l k := fun k =>
    Function.surjInv_eq Ideal.Quotient.mk_surjective (l k)
  obtain ⟨-, -, -, -, -, -, hcongr, -, -, -, -⟩ := hN ξ hξ
  have hest : ∀ (τ' : S →+* O) (jτ' : S →+* WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift C τ' jτ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DefinesSamePoint j jτ' (C.equation p) →
      ∀ ρ : Fin n → O, (∀ i, ρ i ^ (p ^ m) = τ' (C.coord i)) → ∀ k,
        l k = MvPolynomial.eval (fun i => Ideal.Quotient.mk (Ideal.span {ξ})
          (WittVector.teichmuller p (ρ i))) (MvPolynomial.map η F) →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (lam k - WittVector.teichmuller p (τ' c)) ≤ V.v (∏ i, τ₀ i ^ C.α i) ^ m := by
    intro τ' jτ' hT hS ρ hρ k hk
    refine le_of_eq_of_le (hcongr _ _ ?_) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsPolynomialApproximatingTiltValues.untiltNorm_sum_pow_sub_teichmuller_le hN hL hξ hT hS m x hx ρ hρ)
    rw [sub_sub_sub_cancel_right]
    refine Ideal.Quotient.eq.1 ?_
    rw [hlam, hk, hF, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsPolynomialApproximatingTiltValues.eval_map_expansionPow, map_pow, map_sum]
    simp only [map_mul, map_prod, map_pow, hη, RingHom.comp_apply]
  refine ⟨lam, ?_, ?_, ?_⟩
  · have hmon : (PS.map η).Monic := (Matrix.charpoly_monic _).map η
    have hdeg : (PS.map η).natDegree = D := by rw [hPmap]; exact Matrix.charpoly_natDegree_eq_dim _
    have e1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsPolynomialApproximatingTiltValues.X_pow_add_sum_coeff_eq_of_monic _ hmon hdeg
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
    have hσq : ∀ i, j (C.coord i) - WittVector.teichmuller p (σ i ^ (p ^ m)) ∈ Ideal.span {j (C.equation p)} := by
      intro i
      refine Ideal.Quotient.eq.1 ?_
      rw [map_pow, map_pow, hσ, hθq]
      rfl
    obtain ⟨τ', hτt, hcorr, hsame⟩ := hCE hAC C j τ₀ (fun i => σ i ^ (p ^ m)) hL hξ hσq
    obtain ⟨jτ', hjτ'⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_unique_teichmuller_lift (p := p) (O := O) n S C τ').exists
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
    have hθ : ∀ i, (fun i => Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p (ρ i))) i ^ (p ^ m)
        = η (C.coord i) := by
      intro i
      rw [← map_pow, ← map_pow, hρ, ← hT.2 i, hη, RingHom.comp_apply]
      exact (Ideal.Quotient.eq.2 (hS.2 (C.coord i))).symm
    obtain ⟨k, hk⟩ := hpt _ hθ
    exact ⟨k, hest τ' jτ' hT hS ρ hρ k hk⟩

end

end Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.PolynomialApproximationOfTiltValuesSupplement
