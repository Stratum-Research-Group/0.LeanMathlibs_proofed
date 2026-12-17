import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.TeichmullerLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBaseCohenRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisPairAppend
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FormalEtaleLifts.FormalEtaleLiftCriteria
import Mathlib.RingTheory.WittVector.Complete
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift

open MvPolynomial IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u

section
variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem frobenius_teichmuller (b : O) :
    WittVector.frobenius (WittVector.teichmuller p b) = WittVector.teichmuller p b ^ p := by
  rw [WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller, frobenius_def, map_pow]

theorem frobenius_sub_pow_mem_span_natCast (w : WittVector p O) :
    WittVector.frobenius w - w ^ p ∈ Ideal.span {(p : WittVector p O)} := by
  rw [← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, map_pow]
  have h : WittVector.constantCoeff (WittVector.frobenius w) = (WittVector.constantCoeff w) ^ p := by
    simp [WittVector.constantCoeff]
  rw [h, sub_self]

end

theorem teichmullerLiftCommFrobenius (p : ℕ) [Fact p.Prime] : TeichmullerLiftCommFrobenius.{u} p := by
  intro S _ d x hx Φ hΦ O _ _ _ b j hj
  have hT := WeightedFiltrationFrobeniusLift.formalEtaleTarget_span_natCast_of_isAdicComplete p (WittVector.isAdicCompleteIdealSpanP (p := p) (k := O))
  refine FormalEtaleLiftUniqueness.formalEtaleLiftUnique p S d x hx (WittVector p O) _ _ hT _ _ (fun i => ?_) (fun a => ?_)
  · simp only [RingHom.comp_apply]
    rw [hj, hΦ.1 i, map_pow, hj, frobenius_teichmuller]
  · simp only [RingHom.comp_apply]
    have h1 := frobenius_sub_pow_mem_span_natCast (j a)
    have h2 : j (Φ a) - j a ^ p ∈ Ideal.span {(p : WittVector p O)} := by
      obtain ⟨c, hc⟩ := hΦ.2 a
      rw [Ideal.mem_span_singleton, ← map_pow, ← map_sub, hc, map_mul, map_natCast]
      exact dvd_mul_right _ _
    have : WittVector.frobenius (j a) - j (Φ a) =
        (WittVector.frobenius (j a) - j a ^ p) - (j (Φ a) - j a ^ p) := by ring
    rw [this]
    exact Ideal.sub_mem _ h1 h2

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [hp : Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem isFrobeniusLift_of_frobeniusLiftBase (hB : FrobeniusLiftBase Λ p κ red s t φ) : IsFrobeniusLift p (Fin.append s t) φ := by
  refine ⟨fun i => ?_, hB.frob_lift⟩
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left, hB.frob_s]
  · rw [Fin.append_right, hB.frob_t]

theorem teichmullerLiftCommFrobeniusPolynomial : TeichmullerLiftCommFrobeniusPolynomial p Λ κ red s t φ := by
  intro hB O _ _ _ jΛ bst hj
  have hΛ : (WittVector.frobenius : WittVector p O →+* _).comp jΛ = jΛ.comp φ :=
    teichmullerLiftCommFrobenius.{u} p Λ (e + m) (Fin.append s t) (isPBasisPair_append_of_frobeniusLiftBase hB) φ (isFrobeniusLift_of_frobeniusLiftBase hB) O bst jΛ hj
  refine ⟨hΛ, fun N b => ?_⟩
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, teichmullerEvalHom, polynomialFrobeniusLift, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.map_C, MvPolynomial.expand_C]
    exact RingHom.congr_fun hΛ r
  · intro i
    simp [teichmullerEvalHom, polynomialFrobeniusLift, frobenius_teichmuller]

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
