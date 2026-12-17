import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ExtendedCompletionChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.SupBallNormPowEqTiltMaxNorm
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence

universe u w

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S]

def polynomialEval (τ : S →+* O) (β : Fin n → O) : MvPolynomial (Fin n) S →+* O := MvPolynomial.eval₂Hom τ β

def localizationEval (τ : S →+* O) (β : Fin n → O) : localizedPolynomialRing n S →+* O :=
  IsLocalization.Away.lift (1 : MvPolynomial (Fin n) S) (g := polynomialEval τ β) (by rw [map_one]; exact isUnit_one)

theorem evalMap_mk (τ : S →+* O) (β : Fin n → O) (y : MvPolynomial (Fin n) S) : localizationEval τ β (polynomialToLocalization y) = polynomialEval τ β y :=
  IsLocalization.Away.lift_eq _ _ _

theorem exists_polynomial_map_eq (y : localizedPolynomialRing n S) : ∃ Q : MvPolynomial (Fin n) S, polynomialToLocalization Q = y := by
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers (1 : MvPolynomial (Fin n) S)) y
  obtain ⟨k, hk⟩ := s.2
  have hs1 : (s : MvPolynomial (Fin n) S) = 1 := by simp only [one_pow] at hk; exact hk.symm
  refine ⟨a, ?_⟩
  have e : y * algebraMap _ (localizedPolynomialRing n S) (s : MvPolynomial (Fin n) S) = algebraMap _ (localizedPolynomialRing n S) a := hs
  rw [hs1, map_one, mul_one] at e
  exact e.symm

theorem adicIdeal_le_comap_span_of_dvd (C : StrictLogChart p n S) (γ : Fin n → ℕ) (τ : S →+* O) (β : Fin n → O) (ϖ : O)
    (hα : ϖ ∣ τ C.monomial) (hg : ϖ ∣ τ (logMonomial C γ)) : completionIdeal C γ ≤ (Ideal.span {ϖ}).comap (localizationEval τ β) := by
  rw [completionIdeal, Ideal.span_le]
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rw [SetLike.mem_coe, Ideal.mem_comap]
  rcases hx with rfl | rfl | rfl
  · rw [map_natCast, CharP.cast_eq_zero]; exact Ideal.zero_mem _
  · rw [evalMap_mk, polynomialEval, MvPolynomial.eval₂Hom_C]; exact Ideal.mem_span_singleton.2 hα
  · rw [evalMap_mk, polynomialEval, MvPolynomial.eval₂Hom_C]; exact Ideal.mem_span_singleton.2 hg

theorem factorPow_adicCompletion_eval {A : Type*} [CommRing A] (I : Ideal A) {m k : ℕ} (hle : m ≤ k)
    (x : AdicCompletion I A) :
    Ideal.Quotient.factorPow I hle (AdicCompletion.evalₐ I k x) = AdicCompletion.evalₐ I m x := by
  obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective I A x
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk,
    AdicCompletion.Ideal.mk_eq_mk (I := I) hle c]

section
variable (C : StrictLogChart p n S) (γ : Fin n → ℕ) (τ : S →+* O) (β : Fin n → O) (ϖ : O)
  (h : completionIdeal C γ ≤ (Ideal.span {ϖ}).comap (localizationEval τ β))
include h

theorem adicIdeal_pow_le_comap_span_pow (m : ℕ) : completionIdeal C γ ^ m ≤ ((Ideal.span {ϖ}) ^ m).comap (localizationEval τ β) := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 h) m

def truncationMap (m : ℕ) : completedBallRing C γ →+* O ⧸ (Ideal.span {ϖ}) ^ m :=
  (Ideal.quotientMap ((Ideal.span {ϖ}) ^ m) (localizationEval τ β) (adicIdeal_pow_le_comap_span_pow C γ τ β ϖ h m)).comp
    (AdicCompletion.evalₐ (completionIdeal C γ) m).toRingHom

theorem factorPow_comp_compatibleFamily {m k : ℕ} (hle : m ≤ k) :
    (Ideal.Quotient.factorPow (Ideal.span {ϖ}) hle).comp (truncationMap C γ τ β ϖ h k) = truncationMap C γ τ β ϖ h m := by
  ext x
  simp only [truncationMap, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [← factorPow_adicCompletion_eval (completionIdeal C γ) hle x]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (completionIdeal C γ) k x)
  rw [← hy, Ideal.quotientMap_mk, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk,
    Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk, Ideal.quotientMap_mk]

theorem compatibleFamily_algebraMap (m : ℕ) (y : localizedPolynomialRing n S) :
    truncationMap C γ τ β ϖ h m (algebraMap (localizedPolynomialRing n S) (completedBallRing C γ) y) = Ideal.Quotient.mk _ (localizationEval τ β y) := by
  simp only [truncationMap, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, AdicCompletion.evalₐ_of,
    Ideal.quotientMap_mk]

end

theorem exists_lift_of_le_comap_span (V : PerfectCompleteValuation p O) (C : StrictLogChart p n S) (γ : Fin n → ℕ) (τ : S →+* O) (β : Fin n → O)
    (ϖ : O) (h0 : ϖ ≠ 0) (h1 : V.v ϖ < 1) (h : completionIdeal C γ ≤ (Ideal.span {ϖ}).comap (localizationEval τ β)) :
    ∃ τ1 : completedBallRing C γ →+* O, (∀ y, τ1 (algebraMap (localizedPolynomialRing n S) (completedBallRing C γ) y) = localizationEval τ β y) ∧
      ∀ (M : ℕ) (x : completedBallRing C γ), x ∈ ((completionIdeal C γ).map (algebraMap (localizedPolynomialRing n S) (completedBallRing C γ))) ^ M →
        τ1 x ∈ (Ideal.span {ϖ}) ^ M := by
  have hc : IsAdicComplete (Ideal.span {ϖ}) O := V.complete ϖ h0 h1
  let τ1 : completedBallRing C γ →+* O := IsAdicComplete.liftRingHom (Ideal.span {ϖ}) (truncationMap C γ τ β ϖ h)
    (fun hle => factorPow_comp_compatibleFamily C γ τ β ϖ h hle)
  have hA : ∀ y, τ1 (algebraMap (localizedPolynomialRing n S) (completedBallRing C γ) y) = localizationEval τ β y := by
    intro y
    rw [← sub_eq_zero]
    refine hc.toIsHausdorff.haus' _ fun m => ?_
    rw [FrobeniusIdealRefinement.smodEq_pow_smul_top_iff_sub_mem, sub_zero, ← Ideal.Quotient.eq]
    have e := IsAdicComplete.mk_liftRingHom (Ideal.span {ϖ}) (truncationMap C γ τ β ϖ h)
      (fun hle => factorPow_comp_compatibleFamily C γ τ β ϖ h hle) m (algebraMap (localizedPolynomialRing n S) (completedBallRing C γ) y)
    rw [e, compatibleFamily_algebraMap]
  refine ⟨τ1, hA, fun M x hx => ?_⟩
  have hcomp : τ1.comp (algebraMap (localizedPolynomialRing n S) (completedBallRing C γ)) = localizationEval τ β := RingHom.ext hA
  have hmap : ((completionIdeal C γ).map (algebraMap (localizedPolynomialRing n S) (completedBallRing C γ))).map τ1 ≤ Ideal.span {ϖ} := by
    rw [Ideal.map_map, hcomp, Ideal.map_le_iff_le_comap]; exact h
  have h2 := Ideal.mem_map_of_mem τ1 hx
  rw [Ideal.map_pow] at h2
  exact Ideal.pow_right_mono hmap M h2

theorem exists_extendedPoint (V : PerfectCompleteValuation p O) (hCN : AdicCompletionNoetherian.{w}) (C : StrictLogChart p n S) (γ : Fin n → ℕ)
    (τ : S →+* O) (β : Fin n → O) (ht : IsTiltPoint V C τ) (h0 : τ (logMonomial C γ) ≠ 0) (h1 : V.v (τ (logMonomial C γ)) < 1) :
    ∃ τ1 : completedBallRing C γ →+* O, (∀ s, τ1 (baseToCompletion C γ s) = τ s) ∧ (∀ i, τ1 (ballCoordinate C γ i) = β i) ∧
      (∀ s, τ1 (shiftMap hCN C γ s) - τ s ∈ Ideal.span {τ (logMonomial C γ)}) ∧
      ∀ (M : ℕ) (x : completedBallRing C γ), x ∈ ((completionIdeal C γ).map (algebraMap (localizedPolynomialRing n S) (completedBallRing C γ))) ^ M →
        V.v (τ1 x) ≤ max (V.v (boundaryMonomialAt C τ)) (V.v (τ (logMonomial C γ))) ^ M := by
  have hxa : τ C.monomial = boundaryMonomialAt C τ := by simp only [StrictLogChart.monomial, boundaryMonomialAt, map_prod, map_pow]
  set ϖ : O := if V.v (boundaryMonomialAt C τ) ≤ V.v (τ (logMonomial C γ)) then τ (logMonomial C γ) else boundaryMonomialAt C τ with hϖ
  have hv : V.v ϖ = max (V.v (boundaryMonomialAt C τ)) (V.v (τ (logMonomial C γ))) := by
    rw [hϖ]; split_ifs with hle
    · exact (max_eq_right hle).symm
    · exact (max_eq_left (le_of_lt (not_le.1 hle))).symm
  have hϖ0 : ϖ ≠ 0 := by rw [hϖ]; split_ifs; exacts [h0, ht.1]
  have hϖ1 : V.v ϖ < 1 := by rw [hv]; exact max_lt ht.2 h1
  have hα : ϖ ∣ τ C.monomial := V.dvd_of_le _ _ (by rw [hxa, hv]; exact le_max_left _ _)
  have hg : ϖ ∣ τ (logMonomial C γ) := V.dvd_of_le _ _ (by rw [hv]; exact le_max_right _ _)
  obtain ⟨τ1, hA, hM⟩ := exists_lift_of_le_comap_span V C γ τ β ϖ hϖ0 hϖ1 (adicIdeal_le_comap_span_of_dvd C γ τ β ϖ hα hg)
  have hP : ∀ Q, τ1 (polynomialToCompletion C γ Q) = polynomialEval τ β Q := fun Q => by
    show τ1 (algebraMap (localizedPolynomialRing n S) (completedBallRing C γ) (polynomialToLocalization Q)) = _
    rw [hA, evalMap_mk]
  have hk : ∀ s, τ1 (baseToCompletion C γ s) = τ s := fun s => by
    show τ1 (polynomialToCompletion C γ (MvPolynomial.C s)) = _
    rw [hP, polynomialEval, MvPolynomial.eval₂Hom_C]
  refine ⟨τ1, hk, fun i => ?_, fun s => ?_, fun M x hx => ?_⟩
  · show τ1 (polynomialToCompletion C γ (MvPolynomial.X i)) = _
    rw [hP, polynomialEval, MvPolynomial.eval₂Hom_X']
  · obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (shift_sub_mem_span_gammaMonomial hCN C γ s)
    have e : τ1 (shiftMap hCN C γ s) - τ s = τ1 d * τ (logMonomial C γ) := by
      rw [← hk s, ← τ1.map_sub, ← hd, map_mul, hk]
    rw [e]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · have h2 := hM M x hx
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at h2
    obtain ⟨c, hc⟩ := h2
    rw [← hc, map_mul, map_pow, hv]
    exact mul_le_of_le_one_left zero_le (V.le_one _)

theorem exists_polynomial_sub_mem_pow_map_adicIdeal (C : StrictLogChart p n S) (γ : Fin n → ℕ) (M : ℕ) (c : completedBallRing C γ) :
    ∃ Q : MvPolynomial (Fin n) S, c - polynomialToCompletion C γ Q ∈ ((completionIdeal C γ).map (algebraMap (localizedPolynomialRing n S) (completedBallRing C γ))) ^ M := by
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval (completionIdeal C γ) (localizedPolynomialRing n S) M c)
  obtain ⟨Q, rfl⟩ := exists_polynomial_map_eq y
  exact ⟨Q, FrobeniusIdealRefinement.sub_algebraMap_mem_of_eval_eq (completionIdeal C γ) (fg_adicIdeal C γ) c (polynomialToLocalization Q) hy.symm⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.SupBallNormPowEqTiltMaxNorm
