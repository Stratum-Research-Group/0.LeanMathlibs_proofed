import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.SeparablePolynomialAtClosedPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisPairAppend
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CohenRingExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FormalEtaleLifts.FormalEtaleLiftCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.PAdicPBasisLifting
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusFinitenessComparison.PowerSeriesResolutionComparison
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.PolynomialCoordinates

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

theorem derivation_map_eq_zero_of_isPBasis {O A : Type*} [CommRing O] [CommRing A] (p : ℕ) {e : ℕ} (sO : Fin e → O)
    (hP : NilpotentLifting.IsPBasis p (fun i => Ideal.Quotient.mk (Ideal.span {(p : O)}) (sO i)))
    (hH : IsHausdorff (Ideal.span {(p : A)}) A) (f : O →+* A) (D : Derivation ℤ A A)
    (hD : ∀ i, D (f (sO i)) = 0) (x : O) : D (f x) = 0 := by
  set I := Ideal.span {(p : A)}
  have hmono : ∀ α : Fin e → Fin p, D (f (NilpotentLifting.monomial sO α)) = 0 := by
    intro α
    simp only [NilpotentLifting.monomial, map_prod, map_pow]
    exact Finset.prod_induction _ (fun a => D a = 0)
      (fun a b ha hb => by rw [Derivation.leibniz, ha, hb]; simp) (by simp)
      (fun i _ => by rw [Derivation.leibniz_pow, hD]; simp)
  have hpI : ∀ n, ∀ z ∈ I ^ n, (p : A) * z ∈ I ^ (n + 1) := fun n z hz => by
    rw [pow_succ']; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hz
  have key : ∀ n : ℕ, ∀ x : O, D (f x) ∈ I ^ n := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      obtain ⟨c, hc, -⟩ := hP (Ideal.Quotient.mk _ x)
      choose y hy using fun α => Ideal.Quotient.mk_surjective (c α)
      have hmem : x - ∑ α, y α ^ p * NilpotentLifting.monomial sO α ∈ Ideal.span {(p : O)} := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hc, map_sum]
        simp only [map_mul, map_pow, hy, NilpotentLifting.monomial, map_prod]
        exact sub_self _
      obtain ⟨x', hx'⟩ := Ideal.mem_span_singleton'.1 hmem
      have hx : x = ∑ α, y α ^ p * NilpotentLifting.monomial sO α + x' * p := by rw [hx']; ring
      have e1 : D (f x) = ∑ α, f (NilpotentLifting.monomial sO α) * ((p : A) * (f (y α) ^ (p - 1) * D (f (y α)))) +
          (p : A) * D (f x') := by
        rw [hx]
        simp only [map_add, map_sum, map_mul, map_pow, map_natCast, Derivation.leibniz,
          Derivation.leibniz_pow, hmono, Derivation.map_natCast, smul_eq_mul, nsmul_eq_mul]
        ring_nf
        congr 1
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e1]
      exact Ideal.add_mem _ (Ideal.sum_mem _ fun α _ =>
        Ideal.mul_mem_left _ _ (hpI n _ (Ideal.mul_mem_left _ _ (ih _)))) (hpI n _ (ih _))
  exact hH.haus _ fun n => by
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]; simpa using key n x

theorem exists_cohenRing_of_frobeniusLiftBase {Λ κ : Type u} [CommRing Λ] [IsLocalRing Λ] [Field κ] {p : ℕ} [Fact p.Prime] [CharP κ p]
    {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : FrobeniusLiftBase Λ p κ red s t φ) :
    ∃ (O : Type u) (_ : CommRing O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O) (f : O →+* Λ),
      maximalIdeal O = Ideal.span {(p : O)} ∧ IsAdicComplete (maximalIdeal O) O ∧
      Function.Surjective ((residue Λ).comp f) ∧
      ∀ D : Derivation ℤ Λ Λ, (∀ i, D (s i) = 0) → ∀ x, D (f x) = 0 := by
  have hF : IsFrobeniusFinite p κ := QuasiExcellentResolution.EmbeddedResolutionComparison.isFrobeniusFinite_of_hasFinitePBasis p κ ⟨e, fun i => red (s i), hB.pbasis⟩
  obtain ⟨O, _, _, _, hC⟩ := CohenStructureAndGRings.existsCohenRing p κ hF
  obtain ⟨eO⟩ := hC.res
  let redO : O →+* κ := eO.toRingHom.comp (residue O)
  have hsurjO : Function.Surjective redO := eO.surjective.comp residue_surjective
  have hkerO : RingHom.ker redO = maximalIdeal O := by
    ext x; simp [redO, RingHom.mem_ker, residue_eq_zero_iff]
  choose sO hsO using fun i => hsurjO (red (s i))
  have hpb : IsPBasis p (fun i => redO (sO i)) := by
    have : (fun i => redO (sO i)) = fun i => red (s i) := funext hsO
    rw [this]; exact hB.pbasis
  have hFP : IsPBasisPair p sO := isPBasisPair_of_isCohenRing hC redO hsurjO hkerO sO hpb
  have hfe : FormalEtaleLiftExists.{u} p := FormalEtaleLiftUniqueness.formalEtaleLiftExists_of_formalEtaleLiftBijective p (PBasisExpansionLifting.formallyEtaleAdicLifting p (Fact.out))
  have := hB.noeth
  let eΛ : Λ ⧸ maximalIdeal Λ ≃+* κ :=
    (Ideal.quotEquivOfEq hB.red_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hB.red_surj)
  have heΛ : ∀ a, eΛ (Ideal.Quotient.mk _ a) = red a := fun a => rfl
  let φ0 : O →+* Λ ⧸ maximalIdeal Λ := eΛ.symm.toRingHom.comp redO
  have hT : FormalEtaleTarget p (maximalIdeal Λ) (maximalIdeal Λ) := by
    refine ⟨IsNoetherian.noetherian _, hB.complete, ⟨1, by simpa using hB.p_mem_maximalIdeal⟩, le_rfl, ?_⟩
    exact le_antisymm (iInf_le_of_le 1 (by simp)) (le_iInf fun _ => le_sup_left)
  obtain ⟨f, hf1, hf2⟩ := hfe O e sO hFP Λ _ _ hT φ0 s (fun i => by
    show _ = eΛ.symm (redO (sO i))
    rw [hsO i, eq_comm, RingEquiv.symm_apply_eq]; exact (heΛ _).symm)
  refine ⟨O, inferInstance, inferInstance, inferInstance, f, hC.maxl, hC.complete, ?_, ?_⟩
  · intro y
    obtain ⟨a, rfl⟩ := residue_surjective y
    obtain ⟨x, hx⟩ := hsurjO (eΛ (Ideal.Quotient.mk _ a))
    refine ⟨x, ?_⟩
    have h1 := RingHom.congr_fun hf1 x
    change Ideal.Quotient.mk _ (f x) = Ideal.Quotient.mk _ a
    rw [← RingHom.comp_apply, h1]
    show eΛ.symm (redO x) = _
    rw [hx, RingEquiv.symm_apply_apply]
  · intro D hD x
    have hH : IsHausdorff (Ideal.span {(p : Λ)}) Λ := hB.isAdicComplete_span_p.toIsHausdorff
    exact derivation_map_eq_zero_of_isPBasis p sO hFP.2.2 hH f D (fun i => by rw [hf2]; exact hD i) x

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.PolynomialCoordinates
