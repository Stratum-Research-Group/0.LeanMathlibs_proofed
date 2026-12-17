import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.PolydiscFactorization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.PolydiscFactorization

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace PolydiscFactorization

variable (V : PerfectCompleteValuation p O)

theorem untiltNorm_monomial_lt_sq_of_pow_le {n : ℕ} {S S' : Type u} [CommRing S] [CommRing S'] (C : StrictLogChart p n S) (C' : StrictLogChart p n S')
    (L : LogLift p C C') (Del : S') (γ : Fin n → ℕ) (r₀ k : ℕ) (hα : ∀ i, C.α i = r₀ * γ i) (hk : 2 * k + 1 ≤ r₀)
    (j' : S' →+* WittVector p O) (τ' : Fin n → O) (hj : IsLift V C' j' τ') (hd : IsDistinguished V (j' (C'.definingEquation p)))
    (hb : untiltNorm V (j' (C'.definingEquation p)) (j' (L.Φ (∏ l, C.coord l ^ γ l))) ^ k ≤ untiltNorm V (j' (C'.definingEquation p)) (j' Del)) :
    untiltNorm V (j' (C'.definingEquation p)) (j' (∏ l, C'.coord l ^ C'.α l)) < untiltNorm V (j' (C'.definingEquation p)) (j' Del) ^ 2 := by
  obtain ⟨-, hmul, -, -, -, -, -, -, -, hunit, -⟩ := ChartDistanceProperties.untiltNormIsValuation V _ hd
  have hxa : (∏ l, C.coord l ^ C.α l) = (∏ l, C.coord l ^ γ l) ^ r₀ := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [hα, ← pow_mul, mul_comm]
  have hX : untiltNorm V (j' (C'.definingEquation p)) (j' (∏ l, C'.coord l ^ C'.α l)) =
      untiltNorm V (j' (C'.definingEquation p)) (j' (L.Φ (∏ l, C.coord l ^ γ l))) ^ r₀ := by
    have h1 : untiltNorm V (j' (C'.definingEquation p)) (j' (L.Φ (∏ i, C.coord i ^ C.α i))) =
        untiltNorm V (j' (C'.definingEquation p)) (j' ((∏ l, C'.coord l ^ C'.α l) * L.wπ)) := by rw [L.hπ]
    rw [hxa, map_pow, map_pow, ChartDistance.untiltNorm_pow V hd, map_mul, hmul, hunit _ (L.wπ_unit.map j'),
      mul_one] at h1
    exact h1.symm
  have hpos : untiltNorm V (j' (C'.definingEquation p)) (j' (L.Φ (∏ l, C.coord l ^ γ l))) ^ r₀ ≠ 0 := by
    rw [← hX]; exact ChartDistance.untiltNorm_monomial_ne_zero_of_isLift V hj hd
  have hlt1 : untiltNorm V (j' (C'.definingEquation p)) (j' (L.Φ (∏ l, C.coord l ^ γ l))) ^ r₀ < 1 := by
    rw [← hX, ChartDistance.untiltNorm_monomial_of_isLift V hj hd]; exact hj.2.2
  have ha0 : untiltNorm V (j' (C'.definingEquation p)) (j' (L.Φ (∏ l, C.coord l ^ γ l))) ≠ 0 := fun h => hpos (by
    rw [h, zero_pow (by omega)])
  have ha1 : untiltNorm V (j' (C'.definingEquation p)) (j' (L.Φ (∏ l, C.coord l ^ γ l))) < 1 := by
    by_contra h
    exact absurd (one_le_pow₀ (not_lt.mp h)) (not_le.mpr hlt1)
  rw [hX]
  calc untiltNorm V (j' (C'.definingEquation p)) (j' (L.Φ (∏ l, C.coord l ^ γ l))) ^ r₀
      < untiltNorm V (j' (C'.definingEquation p)) (j' (L.Φ (∏ l, C.coord l ^ γ l))) ^ (2 * k) :=
        pow_lt_pow_right_of_lt_one₀ (pos_iff_ne_zero.mpr ha0) ha1 (by omega)
    _ = (untiltNorm V (j' (C'.definingEquation p)) (j' (L.Φ (∏ l, C.coord l ^ γ l))) ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hb 2

theorem definingEquation_mem_of_mem {n : ℕ} {S' : Type u} [CommRing S'] (C' : StrictLogChart p n S') (z : Ideal S') (hpz : (p : S') ∈ z)
    (hxz : C'.monomial ∈ z) : C'.definingEquation p ∈ z :=
  z.sub_mem hpz (z.mul_mem_right _ hxz)

theorem quotientPrime_isPrime {n : ℕ} {S' : Type u} [CommRing S'] (C' : StrictLogChart p n S') (z : Ideal S') [z.IsPrime]
    (hFF : C'.definingEquation p ∈ z) : (quotientPrime C' z).IsPrime :=
  Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact (Ideal.span_singleton_le_iff_mem _).mpr hFF)

theorem monomial_ne_zero_of_isPartOfRegularSystemOfParameters {n : ℕ} {S' : Type u} [CommRing S'] (C' : StrictLogChart p n S') (z : Ideal S') [z.IsPrime]
    (hpz : (p : S') ∈ z) (hxz : C'.monomial ∈ z) [(quotientPrime C' z).IsPrime] [IsRegularLocalRing (Localization.AtPrime (quotientPrime C' z))]
    (hrsp : ∀ (s : ℕ) (ι : Fin s → Fin n), Function.Injective ι → (∀ k, ι k ∈ C'.xs ∧ C'.coord (ι k) ∈ z) →
      Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun k => algebraMap (ChartQuotient C') (Localization.AtPrime (quotientPrime C' z))
        (Ideal.Quotient.mk _ (C'.coord (ι k))))) :
    algebraMap (ChartQuotient C') (Localization.AtPrime (quotientPrime C' z)) (Ideal.Quotient.mk _ C'.monomial) ≠ 0 := by
  classical
  haveI : IsDomain (Localization.AtPrime (quotientPrime C' z)) :=
    Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain (Localization.AtPrime (quotientPrime C' z))
  have hle : Ideal.span {C'.definingEquation p} ≤ z := (Ideal.span_singleton_le_iff_mem _).mpr (definingEquation_mem_of_mem C' z hpz hxz)
  set ι : S' →+* Localization.AtPrime (quotientPrime C' z) :=
    (algebraMap (ChartQuotient C') (Localization.AtPrime (quotientPrime C' z))).comp (Ideal.Quotient.mk (Ideal.span {C'.definingEquation p})) with hι
  set Lz := C'.xs.filter (fun l => C'.coord l ∈ z) with hLz
  have hunit : ∀ l ∈ C'.xs, l ∉ Lz → IsUnit (ι (C'.coord l)) := by
    intro l hx hl
    have hz' : C'.coord l ∉ z := fun h => hl (Finset.mem_filter.mpr ⟨hx, h⟩)
    have hz'' : Ideal.Quotient.mk _ (C'.coord l) ∉ quotientPrime C' z := fun h => hz' ((Ideal.mem_quotient_iff_mem hle).mp h)
    exact (IsLocalization.AtPrime.isUnit_to_map_iff _ (quotientPrime C' z) _).mpr (Ideal.mem_primeCompl_iff.mpr hz'')
  have hPR : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun j : Fin Lz.card => ι (C'.coord (Lz.equivFin.symm j : Fin n))) :=
    hrsp Lz.card (fun j => (Lz.equivFin.symm j : Fin n))
      (fun a b h => Lz.equivFin.symm.injective (Subtype.ext h))
      (fun j => Finset.mem_filter.mp (Lz.equivFin.symm j).2)
  have hne : ∀ l, ι (C'.coord l) ^ C'.α l ≠ 0 := by
    intro l
    by_cases hx : l ∈ C'.xs
    · by_cases hl : l ∈ Lz
      · refine pow_ne_zero _ ?_
        obtain ⟨hm, hli⟩ := hPR
        have := hli.ne_zero (Lz.equivFin ⟨l, hl⟩)
        intro h0
        apply this
        simp only [Equiv.symm_apply_apply]
        have h1 : (⟨ι (C'.coord l), by simpa using hm (Lz.equivFin ⟨l, hl⟩)⟩ : IsLocalRing.maximalIdeal _) = 0 :=
          Subtype.ext h0
        convert congrArg (IsLocalRing.maximalIdeal _).toCotangent h1 using 2
        all_goals simp
      · exact pow_ne_zero _ (hunit l hx hl).ne_zero
    · rw [C'.α_zero l hx, pow_zero]; exact one_ne_zero
  change ι (∏ l, C'.coord l ^ C'.α l) ≠ 0
  rw [map_prod]
  exact Finset.prod_ne_zero_iff.mpr fun l _ => by rw [map_pow]; exact hne l

theorem exists_isPrime_isRegularLocalRing_eq_unit_mul_monomial (hAC : MonicPolynomialsHaveRoots V) {Λ κ : Type u} [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
    {red : Λ →+* κ} {e m : ℕ} {s₀ : Fin e → Λ} {t₀ : Fin m → Λ} {φ : Λ →+* Λ} (hB : FrobeniusLiftBase Λ p κ red s₀ t₀ φ)
    (hF1 : BoundedSeminormsArePullbacks V κ) (hK : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.KunzRegularity.{u} p) {n : ℕ} {S S' : Type u} [CommRing S] [CommRing S']
    (C : StrictLogChart p n S) (C' : StrictLogChart p n S') (L : LogLift p C C') (Del : S') (γ : Fin n → ℕ) (r k : ℕ) (hr : 1 ≤ r)
    (hα : ∀ i, C.α i = r * γ i) (z : Ideal S') [z.IsPrime] (hpz : (p : S') ∈ z) (hxz : C'.monomial ∈ z)
    (cc : Ideal (ChartQuotient C')) (hpc : (p : ChartQuotient C') ∈ cc) (hcomp : IsAdicComplete cc (ChartQuotient C'))
    [Algebra κ (ChartQuotient C' ⧸ cc)] [Algebra.EssFiniteType κ (ChartQuotient C' ⧸ cc)] (hcz : cc ≤ quotientPrime C' z)
    (hbound : ∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O), IsLift V C' j' τ' → IsDistinguished V (j' (C'.definingEquation p)) →
      untiltNorm V (j' (C'.definingEquation p)) (j' (L.Φ (∏ l, C.coord l ^ γ l))) ^ k ≤ untiltNorm V (j' (C'.definingEquation p)) (j' Del)) :
    ∃ _ : (quotientPrime C' z).IsPrime, IsRegularLocalRing (Localization.AtPrime (quotientPrime C' z)) ∧
      algebraMap (ChartQuotient C') (Localization.AtPrime (quotientPrime C' z)) (Ideal.Quotient.mk _ Del) ≠ 0 ∧
      ∃ (μ : Fin n → ℕ) (w : Localization.AtPrime (quotientPrime C' z)), IsUnit w ∧
        algebraMap (ChartQuotient C') (Localization.AtPrime (quotientPrime C' z)) (Ideal.Quotient.mk _ Del) =
          w * algebraMap (ChartQuotient C') (Localization.AtPrime (quotientPrime C' z)) (Ideal.Quotient.mk _ (∏ l, C'.coord l ^ μ l)) := by
  classical
  obtain ⟨hN, -, hz, hreg, hrsp⟩ := chartEquationQuotientIsRegularComplete.{u} (p := p) hK n S' C' C'.g z hpz hxz
  haveI : IsNoetherianRing (ChartQuotient C') := hN
  haveI : (quotientPrime C' z).IsPrime := hz
  haveI : IsRegularLocalRing (Localization.AtPrime (quotientPrime C' z)) := hreg
  have hFFz := definingEquation_mem_of_mem C' z hpz hxz
  have hle : Ideal.span {C'.definingEquation p} ≤ z := (Ideal.span_singleton_le_iff_mem _).mpr hFFz
  have hγ : ∀ i, i ∉ C.xs → γ i = 0 := by
    intro i hi
    have h0 := C.α_zero i hi
    rw [hα] at h0
    rcases Nat.mul_eq_zero.mp h0 with h | h
    · omega
    · exact h
  set ι : S' →+* Localization.AtPrime (quotientPrime C' z) :=
    (algebraMap (ChartQuotient C') (Localization.AtPrime (quotientPrime C' z))).comp (Ideal.Quotient.mk (Ideal.span {C'.definingEquation p})) with hι
  set Lz := C'.xs.filter (fun l => C'.coord l ∈ z) with hLz
  have hunit : ∀ l ∈ C'.xs, l ∉ Lz → IsUnit (ι (C'.coord l)) := by
    intro l hx hl
    have hz' : C'.coord l ∉ z := fun h => hl (Finset.mem_filter.mpr ⟨hx, h⟩)
    have hz'' : Ideal.Quotient.mk _ (C'.coord l) ∉ quotientPrime C' z := fun h => hz' ((Ideal.mem_quotient_iff_mem hle).mp h)
    exact (IsLocalization.AtPrime.isUnit_to_map_iff _ (quotientPrime C' z) _).mpr (Ideal.mem_primeCompl_iff.mpr hz'')
  have hPR : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun j : Fin Lz.card => ι (C'.coord (Lz.equivFin.symm j : Fin n))) :=
    hrsp Lz.card (fun j => (Lz.equivFin.symm j : Fin n))
      (fun a b h => Lz.equivFin.symm.injective (Subtype.ext h))
      (fun j => Finset.mem_filter.mp (Lz.equivFin.symm j).2)
  have hx0 := monomial_ne_zero_of_isPartOfRegularSystemOfParameters C' z hpz hxz hrsp
  obtain ⟨hdel, hmem⟩ := ne_zero_and_pow_mem_span_of_untiltNorm_le V hAC hB hF1 C C' L Del γ r k hr hα z hxz cc hpc hcomp hcz hx0 hbound
  obtain ⟨μ, w, hw, hD⟩ := eq_unit_mul_monomial_of_pow_mem_span C C' L Del γ k hγ ι Lz hunit hPR hmem
  exact ⟨hz, hreg, hdel, μ, w, hw, hD⟩

end PolydiscFactorization

def IsJacobianDet (V : PerfectCompleteValuation p O) {n : ℕ} {S S' : Type u} [CommRing S] [CommRing S'] (C : StrictLogChart p n S)
    (C' : StrictLogChart p n S') (L : LogLift p C C') (Del : S') : Prop :=
  ∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O) (J' : S' →+* MvPowerSeries (Fin n) (WittVector p O))
    (E : Fin n → MvPowerSeries (Fin n) (WittVector p O)),
    IsLift V C' j' τ' → IsFormalExpansionMap C' j' J' → (∀ i, MvPowerSeries.constantCoeff (E i) = 0) →
    (∀ i, J' (L.Φ (C.coord i)) = algebraMap (WittVector p O) _ (j' (L.Φ (C.coord i))) +
      algebraMap (WittVector p O) _ (j' (L.Φ (C.logFactor i))) * E i) →
    jacobianDet E = j' Del

structure ChartDataAtCorrespondingCenters (V : PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C_o C_s : StrictLogChart p n S) where
  S' : Type u
  [ring : CommRing S']
  C'_o : StrictLogChart p n S'
  C'_s : StrictLogChart p n S'
  L_o : LogLift p C_o C'_o
  L_s : LogLift p C_s C'_s
  sameΦ : L_o.Φ = L_s.Φ
  tilt : (C_o = tiltChart C_s ∧ C'_o = tiltChart C'_s) ∨ (C_s = tiltChart C_o ∧ C'_s = tiltChart C'_o)
  z : Ideal S'
  [prime : z.IsPrime]
  hpz : (p : S') ∈ z
  hxz : C'_o.monomial ∈ z
  r₀ : ℕ
  γ : Fin n → ℕ
  I : Finset (Fin n)
  hα : ∀ i, C_o.α i = r₀ * γ i
  hI : 2 * I.card + 1 ≤ r₀
  Del : S'
  jac_o : IsJacobianDet V C_o C'_o L_o Del
  jac_s : IsJacobianDet V C_s C'_s L_s Del
  bound_o : ∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O), IsLift V C'_o j' τ' → IsDistinguished V (j' (C'_o.definingEquation p)) →
    untiltNorm V (j' (C'_o.definingEquation p)) (j' (L_o.Φ (∏ l, C_o.coord l ^ γ l))) ^ I.card ≤ untiltNorm V (j' (C'_o.definingEquation p)) (j' Del)
  bound_s : ∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O), IsLift V C'_s j' τ' → IsDistinguished V (j' (C'_s.definingEquation p)) →
    untiltNorm V (j' (C'_s.definingEquation p)) (j' (L_s.Φ (∏ l, C_s.coord l ^ γ l))) ^ I.card ≤ untiltNorm V (j' (C'_s.definingEquation p)) (j' Del)
  pi_o : ∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O), IsLift V C'_o j' τ' → IsDistinguished V (j' (C'_o.definingEquation p)) →
    untiltNorm V (j' (C'_o.definingEquation p)) (j' (∏ l, C'_o.coord l ^ C'_o.α l)) < untiltNorm V (j' (C'_o.definingEquation p)) (j' Del) ^ 2
  pi_s : ∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O), IsLift V C'_s j' τ' → IsDistinguished V (j' (C'_s.definingEquation p)) →
    untiltNorm V (j' (C'_s.definingEquation p)) (j' (∏ l, C'_s.coord l ^ C'_s.α l)) < untiltNorm V (j' (C'_s.definingEquation p)) (j' Del) ^ 2
  [zprime : (quotientPrime C'_o z).IsPrime]
  noeth : IsNoetherianRing (ChartQuotient C'_o)
  complete : IsAdicComplete (Ideal.span {Ideal.Quotient.mk (Ideal.span {C'_o.definingEquation p}) C'_o.monomial}) (ChartQuotient C'_o)
  [reg : IsRegularLocalRing (Localization.AtPrime (quotientPrime C'_o z))]
  rsp : ∀ (s : ℕ) (ι : Fin s → Fin n), Function.Injective ι → (∀ k, ι k ∈ C'_o.xs ∧ C'_o.coord (ι k) ∈ z) →
    Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun k => algebraMap (ChartQuotient C'_o) (Localization.AtPrime (quotientPrime C'_o z))
      (Ideal.Quotient.mk _ (C'_o.coord (ι k))))
  μ : Fin n → ℕ
  del_ne : algebraMap (ChartQuotient C'_o) (Localization.AtPrime (quotientPrime C'_o z)) (Ideal.Quotient.mk _ Del) ≠ 0
  del_mono : ∃ w : Localization.AtPrime (quotientPrime C'_o z), IsUnit w ∧
    algebraMap (ChartQuotient C'_o) (Localization.AtPrime (quotientPrime C'_o z)) (Ideal.Quotient.mk _ Del) =
      w * algebraMap (ChartQuotient C'_o) (Localization.AtPrime (quotientPrime C'_o z)) (Ideal.Quotient.mk _ (∏ l, C'_o.coord l ^ μ l))
  k6 : ∀ (j' : S' →+* WittVector p O) (τ' : S' →+* O), IsDistinguished V (j' (C'_o.definingEquation p)) → Corresponds V C'_o j' τ' →
    Corresponds V C_o (j'.comp L_o.Φ) (τ'.comp L_o.Φ)
  Oo : Type u
  [ringO : CommRing Oo]
  [localO : IsLocalRing Oo]
  [noethO : IsNoetherianRing Oo]
  ρ : Oo →+* Localization.AtPrime (quotientPrime C'_o z)
  [ρ_local : IsLocalHom ρ]
  Jo : Ideal Oo
  δ : Fin n → ℕ
  JoO : Jo.map ρ = Ideal.span {(algebraMap (ChartQuotient C'_o) (Localization.AtPrime (quotientPrime C'_o z))
    (Ideal.Quotient.mk _ (∏ l, C'_o.coord l ^ δ l)))}
  finlen : ∃ k : ℕ, maximalIdeal (Localization.AtPrime (quotientPrime C'_o z)) ^ k ≤ (maximalIdeal Oo).map ρ
  resfin : (ResidueField.map ρ).Finite

theorem isRegularLocalRing_and_eq_unit_mul_monomial (V : PerfectCompleteValuation p O) (hAC : MonicPolynomialsHaveRoots V) {Λ κ : Type u} [CommRing Λ] [IsLocalRing Λ] [Field κ]
    [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s₀ : Fin e → Λ} {t₀ : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : FrobeniusLiftBase Λ p κ red s₀ t₀ φ) (hF1 : BoundedSeminormsArePullbacks V κ) (hK : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.KunzRegularity.{u} p) {n : ℕ} {S S' : Type u}
    [CommRing S] [CommRing S'] (C : StrictLogChart p n S) (C' : StrictLogChart p n S') (L : LogLift p C C') (Del : S')
    (γ : Fin n → ℕ) (r k : ℕ) (hr : 1 ≤ r) (hα : ∀ i, C.α i = r * γ i) (z : Ideal S') [z.IsPrime]
    (hpz : (p : S') ∈ z) (hxz : C'.monomial ∈ z) (cc : Ideal (ChartQuotient C')) (hpc : (p : ChartQuotient C') ∈ cc)
    (hcomp : IsAdicComplete cc (ChartQuotient C')) [Algebra κ (ChartQuotient C' ⧸ cc)] [Algebra.EssFiniteType κ (ChartQuotient C' ⧸ cc)]
    (hcz : cc ≤ quotientPrime C' z) [(quotientPrime C' z).IsPrime]
    (hbound : ∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O), IsLift V C' j' τ' → IsDistinguished V (j' (C'.definingEquation p)) →
      untiltNorm V (j' (C'.definingEquation p)) (j' (L.Φ (∏ l, C.coord l ^ γ l))) ^ k ≤ untiltNorm V (j' (C'.definingEquation p)) (j' Del)) :
    IsRegularLocalRing (Localization.AtPrime (quotientPrime C' z)) ∧
      algebraMap (ChartQuotient C') (Localization.AtPrime (quotientPrime C' z)) (Ideal.Quotient.mk _ Del) ≠ 0 ∧
      ∃ (μ : Fin n → ℕ) (w : Localization.AtPrime (quotientPrime C' z)), IsUnit w ∧
        algebraMap (ChartQuotient C') (Localization.AtPrime (quotientPrime C' z)) (Ideal.Quotient.mk _ Del) =
          w * algebraMap (ChartQuotient C') (Localization.AtPrime (quotientPrime C' z)) (Ideal.Quotient.mk _ (∏ l, C'.coord l ^ μ l)) := by
  obtain ⟨_, h⟩ := PolydiscFactorization.exists_isPrime_isRegularLocalRing_eq_unit_mul_monomial V hAC hB hF1 hK C C' L Del γ r k hr hα z hpz hxz cc hpc hcomp hcz hbound
  exact h

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
