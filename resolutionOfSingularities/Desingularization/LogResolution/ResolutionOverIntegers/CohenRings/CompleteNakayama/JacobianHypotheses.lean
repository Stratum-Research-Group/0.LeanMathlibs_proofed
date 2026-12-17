import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.JacobianSection
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.ChartDataAtCenters
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance MvPowerSeries Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.UntiltNormRescaling
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem monomialPowLeJacobianNorm_of_jacobianSectionOfPolydisc (V : PerfectCompleteValuation p O) (n : ℕ) (S S' : Type u) [CommRing S] [CommRing S']
    (hσ : JacobianSectionOfPolydisc V n S S') : MonomialPowLeJacobianNorm V n S S' := by
  classical
  intro hAC C C' L Del T γ I δ f₀ hδ h1 h2 h3 hDel h5 h6 hII j' τ' hL hD
  obtain ⟨⟨J', hJ'⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) n S' C' j'
  obtain ⟨⟨J, hJ⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) n S C (j'.comp L.Φ)
  obtain ⟨⟨τ, hLj, -⟩, E, hE0, hErel, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.logLiftFormalExpansionFunctorial V n n S S' C C' L j' τ' J' J hL hJ' hJ
  obtain ⟨h, hh⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.formalExpansionEquationIsDistinguishedSeries (n := n) (S := S) V C (j'.comp L.Φ) τ J hLj hJ
  have hπ : V.v (∏ i, τ i ^ C.α i) < 1 := hLj.2.2
  have hdet : jacobianDet E = j' Del := hDel j' τ' J' E hL hJ' hE0 hErel
  have hcc : constantCoeff (distinguishedPowerSeries (∏ i, τ i ^ C.α i) h) = j' L.v * j' (C'.definingEquation p) := by
    rw [← hh, hJ.1, RingHom.comp_apply, L.map_equation_eq_unit_mul, map_mul]
  have hspan : Ideal.span {constantCoeff (distinguishedPowerSeries (∏ i, τ i ^ C.α i) h)} = Ideal.span {j' (C'.definingEquation p)} := by
    rw [hcc]; exact Ideal.span_singleton_mul_left_unit (L.v_unit.map j') _
  by_cases hr0 : I.Nonempty ∧ untiltNorm V (j' (C'.definingEquation p)) (j' (L.Φ (∏ l, C.coord l ^ γ l))) = 0
  · obtain ⟨⟨i, hi⟩, h0⟩ := hr0
    rw [h0, zero_pow (Finset.card_ne_zero.2 ⟨i, hi⟩)]; exact bot_le
  have hr1 : untiltNorm V (j' (C'.definingEquation p)) (j' (L.Φ (∏ l, C.coord l ^ γ l))) ≤ 1 :=
    (ChartDistanceProperties.untiltNormIsValuation V _ hD).2.2.2.2.2.1 _
  have hρex : ∀ i, ∃ c : O, c ≠ 0 ∧
      V.v c = if i ∈ I then untiltNorm V (j' (C'.definingEquation p)) (j' (L.Φ (∏ l, C.coord l ^ γ l))) else 1 := by
    intro i
    split_ifs with hi
    · have hrpos : 0 < untiltNorm V (j' (C'.definingEquation p)) (j' (L.Φ (∏ l, C.coord l ^ γ l))) := by
        rcases eq_or_ne (untiltNorm V (j' (C'.definingEquation p)) (j' (L.Φ (∏ l, C.coord l ^ γ l)))) 0 with h0 | h0
        · exact absurd ⟨⟨i, hi⟩, h0⟩ hr0
        · exact pos_iff_ne_zero.2 h0
      obtain ⟨c, hc⟩ := V.exists_val _ hrpos hr1
      refine ⟨c, fun hc0 => ?_, hc⟩
      rw [hc0, map_zero] at hc
      exact hrpos.ne hc
    · exact ⟨1, one_ne_zero_of_perfectCompleteValuation V, map_one _⟩
  choose ρ hρ0 hρv using hρex
  obtain ⟨σ, hσΦ, hσFF, hσcc, hσball⟩ := hσ hAC C C' L Del T γ I δ f₀ hδ h1 h2 h3 hDel h5 h6 hII j' τ' hL hD
    J (∏ i, τ i ^ C.α i) h ρ hJ hh hπ hρ0 hρv
  obtain ⟨Θ, hΘ0, hΘ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DistinguishedQuotientHausdorff.chartMapFactorsThroughSubst V n n S' C' j' τ' J' (∏ i, τ i ^ C.α i) ρ h σ hπ hL hJ'
    hspan.symm hσFF hσcc hσball
  have ha : HasSubst Θ := hasSubst_of_constantCoeff_zero hΘ0
  have hrel : ∀ i, subst Θ (E i) - algebraMap (WittVector p O) _ (WittVector.teichmuller p (ρ i)) * X i ∈
      Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (distinguishedPowerSeries (∏ i, τ i ^ C.α i) h)} := by
    intro i
    have eL : substAlgHom ha (J' (L.Φ (C.coord i))) =
        algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (j' (L.Φ (C.coord i))) +
        algebraMap (WittVector p O) _ (j' (L.Φ (C.logFactor i))) * subst Θ (E i) := by
      rw [hErel i, map_add, map_mul, AlgHom.commutes, AlgHom.commutes, coe_substAlgHom ha]
    have eR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (J (C.coord i)) =
        algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) ((j'.comp L.Φ) (C.coord i)) +
        algebraMap (WittVector p O) _ ((j'.comp L.Φ) (C.logFactor i)) *
          (algebraMap (WittVector p O) _ (WittVector.teichmuller p (ρ i)) * X i) := by
      rw [hJ.2 i, map_add, map_mul, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PolyradiusRescaling.rescaleByPolyradius_algebraMap, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PolyradiusRescaling.rescaleByPolyradius_algebraMap, rescaleByPolyradius_X]
    have e1 := hΘ (L.Φ (C.coord i))
    rw [hσΦ, ← coe_substAlgHom ha, eL, eR] at e1
    have e2 : algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (j' (L.Φ (C.logFactor i))) *
        (subst Θ (E i) - algebraMap (WittVector p O) _ (WittVector.teichmuller p (ρ i)) * X i) ∈
        Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (distinguishedPowerSeries (∏ i, τ i ^ C.α i) h)} := by
      have := Ideal.Quotient.eq.1 e1
      convert this using 1
      simp only [RingHom.comp_apply]
      ring
    by_cases hi : i ∈ C.xs
    · obtain ⟨w, hw, hjw⟩ := hLj.1 i hi
      have hν : C.logFactor i = C.coord i := by simp [StrictLogChart.logFactor, hi]
      rw [hν] at e2
      change algebraMap (WittVector p O) _ ((j'.comp L.Φ) (C.coord i)) * _ ∈ _ at e2
      rw [hjw] at e2
      have e3 := Ideal.mul_mem_left _
        (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (↑hw.unit⁻¹ : WittVector p O)) e2
      have hw' : algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
            (↑hw.unit⁻¹ : WittVector p O) *
          (algebraMap (WittVector p O) _ (WittVector.teichmuller p (τ i) * w) *
            (subst Θ (E i) - algebraMap (WittVector p O) _ (WittVector.teichmuller p (ρ i)) * X i)) =
          algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (WittVector.teichmuller p (τ i)) *
          (subst Θ (E i) - algebraMap (WittVector p O) _ (WittVector.teichmuller p (ρ i)) * X i) := by
        rw [← mul_assoc, ← map_mul, mul_comm (WittVector.teichmuller p (τ i)) w, ← mul_assoc,
          IsUnit.val_inv_mul, one_mul]
      rw [hw'] at e3
      have e4 := e3
      rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PolyradiusRescaling.rescaleByPolyradius_distinguishedPowerSeries] at e4
      have hαi : C.α i ≠ 0 := by have := C.α_pos i hi; omega
      have hτ0 : τ i ≠ 0 := fun h0 => hLj.2.1 (Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [h0, zero_pow hαi]))
      have hle : V.v (∏ l, τ l ^ C.α l) ≤ V.v (τ i) := by
        have hd1 : τ i ∣ τ i ^ C.α i := dvd_pow_self (τ i) hαi
        have hd2 : τ i ^ C.α i ∣ ∏ l, τ l ^ C.α l :=
          Finset.dvd_prod_of_mem (fun l => τ l ^ C.α l) (Finset.mem_univ i)
        obtain ⟨c, hc⟩ := hd1.trans hd2
        rw [hc, map_mul]
        exact mul_le_of_le_one_right bot_le (V.le_one c)
      rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PolyradiusRescaling.rescaleByPolyradius_distinguishedPowerSeries]
      exact gaussQuotTeichmullerTorsionFree V n _ (τ i) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ h) _ hπ hτ0 hle e4
    · have hν : C.logFactor i = 1 := by simp [StrictLogChart.logFactor, hi]
      simpa only [hν, map_one, one_mul] using e2
  have hJB := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.jacobianDetGeProdRadii V n (∏ i, τ i ^ C.α i) ρ h E Θ hπ hE0 hΘ0 hrel
  rw [untiltNorm_congr_span V hspan, hdet] at hJB
  simp_rw [hρv] at hJB
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const] at hJB
  exact hJB

theorem monomialPowLeJacobianNorm (V : PerfectCompleteValuation p O) (n : ℕ) (S S' : Type u) [CommRing S] [CommRing S'] :
    MonomialPowLeJacobianNorm V n S S' :=
  monomialPowLeJacobianNorm_of_jacobianSectionOfPolydisc V n S S' (jacobianSectionOfPolydisc V n S S')

end

section
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.PolydiscFactorization

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def JacobianHypotheses (V : PerfectCompleteValuation p O) {n : ℕ} {S S' : Type u} [CommRing S] [CommRing S'] (C : StrictLogChart p n S)
    (C' : StrictLogChart p n S') (L : LogLift p C C') (Del : S') (T : Finset S) (γ : Fin n → ℕ) (I : Finset (Fin n))
    (δ : Fin n → ℕ) (f₀ : S) : Prop :=
  (∀ l, l ∉ C'.xs → δ l = 0) ∧
  f₀ ∈ T ∧ (∀ f ∈ T, ∃ c : S', L.Φ f - L.Φ f₀ * c ∈ Ideal.span {C'.definingEquation p}) ∧
  (∀ (s' : S') (N : ℕ), ∃ (m : ℕ) (u : S') (a a₁ : S) (y : S'), IsUnit (Ideal.Quotient.mk (Ideal.span {C'.definingEquation p}) u) ∧
      L.Φ f₀ ^ m * u - L.Φ a₁ ∈ Ideal.span {C'.definingEquation p} ∧
      L.Φ f₀ ^ m * u * (s' - C'.monomial ^ N * y) - L.Φ a ∈ Ideal.span {C'.definingEquation p} ∧
      ∀ (j : S →+* WittVector p O) (τ₀ : Fin n → O), IsLift V C j τ₀ → IsDistinguished V (j (C.definingEquation p)) →
        (untiltNorm V (j (C.definingEquation p)) (j a) : ℝ) ≤ (⨆ f ∈ T, (untiltNorm V (j (C.definingEquation p)) (j f) : ℝ)) ^ m ∧
        (untiltNorm V (j (C.definingEquation p)) (j a₁) : ℝ) ≤ (⨆ f ∈ T, (untiltNorm V (j (C.definingEquation p)) (j f) : ℝ)) ^ m) ∧
  IsJacobianDet V C C' L Del ∧
  (∀ (j j'' : S →+* WittVector p O) (τ₀ τ₀'' : Fin n → O), IsLift V C j τ₀ → IsLift V C j'' τ₀'' →
      IsDistinguished V (j (C.definingEquation p)) →
      IsDistinguished V (j'' (C.definingEquation p)) → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.InOpenPolydiscUntilt (V := V) C j j''
        (fun i => if i ∈ I then (untiltNorm V (j (C.definingEquation p)) (j (∏ l, C.coord l ^ γ l)) : ℝ) else 1) →
      (⨆ f ∈ T, (untiltNorm V (j'' (C.definingEquation p)) (j'' f) : ℝ)) = ⨆ f ∈ T, (untiltNorm V (j (C.definingEquation p)) (j f) : ℝ)) ∧
  (∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O), IsLift V C' j' τ' → IsDistinguished V (j' (C'.definingEquation p)) →
      (⨆ f ∈ T, (untiltNorm V (j' (C'.definingEquation p)) (j' (L.Φ f)) : ℝ)) = untiltNorm V (j' (C'.definingEquation p)) (j' (∏ l, C'.coord l ^ δ l)))

theorem untiltNorm_monomial_pow_card_le_of_jacobianHypotheses (V : PerfectCompleteValuation p O) (hAC : MonicPolynomialsHaveRoots V) {n : ℕ} {S S' : Type u} [CommRing S] [CommRing S']
    (C : StrictLogChart p n S) (C' : StrictLogChart p n S') (L : LogLift p C C') (Del : S') (T : Finset S) (γ : Fin n → ℕ)
    (I : Finset (Fin n)) (δ : Fin n → ℕ) (f₀ : S) (h : JacobianHypotheses V C C' L Del T γ I δ f₀)
    (hPF : PolydiscFactorsThroughLift V C C' L γ I) :
    ∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O), IsLift V C' j' τ' → IsDistinguished V (j' (C'.definingEquation p)) →
      untiltNorm V (j' (C'.definingEquation p)) (j' (L.Φ (∏ l, C.coord l ^ γ l))) ^ I.card ≤ untiltNorm V (j' (C'.definingEquation p)) (j' Del) := by
  obtain ⟨h1, h3, h4, h5, h6, h7, h8⟩ := h
  exact monomialPowLeJacobianNorm V n S S' hAC C C' L Del T γ I δ f₀ h1 h3 h4 h5 h6 h7 h8
    (normBoundOnPolydiscOfMemSpan_of_polydiscFactorsThroughLift V C C' L f₀ γ I hPF)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
