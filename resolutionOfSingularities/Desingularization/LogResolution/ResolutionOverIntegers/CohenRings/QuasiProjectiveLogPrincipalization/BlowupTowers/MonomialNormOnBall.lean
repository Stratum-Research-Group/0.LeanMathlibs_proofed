import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.FiberSum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartWithBallPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FormalExpansionMap
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MinimalExponents
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularityOfSncCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal)
universe u

namespace VanishingLogCoordinates

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
variable {m : ℕ} {t : Fin m → Λ}

theorem seminorm_eq_one_of_isUnitIn {P : UntiltPoint Vp Λ K t} {R : Subalgebra Λ K} (hPR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) {u : K} (hu : IsUnitIn R u) :
    P.seminorm u = 1 := by
  have hCy := ChartDistanceProperties.untiltFieldIsValued Vp
  have h1 := (hPR.2 u hu.1).1
  have h2 := (hPR.2 _ hu.2.2).1
  have hm : P.seminorm u * P.seminorm u⁻¹ = 1 := by
    rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.valuation_mul hCy P (hPR.1 hu.1) (hPR.1 hu.2.2), mul_inv_cancel₀ hu.2.1,
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.valuation_one hCy P]
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.eq_one_of_mul_eq_one_of_le_one _ _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.valuation_nonneg P u) h2 hm h1
end

end VanishingLogCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.VanishingLogCoordinates in
theorem monomialNormLeSupOnBall_of_existsChartWithBallPoints (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ]
    [CharP κ p] (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)
    (hCh : ChartWithBallPoints.ExistsChartWithBallPoints Λ p κ red s t φ) : MonomialNormBound.MonomialNormLeSupOnBall Λ p κ red s t φ := by
  intro hB O _ _ _ Vp hAC hBoundedSeminormsArePullbacks K _ _ _ jF F W V P R C hW hVo hsnc hP hRV hPR hCs f hfR hf0 a ha
  classical
  haveI := hB.noeth
  have hCy := ChartDistanceProperties.untiltFieldIsValued Vp
  obtain ⟨c, jj, τ, e, hRA, hL, he_inj, he_small, he_onto, hxw, hball⟩ :=
    hCh hB O Vp hAC hBoundedSeminormsArePullbacks K jF F W V P R C hW hVo hsnc hP hRV hPR hCs
  obtain ⟨q, hq, hRq⟩ := hRA
  have hAR : ∀ x ∈ c.A, x ∈ R := fun x hx => by rw [hRq]; exact Algebra.subset_adjoin (Or.inl hx)
  have hUq : ∀ d : c.A, d ∉ q → IsUnitIn R (d : K) := fun d hd => hRq ▸ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartLocalization.isUnitIn_localizationAt c.A q hd
  obtain ⟨-, hfm, hfin, hM1⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialExpansionMinimalExponents_of_isNoetherianRing Λ K (frameBoundaryIdeal F.toEquivariantBoundaryVariety) R C ⟨c.A, c.chart, q, hq, hRq⟩ hCs f hfR hf0
  set ms := hfin.toFinset with hmsdef
  have hms : (ms : Set (Fin C.r → ℕ)) = minimalElements (exponentUpperSet R C.boundaryEquation f) := hfin.coe_toFinset
  have hxR : ∀ i, C.boundaryEquation i ∈ R := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.boundaryEquation_mem C hCs
  obtain ⟨cf, hcfR, hfeq⟩ := exists_monomial_expansion_minimalElements C.boundaryEquation hxR f hfm ms hms
  have hcnot := hM1 ms cf hms hcfR hfeq
  have haM : a ∈ ms := by rw [hmsdef, Set.Finite.mem_toFinset]; exact ha
  choose w hwU hxw' using hxw
  set U : (Fin C.r → ℕ) → K := fun b => ∏ l, w l ^ b l with hUdef
  have hUU : ∀ b, IsUnitIn R (U b) := fun b => isUnitIn_prod _ _ fun l _ => isUnitIn_pow (hwU l) _
  have hconv : ∀ b, monomial C.boundaryEquation b = U b * ((∏ i, c.xA i ^ fiberSum e b i : c.A) : K) := by
    intro b
    rw [monomial_eq_mul_prod_pow_fiberSum C.boundaryEquation e w (fun i => (c.xA i : K)) hxw' b]
    push_cast; rfl
  have hBs : ∀ b i, fiberSum e b i ≠ 0 → i ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.vanishingLogCoordinates Vp c.C τ := by
    intro b i h; obtain ⟨l, rfl⟩ := exists_eq_of_fiberSum_ne_zero e b i h; exact he_small l
  have hBxs : ∀ b i, fiberSum e b i ≠ 0 → i ∈ c.C.xs := fun b i h => (Finset.mem_filter.1 (hBs b i h)).1
  obtain ⟨D1, hD1, hD1f⟩ := exists_common_denominator_of_mem_localizationAt c.A q hq ({()} : Finset Unit) (fun _ => f) (fun _ _ => hRq ▸ hfR)
  obtain ⟨F1, hF1⟩ := hD1f () (Finset.mem_singleton_self _)
  obtain ⟨D2, hD2, hD2g⟩ := exists_common_denominator_of_mem_localizationAt c.A q hq ms (fun b => U b * cf b)
    (fun b hb => hRq ▸ R.mul_mem (hUU b).1 (hcfR b hb))
  choose! G hG using hD2g
  have hA : D2 * F1 = ∑ b ∈ ms, (∏ i, c.xA i ^ fiberSum e b i) * (D1 * G b) := by
    apply Subtype.coe_injective
    push_cast
    rw [hF1, hfeq, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have h1 := hG b hb
    push_cast at h1
    rw [h1, hconv b]
    push_cast
    ring
  obtain ⟨s1, hs1⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {c.C.definingEquation p}) (c.fch.ι (D2 * F1))
  choose fl hfl using fun b => Ideal.Quotient.mk_surjective (I := Ideal.span {c.C.definingEquation p}) (c.fch.ι (D1 * G b))
  have hS0 : Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) (s1 - ∑ b ∈ ms, (∏ i, c.C.coord i ^ fiberSum e b i) * fl b) = 0 := by
    rw [map_sub, map_sum, hs1, hA, map_sum, sub_eq_zero]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [map_mul, mk_prod_coord_pow_eq_toQuotient c (fiberSum e b) (hBxs b), hfl]
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 hS0)
  set E := ms.image (fiberSum e) with hEdef
  let fS : (Fin c.n → ℕ) → c.S := fun β => if h : ∃ b ∈ ms, fiberSum e b = β then fl h.choose else 0
  have hfS : ∀ b ∈ ms, fS (fiberSum e b) = fl b := by
    intro b hb
    have h : ∃ b' ∈ ms, fiberSum e b' = fiberSum e b := ⟨b, hb, rfl⟩
    simp only [fS, dif_pos h]
    rw [fiberSum_injective he_inj h.choose_spec.2]
  have hinj : Set.InjOn (fiberSum e) (ms : Set (Fin C.r → ℕ)) := fun x _ y _ h => fiberSum_injective he_inj h
  have heq : 1 * s1 = (∑ β ∈ E, (∏ i, c.C.coord i ^ β i) * fS β) + c.C.definingEquation p * u := by
    rw [hEdef, Finset.sum_image hinj, one_mul]
    have : ∑ b ∈ ms, (∏ i, c.C.coord i ^ fiberSum e b i) * fS (fiberSum e b) =
        ∑ b ∈ ms, (∏ i, c.C.coord i ^ fiberSum e b i) * fl b :=
      Finset.sum_congr rfl fun b hb => by rw [hfS b hb]
    rw [this, mul_comm (c.C.definingEquation p) u, hu]
    ring
  have hE : ∀ β ∈ E, ∀ i, β i ≠ 0 → i ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.vanishingLogCoordinates Vp c.C τ := by
    intro β hβ i hi
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hβ
    exact hBs b i hi
  have hsmall_bd : ∀ y ∈ vanishingCoordinateIdeal Vp c τ, (y : K) ∈ boundaryStratumIdeal R C.boundaryEquation Set.univ := by
    let I' : Ideal c.A :=
      { carrier := {y | (y : K) ∈ boundaryStratumIdeal R C.boundaryEquation Set.univ}
        add_mem' := fun hx hy => by
          simp only [Set.mem_ofPred_eq, Subalgebra.coe_add] at hx hy ⊢
          exact (Submodule.span R _).add_mem hx hy
        zero_mem' := by
          simp only [Set.mem_ofPred_eq, ZeroMemClass.coe_zero]
          exact (Submodule.span R _).zero_mem
        smul_mem' := fun r y hy => by
          simp only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul] at hy ⊢
          have := (Submodule.span R _).smul_mem (⟨(r : K), hAR _ r.2⟩ : R) hy
          rwa [Subalgebra.smul_def] at this }
    suffices h : vanishingCoordinateIdeal Vp c τ ≤ I' from fun y hy => h hy
    rw [vanishingCoordinateIdeal, Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨l, rfl⟩ := he_onto i hi
    show ((c.xA (e l) : c.A) : K) ∈ boundaryStratumIdeal R C.boundaryEquation Set.univ
    have hx : ((c.xA (e l) : c.A) : K) = (w l)⁻¹ * C.boundaryEquation l := by
      rw [hxw' l, ← mul_assoc, inv_mul_cancel₀ (hwU l).2.1, one_mul]
    rw [hx]
    have := (Submodule.span R (C.boundaryEquation '' Set.univ)).smul_mem (⟨(w l)⁻¹, (hwU l).2.2⟩ : R)
      (Submodule.subset_span (Set.mem_image_of_mem C.boundaryEquation (Set.mem_univ l)))
    rwa [Subalgebra.smul_def] at this
  have hf : ∀ β ∈ E, ∀ t', ¬ Vp.v (WittVector.constantCoeff (jj t')) < 1 →
      t' * fS β ∉ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.vanishingLogCoordinateIdeal Vp c.C τ := by
    intro β hβ t' ht' hmem
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hβ
    rw [hfS b hb] at hmem
    obtain ⟨at', s', hs', hts'⟩ := exists_sub_mem_vanishingLogCoordinateIdeal Vp c jj τ hL.2.1 t'
    have h1 : s' * fl b ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.vanishingLogCoordinateIdeal Vp c.C τ := by
      have e1 : s' * fl b = t' * fl b - (t' - s') * fl b := by ring
      rw [e1]
      exact Ideal.sub_mem _ hmem (Ideal.mul_mem_right _ _ hts')
    have hs'1 : ¬ Vp.v (WittVector.constantCoeff (jj s')) < 1 := by
      intro hlt
      apply ht'
      have e2 : WittVector.constantCoeff (jj t') =
          WittVector.constantCoeff (jj s') + WittVector.constantCoeff (jj (t' - s')) := by
        rw [← map_add, ← map_add]; congr 1; ring
      rw [e2]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hlt (v_constantCoeff_lt_one_of_mem_vanishingLogCoordinateIdeal Vp c.C jj τ hL.2.1 hts'))
    have hUat : IsUnitIn R (at' : K) := isUnitIn_of_not_v_constantCoeff_lt_one Vp hL hPR hAR at' s' hs' hs'1
    have hpull := mem_vanishingCoordinateIdeal_of_mem_vanishingLogCoordinateIdeal Vp c jj τ hL.2.1 (at' * (D1 * G b)) (s' * fl b)
      (by rw [map_mul, map_mul, hs', hfl]) h1
    have hbd := hsmall_bd _ hpull
    have hG' := hG b hb
    have hu4 : IsUnitIn R ((at' : K) * (D1 : K) * (D2 : K) * U b) :=
      isUnitIn_mul (isUnitIn_mul (isUnitIn_mul hUat (hUq D1 hD1)) (hUq D2 hD2)) (hUU b)
    have hcf : cf b = ((at' : K) * (D1 : K) * (D2 : K) * U b)⁻¹ * ((at' * (D1 * G b) : c.A) : K) := by
      push_cast
      rw [hG', show (at' : K) * ((D1 : K) * ((D2 : K) * (U b * cf b))) =
        ((at' : K) * (D1 : K) * (D2 : K) * U b) * cf b by ring, ← mul_assoc, inv_mul_cancel₀ hu4.2.1, one_mul]
    apply hcnot b hb
    rw [hcf]
    have := (Submodule.span R (C.boundaryEquation '' Set.univ)).smul_mem (⟨_, hu4.2.2⟩ : R) hbd
    rwa [Subalgebra.smul_def] at this
  obtain ⟨J, hJ⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) c.n c.S c.C jj).1
  set Sset := {x | ∃ Q, InUnitBall (frameBoundaryIdeal F.toEquivariantBoundaryVariety) V P Q ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R ∧ x = Q.seminorm f} with hSdef
  have hbdd : BddAbove Sset := ⟨1, by rintro x ⟨Q, -, hcQ, rfl⟩; exact (hcQ.2 f hfR).1⟩
  have hX : ∀ ε ψ, IsOpenUnitBallPoint Vp ε ψ →
      (untiltNorm Vp (ψ (J (c.C.definingEquation p))) (ψ (J s1)) : ℝ) ≤ sSup Sset := by
    intro ε ψ hbp
    obtain ⟨Q, hQL, hQD, hQR⟩ := hball J hJ ε ψ hbp
    have hv := seminorm_eq_untiltNorm_of_isChartLift hQL (D2 * F1) s1 hs1
    have hF : ((D2 * F1 : c.A) : K) = (D2 : K) * ((D1 : K) * f) := by push_cast; rw [hF1]
    rw [hF, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.valuation_mul hCy Q (hQR.1 (hAR _ D2.2)) (hQR.1 (R.mul_mem (hAR _ D1.2) hfR)),
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.valuation_mul hCy Q (hQR.1 (hAR _ D1.2)) (hQR.1 hfR), seminorm_eq_one_of_isUnitIn hQR (hUq D2 hD2),
      seminorm_eq_one_of_isUnitIn hQR (hUq D1 hD1), one_mul, one_mul] at hv
    have hv' : (untiltNorm Vp (ψ (J (c.C.definingEquation p))) (ψ (J s1)) : ℝ) = Q.seminorm f := by rw [hv]; rfl
    rw [hv']
    exact le_csSup hbdd ⟨Q, hQD, hQR, rfl⟩
  have ht1 : ¬ Vp.v (WittVector.constantCoeff (jj 1)) < 1 := by
    rw [map_one, map_one, map_one]; exact lt_irrefl 1
  have hring := v_monomial_le_of_untiltNorm_le_on_ball Vp c.C jj τ J hL.2.1 hJ s1 1 u E fS ht1 hE heq hf (sSup Sset) hX
    (Finset.mem_image_of_mem _ haM)
  have hxmem : ((∏ i, c.xA i ^ fiberSum e a i : c.A) : K) ∈ R := hAR _ (Subtype.property _)
  rw [hconv a, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.valuation_mul hCy P (hPR.1 (hUU a).1) (hPR.1 hxmem), seminorm_eq_one_of_isUnitIn hPR (hUU a), one_mul,
    seminorm_prod_coordinate_pow_eq_of_isChartLift Vp hL (fiberSum e a) (hBxs a)]
  exact hring

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
