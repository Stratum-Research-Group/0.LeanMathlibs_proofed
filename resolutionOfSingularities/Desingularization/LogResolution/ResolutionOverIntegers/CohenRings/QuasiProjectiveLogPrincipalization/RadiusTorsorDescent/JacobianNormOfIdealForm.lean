import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianLinearCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianInvertibleMonomialIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FormalExpansionMap
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianNormBound
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
namespace JacobianElementNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity MvPowerSeries
universe u w

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (V : PerfectCompleteValuation p O)

theorem exists_isUnit_map_monomial_eq_teichmuller_mul {n : ℕ} {S : Type w} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O) (τ : Fin n → O)
    (hx : ∀ i ∈ C.xs, ∃ w : WittVector p O, IsUnit w ∧ j (C.coord i) = WittVector.teichmuller p (τ i) * w)
    (e : Fin n → ℕ) (he : ∀ l ∉ C.xs, e l = 0) :
    ∃ W : WittVector p O, IsUnit W ∧ j (∏ l, C.coord l ^ e l) = WittVector.teichmuller p (∏ l, τ l ^ e l) * W := by
  classical
  have hl : ∀ l, ∃ w : WittVector p O, IsUnit w ∧
      j (C.coord l) ^ e l = WittVector.teichmuller p (τ l ^ e l) * w := by
    intro l
    by_cases h : l ∈ C.xs
    · obtain ⟨w, hw, hj⟩ := hx l h
      exact ⟨w ^ e l, hw.pow _, by rw [hj, mul_pow, map_pow]⟩
    · exact ⟨1, isUnit_one, by rw [he l h]; simp⟩
  choose w hw hjw using hl
  refine ⟨∏ l, w l, Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one (fun l _ => hw l), ?_⟩
  rw [map_prod, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [map_pow, hjw]

theorem lift_monomial_dvd_of_sub_eq_mul_definingEquation {n : ℕ} {S : Type w} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O) (τ : Fin n → O)
    (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ) (a a' : Fin n → ℕ) (ha : ∀ l ∉ C.xs, a l = 0) (ha' : ∀ l ∉ C.xs, a' l = 0)
    (u u' : S) (hu : IsUnit u) (hu' : IsUnit u') (k : S)
    (hk : (∏ l, C.coord l ^ a' l) * u' - (∏ l, C.coord l ^ a l) * u = k * C.definingEquation p) :
    ∃ z, j k = j ((∏ l, C.coord l ^ a l) * u) * z := by
  classical
  have := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonomialSubstitution.isDomain V
  have hξ : IsDistinguished V (j (C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V n S C j τ hj
  obtain ⟨hTm, hmul, -, -, hzero, -, hcongN, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ
  obtain ⟨W1, hW1, e1⟩ := exists_isUnit_map_monomial_eq_teichmuller_mul C j τ hj.1 a ha
  obtain ⟨W2, hW2, e2⟩ := exists_isUnit_map_monomial_eq_teichmuller_mul C j τ hj.1 a' ha'
  have hτ0 : ∀ l ∈ C.xs, τ l ≠ 0 := fun l hl h0 => hj.2.1
    (Finset.prod_eq_zero (Finset.mem_univ l) (by rw [h0]; exact zero_pow (by have := C.α_pos l hl; omega)))
  have hc0 : (∏ l, τ l ^ a l) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => by
    by_cases hl : l ∈ C.xs
    · exact pow_ne_zero _ (hτ0 l hl)
    · rw [ha l hl, pow_zero]; exact one_ne_zero
  have hj1 : j ((∏ l, C.coord l ^ a l) * u) = WittVector.teichmuller p (∏ l, τ l ^ a l) * (W1 * j u) := by
    rw [map_mul, e1, mul_assoc]
  have hj2 : j ((∏ l, C.coord l ^ a' l) * u') = WittVector.teichmuller p (∏ l, τ l ^ a' l) * (W2 * j u') := by
    rw [map_mul, e2, mul_assoc]
  have hcg : j ((∏ l, C.coord l ^ a' l) * u') - j ((∏ l, C.coord l ^ a l) * u) ∈ Ideal.span {j (C.definingEquation p)} := by
    rw [← map_sub, hk, map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hv : V.v (∏ l, τ l ^ a' l) = V.v (∏ l, τ l ^ a l) := by
    have h0 := hcongN _ _ hcg
    rw [hj1, hj2] at h0
    simp only [hmul, hTm, hunit _ hW1, hunit _ hW2, hunit _ (hu.map j), hunit _ (hu'.map j), mul_one] at h0
    exact h0
  obtain ⟨e, he⟩ := V.dvd_of_le _ _ hv.le
  have hkk : j k * j (C.definingEquation p) =
      WittVector.teichmuller p (∏ l, τ l ^ a l) * (WittVector.teichmuller p e * W2 * j u' - W1 * j u) := by
    rw [← map_mul, ← hk, map_sub, hj1, hj2, he, map_mul]; ring
  have hU21 : WittVector.teichmuller p e * W2 * j u' - W1 * j u ∈ Ideal.span {j (C.definingEquation p)} := by
    rw [← hzero]
    have h0 : untiltNorm V _ (j k * j (C.definingEquation p)) = 0 :=
      (hzero _).2 (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
    rw [hkk, hmul, hTm] at h0
    exact (mul_eq_zero.mp h0).resolve_left (fun h => hc0 (V.eq_zero _ h))
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hU21
  have hξ0 : j (C.definingEquation p) ≠ 0 := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonomialSubstitution.ne_zero_of_isDistinguished V hξ
  have hjk : j k = WittVector.teichmuller p (∏ l, τ l ^ a l) * y := by
    apply mul_right_cancel₀ hξ0
    rw [hkk, ← hy]; ring
  have hU1 : IsUnit (W1 * j u) := hW1.mul (hu.map j)
  refine ⟨↑hU1.unit⁻¹ * y, ?_⟩
  rw [hjk, hj1, mul_assoc, ← mul_assoc (W1 * j u), IsUnit.mul_val_inv, one_mul]

end
end JacobianElementNorm
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
namespace JacobianElementNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames MvPowerSeries Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.JacobianDeterminantLinearPart
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {m : ℕ} {t : Fin m → Λ}

set_option maxHeartbeats 1600000 in
theorem untiltNorm_eq_of_isJacobianElement {π : IdealSheaf Λ K} {U U' : PointSpace Λ K} (P : UntiltPoint Vp Λ K t) (c : ZariskiChart p π U) (c'' : ZariskiChart p π U')
    (h : c.n = c''.n) (L L' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c''.C) (D D' : c''.S) (j'' : c''.S →+* WittVector p O)
    (τ'' : Fin c''.n → O) (hA : c.A ≤ c''.A)
    (hL : ∀ (a : K) (ha : a ∈ c.A) (ha' : a ∈ c''.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι ⟨a, ha⟩ →
      Ideal.Quotient.mk _ (L.Φ s) = c''.fch.ι ⟨a, ha'⟩)
    (hL' : ∀ (a : K) (ha : a ∈ c.A) (ha' : a ∈ c''.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι ⟨a, ha⟩ →
      Ideal.Quotient.mk _ (L'.Φ s) = c''.fch.ι ⟨a, ha'⟩)
    (hD : IsJacobianElement Vp c c'' h L D) (hD' : IsJacobianElement Vp c c'' h L' D')
    (hj : IsChartLift c'' (AlgHom.id Λ K) P j'' τ'') :
    (untiltNorm Vp (j'' (c''.C.definingEquation p)) (j'' D) : ℝ) = untiltNorm Vp (j'' (c''.C.definingEquation p)) (j'' D') := by
  classical
  have hlift := hj.2.1
  have hξ : IsDistinguished Vp (j'' (c''.C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp c''.n c''.S c''.C j'' τ'' hlift
  obtain ⟨hTm, hmul, -, -, hzero, -, -, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hξ
  obtain ⟨J'', hJ''⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) c''.n c''.S c''.C j'').1
  obtain ⟨JL, hJL⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) c.n c.S c.C (j''.comp L.Φ)).1
  obtain ⟨JL', hJL'⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) c.n c.S c.C (j''.comp L'.Φ)).1
  obtain ⟨⟨τ, hτ, -⟩, E, hE0, hE, hEs⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.logLiftFormalExpansionFunctorial Vp c.n c.S c''.n c''.S c.C c''.C L j'' τ'' J'' JL hlift hJ'' hJL
  obtain ⟨-, E', hE0', hE', -⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.logLiftFormalExpansionFunctorial Vp c.n c.S c''.n c''.S c.C c''.C L' j'' τ'' J'' JL' hlift hJ'' hJL'
  have e1 := hD j'' τ'' J'' E hlift hJ'' hE0 hE
  have e2 := hD' j'' τ'' J'' E' hlift hJ'' hE0' hE'
  rw [← e1, ← e2]
  have hdiff : ∀ i, ∃ ks, ks * c''.C.definingEquation p = L'.Φ (c.C.coord i) - L.Φ (c.C.coord i) := by
    intro i
    have h1 := hL ((c.xA i : c.A) : K) (c.xA i).2 (hA (c.xA i).2) (c.C.coord i) (c.hx i).symm
    have h2 := hL' ((c.xA i : c.A) : K) (c.xA i).2 (hA (c.xA i).2) (c.C.coord i) (c.hx i).symm
    exact Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp (h2.trans h1.symm))
  choose kf hkf using hdiff
  obtain ⟨hh, hPhi⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.formalExpansionEquationIsDistinguishedSeries Vp c.n c.S c.C (j''.comp L.Φ) τ JL hτ hJL
  set ξ := j'' (c''.C.definingEquation p) with hξd
  have hξm : ∀ x, x * ξ ∈ Ideal.span {ξ} := fun x => Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hJlin : ∀ (s : c''.S) (l : Fin c''.n), coeff (Finsupp.single l 1) (J'' (s * c''.C.definingEquation p)) =
      j'' s * coeff (Finsupp.single l 1) (J'' (c''.C.definingEquation p)) + coeff (Finsupp.single l 1) (J'' s) * ξ := by
    intro s l; rw [map_mul, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonomialSubstitution.coeff_single_one_mul, hJ''.1, hJ''.1]
  have hz : ∀ i, ∃ z, j'' (kf i) - j'' (L.Φ (c.C.logFactor i)) * z ∈ Ideal.span {ξ} := by
    intro i
    by_cases hi : i ∈ c.C.xs
    · have hk : (∏ l, c''.C.coord l ^ L'.a i l) * L'.u i - (∏ l, c''.C.coord l ^ L.a i l) * L.u i =
          kf i * c''.C.definingEquation p := by
        rw [hkf, L'.hx i hi, L.hx i hi]
      obtain ⟨z, hz⟩ := lift_monomial_dvd_of_sub_eq_mul_definingEquation Vp c''.C j'' τ'' hlift (L.a i) (L'.a i) (fun l hl => L.a_zero i l hl)
        (fun l hl => L'.a_zero i l hl) (L.u i) (L'.u i) (L.u_unit i) (L'.u_unit i) _ hk
      refine ⟨z, ?_⟩
      rw [hz, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor, if_pos hi, L.hx i hi, sub_self]; exact zero_mem _
    · refine ⟨j'' (kf i), ?_⟩
      rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor, if_neg hi]; simp only [map_one, one_mul, sub_self]; exact zero_mem _
  choose z hz using hz
  have h1 : ∀ i (l : Fin c''.n), j'' (L'.Φ (c.C.logFactor i)) * coeff (Finsupp.single l 1) (E' i) -
      (j'' (L.Φ (c.C.logFactor i)) * coeff (Finsupp.single l 1) (E i) +
        coeff (Finsupp.single l 1) (J'' (c''.C.definingEquation p)) * j'' (kf i)) ∈ Ideal.span {ξ} := by
    intro i l
    have a1 := congrArg (coeff (Finsupp.single l 1)) (hE i)
    have a2 := congrArg (coeff (Finsupp.single l 1)) (hE' i)
    rw [coeff_single_one_algebraMap_add_mul] at a1 a2
    have a3 : L'.Φ (c.C.coord i) = L.Φ (c.C.coord i) + kf i * c''.C.definingEquation p := by rw [hkf]; ring
    rw [a3, map_add, map_add, hJlin, a1] at a2
    exact Ideal.mem_span_singleton'.mpr ⟨coeff (Finsupp.single l 1) (J'' (kf i)), by linear_combination a2⟩
  have h2 : ∀ i, j'' (L'.Φ (c.C.logFactor i)) - j'' (L.Φ (c.C.logFactor i)) ∈ Ideal.span {ξ} := by
    intro i
    by_cases hi : i ∈ c.C.xs
    · rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor, if_pos hi, ← map_sub, ← hkf, map_mul]; exact hξm _
    · rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor, if_neg hi]; simp only [map_one, sub_self]; exact zero_mem _
  have h3 : ∀ l : Fin c''.n, j'' L.v * coeff (Finsupp.single l 1) (J'' (c''.C.definingEquation p)) +
      WittVector.teichmuller p (∏ i, τ i ^ c.C.α i) *
        ∑ m, coeff (Finsupp.single m 1) hh * coeff (Finsupp.single l 1) (E m) ∈ Ideal.span {ξ} := by
    intro l
    have b1 := congrArg (coeff (Finsupp.single l 1)) (hEs (c.C.definingEquation p))
    rw [hPhi, coeff_single_one_subst h E hE0, L.map_equation_eq_unit_mul, map_mul, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonomialSubstitution.coeff_single_one_mul, hJ''.1, hJ''.1] at b1
    simp_rw [coeff_single_one_Phi] at b1
    have hs : ∑ m, -(WittVector.teichmuller p (∏ i, τ i ^ c.C.α i) * coeff (Finsupp.single m 1) hh) *
        coeff (Finsupp.single l 1) (E m) = -(WittVector.teichmuller p (∏ i, τ i ^ c.C.α i) *
          ∑ m, coeff (Finsupp.single m 1) hh * coeff (Finsupp.single l 1) (E m)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun m _ => by ring
    rw [hs] at b1
    exact Ideal.mem_span_singleton'.mpr ⟨-coeff (Finsupp.single l 1) (J'' L.v), by linear_combination b1⟩
  have h5 : ∀ i, j'' (L.Φ (c.C.logFactor i)) ∉ Ideal.span {ξ} := by
    intro i hmem
    have h0 := (hzero _).2 hmem
    by_cases hi : i ∈ c.C.xs
    · obtain ⟨w, hw, hjw⟩ := hτ.1 i hi
      rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor, if_pos hi] at h0
      have : (j''.comp L.Φ) (c.C.coord i) = j'' (L.Φ (c.C.coord i)) := rfl
      rw [← this, hjw, hmul, hTm, hunit _ hw, mul_one] at h0
      apply hτ.2.1
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [Vp.eq_zero _ h0]; exact zero_pow (by have := c.C.α_pos i hi; omega))
    · rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor, if_neg hi] at h0; simp only [map_one, hunit _ isUnit_one] at h0; exact one_ne_zero h0
  exact_mod_cast (untiltNorm_jacobianDet_eq_of_linear_congr Vp h hξ E E' (fun i => j'' (L.Φ (c.C.logFactor i))) (fun i => j'' (L'.Φ (c.C.logFactor i)))
    (fun i => j'' (kf i)) z (fun m => coeff (Finsupp.single m 1) hh)
    (fun l => coeff (Finsupp.single l 1) (J'' (c''.C.definingEquation p))) (j'' L.v) (∏ i, τ i ^ c.C.α i)
    (L.v_unit.map j'') hτ.2.2 h1 h2 h3 hz h5).symm

end
end JacobianElementNorm
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
