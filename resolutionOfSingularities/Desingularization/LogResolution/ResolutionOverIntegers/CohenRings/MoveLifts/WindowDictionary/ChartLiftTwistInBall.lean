import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TeichmullerTwist
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.GradedTwist
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O}

theorem completionIdeal_le_comap_of_isLift {n : ℕ} {S : Type u} [CommRing S] {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {f : S →+* WittVector p O}
    {τ₀ : Fin n → O} (hf : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C f τ₀) :
    C.completionIdeal ≤ (Ideal.span ({(p : WittVector p O), WittVector.teichmuller p (∏ i, τ₀ i ^ C.α i)} : Set _)).comap f := by
  refine Ideal.span_le.2 ?_
  rintro _ (rfl | rfl)
  · show f _ ∈ Ideal.span _
    rw [map_natCast]; exact Ideal.subset_span (by simp)
  · show f _ ∈ Ideal.span _
    have : WittVector.teichmuller p (∏ i, τ₀ i ^ C.α i) ∣ f C.monomial := by
      simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, map_prod, map_pow]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
      by_cases hi : i ∈ C.xs
      · obtain ⟨w, -, hw⟩ := hf.1 i hi
        exact pow_dvd_pow_of_dvd ⟨w, hw⟩ _
      · rw [C.α_zero i hi, pow_zero, pow_zero]
    obtain ⟨y, hy⟩ := this
    rw [hy]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))

theorem ringHom_ext_of_isLift_of_eq_on_homogeneous {n J : ℕ} {S : Type u} [CommRing S] {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} (𝒢 : GradedChart (p := p) C J)
    {f g : S →+* WittVector p O} {τ₀ : Fin n → O} (hf : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C f τ₀) (hg : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C g τ₀)
    (h : ∀ u s, s ∈ 𝒢.𝒜 u → f s = g s) : f = g := by
  set I := Ideal.span ({(p : WittVector p O), WittVector.teichmuller p (∏ i, τ₀ i ^ C.α i)} : Set (WittVector p O))
  haveI : IsAdicComplete I (WittVector p O) := TeichmullerAdicCompleteness.isAdicComplete_span_p_teichmuller Vp (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.wittIsAdicComplete Vp) _ hf.2.1 hf.2.2
  have hfI := completionIdeal_le_comap_of_isLift hf
  have hgI := completionIdeal_le_comap_of_isLift hg
  refine RingHom.ext fun s => ?_
  rw [← sub_eq_zero]
  refine IsHausdorff.haus (IsAdicComplete.toIsHausdorff (I := I) (M := WittVector p O)) _ fun M => ?_
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
  refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.GradedTwistRingHom.induction_homogeneous_of_mem_completionIdeal_pow 𝒢 M (fun s => f s - g s ∈ I ^ M) (fun s hs => ?_) (fun u s hs => ?_)
    (fun a b ha hb => ?_) s
  · exact Ideal.sub_mem _ ((Ideal.pow_right_mono hfI M).trans (Ideal.le_comap_pow f M) hs)
      ((Ideal.pow_right_mono hgI M).trans (Ideal.le_comap_pow g M) hs)
  · rw [h u s hs, sub_self]; exact zero_mem _
  · have e : f (a + b) - g (a + b) = (f a - g a) + (f b - g b) := by rw [map_add, map_add]; ring
    rw [e]; exact Ideal.add_mem _ ha hb

theorem valuation_inv_sub_one_lt_one (c : Oˣ) (hc : Vp.v ((c : O) - 1) < 1) : Vp.v (((c⁻¹ : Oˣ) : O) - 1) < 1 := by
  have h1 : Vp.v (c : O) * Vp.v ((c⁻¹ : Oˣ) : O) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have hv1 : Vp.v (c : O) = 1 := by
    refine le_antisymm (Vp.le_one _) (not_lt.1 fun hlt => ?_)
    have := mul_lt_one_of_nonneg_of_lt_one_left zero_le hlt (Vp.le_one ((c⁻¹ : Oˣ) : O))
    rw [h1] at this; exact lt_irrefl _ this
  have e : ((c⁻¹ : Oˣ) : O) - 1 = -(((c⁻¹ : Oˣ) : O) * ((c : O) - 1)) := by
    rw [mul_sub, Units.inv_mul, mul_one]; ring
  have hvi : Vp.v ((c⁻¹ : Oˣ) : O) = 1 := by
    rwa [hv1, one_mul] at h1
  rw [e, Valuation.map_neg, map_mul, hvi, one_mul]; exact hc

variable {j : ℕ}

theorem prod_teichmullerUnit_inv_zpow_mul (c₀ : Fin j → Oˣ) (u : Fin j → ℤ) :
    ((∏ k, teichmullerUnit (p := p) (fun k => (c₀ k)⁻¹) k ^ u k : (WittVector p O)ˣ) : WittVector p O) *
      ((∏ k, teichmullerUnit (p := p) c₀ k ^ u k : (WittVector p O)ˣ) : WittVector p O) = 1 := by
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  have e : ∀ k, teichmullerUnit (p := p) (fun k => (c₀ k)⁻¹) k ^ u k * teichmullerUnit (p := p) c₀ k ^ u k = 1 := by
    intro k
    have : teichmullerUnit (p := p) (fun k => (c₀ k)⁻¹) k = (teichmullerUnit (p := p) c₀ k)⁻¹ := by simp [teichmullerUnit]
    rw [this, inv_zpow, inv_mul_cancel]
  simp only [e, Finset.prod_const_one, Units.val_one]
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k} {j : ℕ}
variable {π : IdealSheaf k K} {U : PointSpace k K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U)

theorem inBall_of_isChartLift_of_twist (hTL : TorusTwistLiftOfGradedChart Vp c.n c.S) (𝒢 : GradedChart (p := p) c.C j) (cu : Fin j → (WittVector p O)ˣ)
    {j1 j2 jc1 jc2 : c.S →+* WittVector p O} {τ1 τ2 τ1' τ2' : Fin c.n → O}
    (hj1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp c.C j1 τ1) (hj2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp c.C j2 τ2) (hjc1L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp c.C jc1 τ1)
    (hjc1 : ∀ u s, s ∈ 𝒢.𝒜 u → jc1 s = ((∏ k, cu k ^ u k : (WittVector p O)ˣ) : WittVector p O) * j1 s)
    (hjc2 : ∀ u s, s ∈ 𝒢.𝒜 u → jc2 s = ((∏ k, cu k ^ u k : (WittVector p O)ˣ) : WittVector p O) * j2 s)
    (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp c.C j1 j2) {r : NNReal} {strict : Bool}
    (hd : if strict then Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c.C j1 j2 < r else Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c.C j1 j2 ≤ r)
    {X1 X2 : UntiltPoint Vp k K t} (hX1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K) X1 jc1 τ1')
    (hX2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K) X2 jc2 τ2') :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := π) (U := U) (AlgHom.id k K) X1 X2 r strict := by
  obtain ⟨jc1', hjc1', hL', -, hiso, -⟩ := hTL c.C j 𝒢 cu j1 τ1 hj1
  have e1 : jc1' = jc1 := ringHom_ext_of_isLift_of_eq_on_homogeneous 𝒢 hL' hjc1L fun u s hs => by rw [hjc1' u s hs, hjc1 u s hs]
  subst e1
  obtain ⟨hdist, hsc'⟩ := hiso j2 jc2 τ2 hj2 hjc2
  refine ⟨c, jc1', jc2, τ1', τ2', hX1, hX2, hsc' hsc, ?_⟩
  rw [hdist]; exact hd
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization
