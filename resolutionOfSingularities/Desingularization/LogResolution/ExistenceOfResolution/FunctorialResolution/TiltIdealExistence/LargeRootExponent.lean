import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.GlobalIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.RootExponentCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.Support
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.TiltGenerators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.TiltIdealSheaves
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceInBall
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.TeichmullerLift
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ChartSeminormTransferSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.LargeRootExponent
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [hp : Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.untiltNorm_le_sup_of_mem_span {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    {S : Type u} [CommRing S] (j : S →+* WittVector p O) (ξ : WittVector p O) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (H : Finset S) :
    ∀ s ∈ Ideal.span (H : Set S), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (j s) ≤ H.sup fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (j h) := by
  have hN := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) _ hD
  intro s hs
  induction hs using Submodule.span_induction with
  | mem x hx => exact Finset.le_sup (f := fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (j h)) hx
  | zero => rw [map_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.untiltNorm_zero]; exact zero_le
  | add x y _ _ hx hy => rw [map_add]; exact (hN.2.2.1 _ _).trans (max_le hx hy)
  | smul a x _ hx =>
    rw [smul_eq_mul, map_mul, hN.2.1]
    exact (mul_le_of_le_one_left zero_le (hN.2.2.2.2.2.1 _)).trans hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.teichmuller_prod_pow {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {n : ℕ} {S : Type u} [CommRing S]
    (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (τ : S →+* O) (jτ : S →+* WittVector p O) (hjT : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift C τ jτ) (e : Fin n → ℕ) :
    jτ (∏ i, C.coord i ^ e i) = WittVector.teichmuller p (∏ i, τ (C.coord i) ^ e i) := by
  simp only [map_prod, map_pow, hjT.2]

end

section

open AlgebraicGeometry CategoryTheory NNReal

variable {p : ℕ} [hp : Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.tilt_ideal_exists_of_two_le_rootExponent (hR0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.RootExponentAtLeastTwo.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TiltIdealExists.{u} p := by
  intro s X J hJ χ L γ hχ tb
  obtain ⟨-, hsupp, hball⟩ := hJ
  set xa : χ.S := ∏ i, χ.C.coord i ^ χ.C.α i with hxa
  set K := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal (J.comap χ.c)).comap (Ideal.Quotient.mk (Ideal.span {χ.C.equation p})) with hK
  obtain ⟨H, hH⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.exists_finset_span_eq (p := p) χ.S hχ.2.2.1 K
  have hπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal (X.π.comap χ.c) = Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) xa} := by
    apply SetLike.coe_injective
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdealOfSpec_eq]
    exact hχ.2.2.2.2.1
  have hsupp' : ((J.comap χ.c).support : Set (Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})))) ⊆
      ((X.π.comap χ.c).support : Set (Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})))) := by
    rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap]
    exact fun y hy => hsupp hy
  obtain ⟨M, hM⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.exists_pow_mem_globalIdeal (J.comap χ.c) (X.π.comap χ.c) _ hsupp' hπ
  have hxaM : xa ^ M ∈ Ideal.span (H : Set χ.S) := by
    rw [hH, hK, Ideal.mem_comap, map_pow]; exact hM
  obtain ⟨q, T', hq, hT'mem, hkey⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.exists_tilt_generators_bounding_untilt_norm (p := p) χ.n χ.S χ.C H M
  refine ⟨q, hq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.tiltIdealSheaf tb T', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.isIntegrallyClosed_tiltIdealSheaf tb T', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.support_tiltIdealSheaf_subset X χ L γ hχ tb T' (M * q) hT'mem, ?_⟩
  intro O _ _ _ Vp hAC hF1 j τb hj hcorr
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.idealNormAt_tiltIdealSheaf]
  set τ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb with hτdef
  obtain ⟨jτ, hjT, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_unique_teichmuller_lift (p := p) (O := O) χ.n χ.S χ.C τ
  have htp : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp χ.C τ := hcorr.1
  obtain ⟨hL, hD⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.teichmuller_lift_isPointLift Vp χ.n χ.S χ.C τ jτ htp hjT
  have hchτ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ jτ := ⟨⟨_, hL⟩, hD⟩
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp
  obtain ⟨⟨τ₀, hLj⟩, hDj⟩ := hj
  have hcb := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.correspondsIffInBall_of_untiltNormIsValuation Vp χ.n χ.S hN hAC χ.C j jτ τ₀ τ hLj hDj htp hjT).1 hcorr
  have hr0 : 2 ≤ X.r0 := hR0 s X χ L γ hχ O Vp j ⟨⟨τ₀, hLj⟩, hDj⟩
  set wγ := Vp.v (∏ i, τ (χ.C.coord i) ^ γ i) with hwγ
  have hxal : Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer χ.C τ) = wγ ^ X.r0 := by
    rw [hwγ, ← map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer, ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hχ.2.2.2.1 i, ← pow_mul, mul_comm]
  have hpos : 0 < Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer χ.C τ) := pos_iff_ne_zero.2 fun h => htp.1 (Vp.eq_zero _ h)
  have hw1 : wγ < 1 := by
    by_contra hc
    push Not at hc
    have : wγ = 1 := le_antisymm (Vp.le_one _) hc
    have h2 := htp.2
    rw [hxal, this, one_pow] at h2
    exact lt_irrefl _ h2
  have hw0 : 0 < wγ := pos_iff_ne_zero.2 fun h => by
    rw [hxal, h, zero_pow (by omega)] at hpos; exact lt_irrefl _ hpos
  have hlt : Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer χ.C τ) < wγ := by
    rw [hxal]; exact pow_lt_self_of_lt_one₀ hw0 hw1 (by omega)
  have hTγ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (jτ (χ.C.equation p)) (jτ (∏ l, χ.C.coord l ^ γ l)) = wγ := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.teichmuller_prod_pow χ.C τ jτ hjT γ]; exact (hN _ hD).1 _
  have hballeq := hball O Vp hAC hF1 χ L γ hχ jτ j hchτ ⟨⟨τ₀, hLj⟩, hDj⟩ hcb.1
    (by rw [hTγ]; exact_mod_cast lt_of_le_of_lt hcb.2 hlt)
  rw [← hballeq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.chartIdealUntiltNorm_eq_sup Vp χ jτ hD J H (by rw [hH])]
  have hxaMv : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (jτ (χ.C.equation p)) (jτ (xa ^ M)) = Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer χ.C τ) ^ M := by
    rw [map_pow, hxa, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.teichmuller_prod_pow χ.C τ jτ hjT χ.C.α, ← map_pow, (hN _ hD).1, map_pow]
    rfl
  have hge : Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer χ.C τ) ^ M ≤ H.sup fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (jτ (χ.C.equation p)) (jτ h) := by
    rw [← hxaMv]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.untiltNorm_le_sup_of_mem_span Vp jτ _ hD H _ hxaM
  have hk := hkey O Vp τ jτ htp hjT
  rw [max_eq_left hge] at hk
  rw [← hk, NNReal.coe_pow]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.LargeRootExponent
