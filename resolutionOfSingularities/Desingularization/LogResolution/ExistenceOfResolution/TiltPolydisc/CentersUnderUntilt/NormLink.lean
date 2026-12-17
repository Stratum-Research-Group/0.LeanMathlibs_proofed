import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.UntiltFieldValuation
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.ValuationOfCorrespondingPoints
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrincipalBoundaryCenterCondition
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.TeichmullerLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.LocalizedQuotientMap
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.ExistsPartnerLifts
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.JacobianChartSetting
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointLift
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointLiftSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.NormLink
set_option synthInstance.maxHeartbeats 400000
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.norm_link_of_partner_link (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb]
    [Algebra Λ (WittVector p O)] [Algebra kb O] (hTC : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterLeIffTiltCenterLeOfPrincipalBoundary V Λ kb) (hPL : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.ExistsPartnerLifts V Λ kb) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.ValuesMatchOnRegularParameters V Λ kb := by
  intro K Kb _ _ _ _ _ _ jj F Fb red D T Tb P τP R Rb S' _ C' L Lb A' σ' z δ f₀ Del μ hH _ ιK hιK x0 hx0R hx0
    P' τP' R' Rb' hCU hU hT hRR l
  obtain ⟨j', τ₀', sQ, σQ, τ, -, hDj, hLO, hCorr, -, -, hSC, hdB, hlink⟩ :=
    hPL K Kb jj F Fb red D T Tb P τP R Rb S' C' L Lb A' σ' z δ f₀ Del μ hH ιK hιK P' τP' R' hCU hU hRR
  have hAC := hH.1
  obtain ⟨-, -, hset, -, ⟨⟨hpack, -⟩, -, -, -, -, -, hnorms⟩, -, -⟩ := hH
  obtain ⟨-, -, -, hCR, hRX, hCRb, hRbX, hred, hRC, hπ, hπb, hMP, hCUP, hUP, hTP⟩ := hset
  obtain ⟨-, -, -, -, hsurj, hker, hσΦ, -, -, hpz, hFz, -, hNonU, -, hδ, -, hsp, hform, -, ⟨hAR, -, -⟩, -⟩ := hpack
  have hRbRb' : Rb ≤ Rb' := (hTC hAC K Kb jj F Fb red D T Tb hCR hRX hCRb hRbX hred hRC hπ hπb hMP P' P τP' τP
    R' R Rb' Rb hCU hCUP hU hUP hT hTP).1 hRR
  obtain ⟨-, w, hOver, hcent⟩ := hU
  obtain ⟨-, w', hOver', hcent'⟩ := hT
  have hA'P : ∀ a : A', (a : K) ∈ P'.R := fun a => hOver.1 ▸ hcent.1 (hRR (hAR a.2))
  have hform' : ∀ s' : S', ∃ (m : ℕ) (u a a₁ : K), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn A' u ∧ a ∈ D.R ∧ a₁ ∈ D.R ∧
      f₀ ^ m * u = a₁ ∧ f₀ ^ m * u * ((σ' s' : A') : K) = a := fun s' => by
    obtain ⟨m, u, a, a₁, hu, ha, ha₁, -, -, h1, h2⟩ := hform s'
    exact ⟨m, u, a, a₁, hu, ha, ha₁, h1, h2⟩
  have hxn : ∀ l ∈ C'.xs, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (C'.coord l)) = V.v (sQ (C'.coord l)) :=
    fun l hl => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.untiltNorm_coord_eq_of_corresponds V hDj hCorr hl
  have hx := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.lift_coord_not_mem_span V D P' C' L j' hLO hDj (fun l hl => by
    rw [hxn l hl]; exact fun h0 => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.coord_ne_zero_of_isTiltPoint V hCorr.1 hl (V.eq_zero _ h0))
  have hv := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.untiltField_valuation_eq V D P' C' L A' σ' j' hLO hA'P hker hsurj hσΦ f₀ δ hδ hsp hform' hx
  obtain ⟨jT, hjT, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_unique_teichmuller_lift (p := p) (O := O) D.n S' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') sQ
  have hsQt : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') sQ := hCorr.1
  obtain ⟨hlT, hDT⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.teichmuller_lift_isPointLift V D.n S' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') sQ jT hsQt hjT
  obtain ⟨hDelμ, hαμ⟩ := hnorms (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') (Or.inr rfl) jT _ hlT hDT
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.untiltNorm_teichmuller_eq V hjT] at hDelμ hαμ
  rw [← hDelμ] at hαμ
  have hxal : V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C' sQ) < V.v (sQ Del) ^ 2 := by
    have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C' sQ = sQ (∏ l, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').coord l ^ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').α l) := by
      simp only [map_prod, map_pow]; rfl
    rw [e]; exact hαμ
  have hdB' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') sQ σQ * V.v (sQ Del) ≤ V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C' sQ) := by exact_mod_cast hdB
  have hdB1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') sQ σQ < 1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.lt_one_of_mul_le_of_lt_sq hdB' hxal (V.le_one _)
  have hcu : ∀ m : S', m ∉ z → V.v (σQ m) = 1 := by
    intro m hm
    have hU1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R ((σ' m : A') : K) := by
      by_contra hnu
      obtain ⟨s, hs, hse⟩ := (hNonU (σ' m)).1 ⟨hAR (σ' m).2, hnu⟩
      have hk : m - s ∈ RingHom.ker σ' := by rw [RingHom.mem_ker, map_sub, hse, sub_self]
      rw [hker] at hk
      have hle : Ideal.span {C'.equation p} ≤ z := Ideal.span_le.2 (Set.singleton_subset_iff.2 hFz)
      exact hm (by simpa using z.add_mem (hle hk) hs)
    have hU' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' ((σ' m : A') : K) := ⟨hRR hU1.1, hU1.2.1, hRR hU1.2.2⟩
    have hw1 : w.v ((σ' m : A') : K) = 1 :=
      le_antisymm (hcent.2 _ hU'.1).1 (not_lt.1 fun h => ((hcent.2 _ hU'.1).2.1 h) hU')
    rw [hOver.2, hv m] at hw1
    have hj1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' m) = 1 := by exact_mod_cast hw1
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.valuation_eq_one_of_sameCenter V hSC m (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.valuation_eq_one_of_corresponds V hDj hCorr m hj1)
  have hx0P : x0 l ∈ τP'.R := hOver'.1 ▸ hcent'.1 (hRbRb' (hx0R l))
  have hx0v : τP'.seminorm (x0 l) ≤ 1 := by rw [← hOver'.2]; exact (hcent'.2 _ (hRbRb' (hx0R l))).1
  obtain ⟨o, ho⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.exists_algebraMap_eq_of_fractionFieldNorm_le_one V (τP'.η ⟨x0 l, hx0P⟩) (by
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint.seminorm, dif_pos hx0P] at hx0v; exact_mod_cast hx0v)
  have hτv : τP'.seminorm (x0 l) = V.v o := by
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint.seminorm, dif_pos hx0P]; rw [← ho, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.fractionFieldNorm_algebraMap]
  obtain ⟨w0, hw, hxw⟩ := hx0 l
  obtain ⟨⟨a0, b0⟩, rfl⟩ := IsLocalization.mk'_surjective
    (z.map (Ideal.Quotient.mk (Ideal.span {(p : S')}))).primeCompl w0
  obtain ⟨s1, rfl⟩ := Ideal.Quotient.mk_surjective a0
  obtain ⟨m1, hm1⟩ := Ideal.Quotient.mk_surjective (b0 : S' ⧸ Ideal.span {(p : S')})
  have hspec := IsLocalization.mk'_spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (Ideal.Quotient.mk (Ideal.span {(p : S')}) s1) b0
  have hm1z : m1 ∉ z := by
    intro h
    apply b0.2
    rw [← hm1]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.mk_mem_map_iff _ z hpz m1).2 h
  have hs1z : s1 ∉ z := by
    intro h
    have hu : IsUnit (algebraMap (S' ⧸ Ideal.span {(p : S')}) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (Ideal.Quotient.mk _ s1)) := by
      rw [← hspec]; exact hw.mul (IsLocalization.map_units _ b0)
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) _ _).1 hu ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.mk_mem_map_iff _ z hpz s1).2 h)
  have heq : ιK (x0 l) * algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z m1) =
      algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z (C'.coord (C'.xs.orderEmbOfFin rfl l) * s1)) := by
    have hψm : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z m1 = algebraMap (S' ⧸ Ideal.span {(p : S')}) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (b0 : S' ⧸ _) := by
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap; rw [RingHom.comp_apply, hm1]
    rw [hxw, ← map_mul, hψm, mul_assoc, hspec, map_mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z)]
    rfl
  have hl := hlink (x0 l) hx0P (hx0R l) _ _ hm1z heq
  rw [← ho, ← map_mul] at hl
  have hl2 := congrArg V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsChartFormOfTiltPoint.inj hl)
  simp only [map_mul] at hl2
  rw [hcu m1 hm1z, hcu s1 hs1z, mul_one, mul_one] at hl2
  have hl' := C'.xs.orderEmbOfFin_mem rfl l
  have e3 : V.v (σQ (C'.coord (C'.xs.orderEmbOfFin rfl l))) = V.v (sQ (C'.coord (C'.xs.orderEmbOfFin rfl l))) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.valuation_coord_eq_of_tiltChartDist_lt_one V hdB1 hl' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.coord_ne_zero_of_isTiltPoint V hCorr.1 hl')
  rw [hτv, hl2, hv, hxn _ hl', e3]

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.NormLink
