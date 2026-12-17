import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterMatchingConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.FinitelyGeneratedImage
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.LiftOfTiltValuation
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.ValuationOfSubring
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotientMap
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.DescentConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.SeminormLtOneIdeal
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.UniquePrimeOver
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.UniquePointOverOfCenters
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.unique_point_over_of_untilt_centers (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V) {Λ kb : Type u} [CommRing Λ]
    [Field kb] [Algebra Λ (WittVector p O)] [Algebra kb O] (M : Submonoid ℤ) [IsLocalization M Λ]
    (hCU : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimes V Λ kb) (hNF : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite kb) (hVT : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion kb) (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a)
    {K Kb : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
    {jj : ℕ} {F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K jj} {Fb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety kb Kb jj} {red : Λ →+* kb} {D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb}
    {T : Finset K} {Tb : Finset Kb} {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K} {τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb} {R : Subalgebra Λ K} {Rb : Subalgebra kb Kb}
    [IsLocalRing Rb] (hset : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsMatchedCenterSetting V F Fb red D T Tb P τP R Rb)
    {S' : Type u} [CommRing S'] {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S'} {L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C'} {Lb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C')}
    {A' : Subalgebra Λ K} {σ' : S' →+* A'} {z : Ideal S'} {δ : Fin D.n → ℕ} {f₀ : K}
    (hpack : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsUntiltChartPresentationAtBoundary D T R C' L Lb A' σ' z δ f₀)
    {B LL : Type u} [CommRing B] [IsDomain B] [IsLocalRing B] [IsRegularLocalRing B] [Field LL] [Algebra B LL]
    [IsFractionRing B LL] (ψ : S' →+* B) (hBz : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsLocalizedQuotientHom (p : S') z ψ)
    (hrsp : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun i : Fin C'.xs.card => ψ (C'.coord (C'.xs.orderEmbOfFin rfl i))))
    (ιK : Kb →+* LL) (hιK : ∀ (x : D.Rb) (s : D.S), D.ιb x = Ideal.Quotient.mk _ s → ιK x = algebraMap B LL (ψ (L.Φ s)))
    (φ : Rb →+* B) (hφ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsCompatibleLocalHom Rb ιK φ)
    (G₀ : Subalgebra kb Kb) (hG₀ : G₀.FG) (hGR : G₀ ≤ Rb)
    (hRloc : ∀ x ∈ Rb, ∃ g ∈ G₀, ∃ d ∈ G₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn Rb d ∧ x * d = g) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsUniquePrimeOver φ ψ := by
  classical
  intro Q hQp hQ
  obtain ⟨hpk, hxα⟩ := hpack
  have hpk' := hpk
  obtain ⟨hΦ, -, -, -, -, -, -, ⟨algΛ', hftΛ', -⟩, -⟩ := hpk'
  obtain ⟨hιbij, hιbbij, hft, hCR, hRX, hCRb, hRbX, hred, hRC, hπ, hπb, hMP, hCorr, hRc, hRbc⟩ := hset
  have hBK : Function.Injective (algebraMap B LL) := IsFractionRing.injective B LL
  letI ikb : Algebra kb LL := (ιK.comp (algebraMap kb Kb)).toAlgebra
  haveI : FaithfulSMul kb LL := (faithfulSMul_iff_algebraMap_injective kb LL).2 (algebraMap kb LL).injective
  have hkbc : ∀ r, ιK (algebraMap kb Kb r) = algebraMap kb LL r := fun _ => rfl
  obtain ⟨Aψ, hfgψ, hAψ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.exists_fg_image (kb := kb) M algΛ' hftΛ' ((algebraMap B LL).comp ψ) hkb
  have hβp : ψ (p : S') = 0 := hBz.1
  obtain ⟨hxm, hli⟩ := hrsp
  have hxs0 : ∀ l ∈ C'.xs, ψ (C'.coord l) ≠ 0 := fun l hl h0 => by
    have : l ∈ Set.range (C'.xs.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hl
    obtain ⟨i, rfl⟩ := this
    exact _root_.IsRegularLocalRing.notMem_maximalIdeal_sq _ hxm hli i
      (by rw [h0]; exact Ideal.zero_mem _)
  have hπne : ψ (∏ l, C'.coord l ^ C'.α l) ≠ 0 := by
    rw [map_prod, Finset.prod_ne_zero_iff]
    intro l _
    rw [map_pow]
    by_cases hl : l ∈ C'.xs
    · exact pow_ne_zero _ (hxs0 l hl)
    · rw [C'.α_zero l hl, pow_zero]; exact one_ne_zero
  have phim : ∀ x : Rb, φ x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ := fun x => Subring.subset_closure (Or.inl ⟨x, rfl⟩)
  have psim : ∀ y : S', ψ y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ := fun y => Subring.subset_closure (Or.inr ⟨y, rfl⟩)
  have hDR : D.Rb ≤ Rb := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.le_of_mem_normalized_blowup hRbc.1
  have hπR : ((D.πRb : D.Rb) : Kb) ∈ Rb := hDR (D.πRb).2
  set xπ : Rb := ⟨_, hπR⟩
  have hφπ : φ xπ = ψ (∏ l, C'.coord l ^ C'.α l) * ψ L.wπ := by
    apply hBK
    rw [hφ.1, ← map_mul, ← L.hπ]
    exact hιK D.πRb _ D.hπb
  have hxαB : ψ (∏ l, C'.coord l ^ C'.α l) ∈ maximalIdeal B := (hBz.2.2.2.1 _).2 hxα
  have hπm : xπ ∈ maximalIdeal Rb := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h2 : IsUnit (φ xπ) := hu.map φ
    rw [hφπ] at h2
    exact (mem_maximalIdeal _).1 hxαB (isUnit_of_mul_isUnit_left h2)
  have hxπ0 : (xπ : Kb) ≠ 0 := fun h => by
    have : φ xπ = 0 := by
      apply hBK; rw [hφ.1, map_zero]; change ιK (xπ : Kb) = 0; rw [h, map_zero]
    rw [hφπ] at this
    exact mul_ne_zero hπne ((L.wπ_unit.map ψ).ne_zero) this
  have hne : ∃ x : Rb, (x : Kb) ∈ G₀ ∧ x ∈ maximalIdeal Rb ∧ (x : Kb) ≠ 0 := by
    obtain ⟨g, hg, d, hd, hdU, hxd⟩ := hRloc _ hπR
    refine ⟨⟨g, hGR hg⟩, hg, ?_, ?_⟩
    · have e : (⟨g, hGR hg⟩ : Rb) = xπ * ⟨d, hGR hd⟩ := Subtype.ext (by simp [xπ, ← hxd])
      rw [e]; exact Ideal.mul_mem_right _ _ hπm
    · change g ≠ 0
      rw [← hxd]; exact mul_ne_zero hxπ0 hdU.2.1
  obtain ⟨w, hw, hval⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.exists_valuation_of_subring Rb ψ ιK φ Aψ (fun x => by rw [hAψ]; rfl) hBz hφ hNF hVT hfgψ hkbc G₀ hG₀ hGR
    hRloc Q hQ hne
  have top : ∀ y, y ∈ w.R := fun y => by rw [hw]; exact Algebra.mem_top
  have h1 : ∀ s, w.v (algebraMap B LL (ψ s)) ≤ 1 := fun s => (hval ⟨ψ s, psim s⟩).1
  have hπ0 : 0 < w.v (algebraMap B LL (ψ (∏ l, C'.coord l ^ C'.α l))) := by
    rcases (w.nonneg _).lt_or_eq with h | h
    · exact h
    · exact absurd ⟨top _, (map_ne_zero_iff _ hBK).2 hπne, top _⟩ ((w.supp _ (top _)).1 h.symm)
  have hwu : (⟨ψ L.wπ, psim _⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) ∉ Q := by
    intro h
    obtain ⟨u, hu⟩ := L.wπ_unit
    have hinv : (⟨ψ L.wπ, psim _⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) * ⟨ψ ↑u⁻¹, psim _⟩ = 1 :=
      Subtype.ext (by simp only [Subring.coe_mul, OneMemClass.coe_one, ← map_mul, ← hu, Units.mul_inv, map_one])
    exact hQp.ne_top ((Ideal.eq_top_iff_one _).2 (hinv ▸ Q.mul_mem_right _ h))
  have hπQ : (⟨ψ (∏ l, C'.coord l ^ C'.α l), psim _⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) ∈ Q := by
    have hm := (hQ xπ).2 hπm
    have e : (⟨φ xπ, phim xπ⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) = ⟨ψ (∏ l, C'.coord l ^ C'.α l), psim _⟩ * ⟨ψ L.wπ, psim _⟩ :=
      Subtype.ext (by simp only [Subring.coe_mul]; exact hφπ)
    rw [e] at hm
    rcases hQp.mem_or_mem hm with h | h
    · exact h
    · exact absurd h hwu
  have hπ1 : w.v (algebraMap B LL (ψ (∏ l, C'.coord l ^ C'.α l))) < 1 := (hval _).2.2 hπQ
  have hc : ∀ f ∈ Rb, w.v (ιK f) ≤ 1 ∧ (w.v (ιK f) < 1 ↔ ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn Rb f) := by
    intro f hf
    have e : ιK f = algebraMap B LL (φ ⟨f, hf⟩) := (hφ.1 ⟨f, hf⟩).symm
    rw [e]
    refine ⟨(hval ⟨_, phim _⟩).1, ?_⟩
    rw [(hval ⟨_, phim _⟩).2, hQ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isUnitIn_iff_isUnit Rb ⟨f, hf⟩, mem_maximalIdeal, mem_nonunits_iff]
  have hιKb : ∀ (x : D.Rb) (s : D.S), D.ιb x = Ideal.Quotient.mk _ s →
      ιK x = algebraMap B LL (ψ (Lb.Φ s)) := fun x s hs => by rw [← hΦ]; exact hιK x s hs
  obtain ⟨τ₂, τQ, htp, hτz, hτQ, hcent⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.exists_lift_of_tilt_valuation V D C' Lb ψ ιK hιKb hF1 hkb hCRb w hw hβp h1 hπ0 hπ1 _ Rb
    hRbc.1 hc
  have hpz₂ : (p : S') ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.seminormLtOneIdeal ((algebraMap B LL).comp ψ) w hw h1 := by
    change w.v (algebraMap B LL (ψ (p : S'))) < 1
    rw [hβp, map_zero, (w.supp 0 (top 0)).2 (fun h => h.2.1 rfl)]; exact one_pos
  have hzz := ((hCU hAC K Kb jj F Fb red D T Tb hιbij hιbbij hft hCR hRX hCRb hRbX hred hRC hπ hπb hMP P τP R Rb
    hCorr hRc hRbc S' C' L Lb A' σ' z δ f₀ hpk (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.seminormLtOneIdeal ((algebraMap B LL).comp ψ) w hw h1) τ₂ τQ Rb
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isPrime_seminormLtOneIdeal _ w hw h1) hpz₂ hπ1 htp hτz hτQ hcent).1).1 rfl
  have hz : ∀ s, s ∈ z ↔ w.v (algebraMap B LL (ψ s)) < 1 := fun s => by rw [← hzz]; rfl
  intro b
  obtain ⟨-, hsurj, hunit, hmax, -⟩ := hBz
  obtain ⟨y, m, hm, he⟩ := hsurj (b : B)
  have hmQ : (⟨ψ m, psim m⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) ∉ Q := fun h => hm ((hz m).2 ((hval _).2.2 h))
  have he' : (⟨ψ m, psim m⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) * b = ⟨ψ y, psim y⟩ := Subtype.ext he
  have hu := hunit m hm
  constructor
  · intro hb
    have hy : (⟨ψ y, psim y⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) ∈ Q := he' ▸ Q.mul_mem_left _ hb
    have hyz : y ∈ z := (hz y).2 ((hval _).2.2 hy)
    have := (hmax y).2 hyz
    rw [← he] at this
    rcases (maximalIdeal.isMaximal B).isPrime.mem_or_mem this with h | h
    · exact absurd h ((mem_maximalIdeal _).not.2 (not_not.2 hu))
    · exact h
  · intro hb
    have hyz : y ∈ z := (hmax y).1 (by rw [← he]; exact Ideal.mul_mem_left _ _ hb)
    have hy : (⟨ψ y, psim y⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) ∈ Q := ((hval _).2).1 ((hz y).1 hyz)
    rw [← he'] at hy
    rcases hQp.mem_or_mem hy with h | h
    · exact absurd h hmQ
    · exact h

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.UniquePointOverOfCenters
