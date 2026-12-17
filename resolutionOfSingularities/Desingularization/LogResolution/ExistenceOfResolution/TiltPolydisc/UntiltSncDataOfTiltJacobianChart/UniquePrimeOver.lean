import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterMatchingConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.LocalQuotientDescent
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.DescentConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.DistinctCoordinateContractions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.SeminormLtOneIdeal
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.SeminormOfGeneratedSubring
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
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.UniquePrimeOver
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isUnitIn_iff_isUnit {k K : Type u} [CommRing k] [Field K] [Algebra k K] (R : Subalgebra k K) (x : R) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (x : K) ↔ IsUnit x := by
  constructor
  · rintro ⟨-, h0, hi⟩
    refine isUnit_iff_exists_inv.2 ⟨⟨(x : K)⁻¹, hi⟩, Subtype.ext ?_⟩
    simp [mul_inv_cancel₀ h0]
  · intro hu
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.1 hu
    have hyK : (x : K) * (y : K) = 1 := by
      have := congrArg (fun t : R => (t : K)) hy
      simpa using this
    have hx0 : (x : K) ≠ 0 := fun h => by rw [h, zero_mul] at hyK; exact zero_ne_one hyK
    refine ⟨x.2, hx0, ?_⟩
    rw [inv_eq_of_mul_eq_one_right hyK]; exact y.2

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isUniquePrimeOver_of_setup (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V) {Λ kb : Type u} [CommRing Λ]
    [CommRing kb] [Algebra Λ (WittVector p O)] [Algebra kb O] (M : Submonoid ℤ) [IsLocalization M Λ]
    (hCD : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltCentersMatchPrimes V Λ kb) (hNF : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite Λ) (hVT : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion Λ)
    {K Kb : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
    {jj : ℕ} {F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K jj} {Fb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety kb Kb jj} {red : Λ →+* kb} {D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb}
    {T : Finset K} {Tb : Finset Kb} {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K} {τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb} {R : Subalgebra Λ K} {Rb : Subalgebra kb Kb}
    [IsLocalRing R] (hset : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsMatchedCenterSetting V F Fb red D T Tb P τP R Rb)
    {S' : Type u} [CommRing S'] {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S'} {L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C'} {Lb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C')}
    {A' : Subalgebra kb Kb} {σ' : S' →+* A'} {z : Ideal S'} {δ : Fin D.n → ℕ} {f₀ : Kb}
    (hpack : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltChartPresentation D Tb Rb C' L Lb A' σ' z δ f₀)
    {B LL : Type u} [CommRing B] [IsDomain B] [IsLocalRing B] [IsRegularLocalRing B] [Field LL] [Algebra B LL]
    [IsFractionRing B LL] (ψ : S' →+* B) (hBz : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsLocalizedQuotientHom (C'.equation p) z ψ)
    (hrsp : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun i : Fin C'.xs.card => ψ (C'.coord (C'.xs.orderEmbOfFin rfl i))))
    (ιK : K →+* LL) (hιK : ∀ (x : D.R) (s : D.S), D.ι x = Ideal.Quotient.mk _ s → ιK x = algebraMap B LL (ψ (L.Φ s)))
    (φ : R →+* B) (hφ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsCompatibleLocalHom R ιK φ)
    (G₀ : Subalgebra Λ K) (hG₀ : G₀.FG) (hGR : G₀ ≤ R) (hDG : D.R ≤ G₀)
    (hRloc : ∀ x ∈ R, ∃ g ∈ G₀, ∃ d ∈ G₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R d ∧ x * d = g)
    (hπm : ∀ h : ((D.πR : D.R) : K) ∈ R, (⟨_, h⟩ : R) ∈ maximalIdeal R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsUniquePrimeOver φ ψ := by
  classical
  intro Q hQp hQ
  obtain ⟨hιbij, hιbbij, hft, hCR, hRX, hCRb, hRbX, hred, hRC, hπ, hπb, hMP, hCU, hRc, hRbc⟩ := hset
  have hCDu := hCD hAC K Kb jj F Fb red D T Tb hιbij hιbbij hft hCR hRX hCRb hRbX hred hRC hπ hπb hMP P τP R Rb
    hCU hRc hRbc S' C' L Lb A' σ' z δ f₀ hpack
  obtain ⟨-, -, -, -, -, -, -, ⟨algΛ', hftΛ', hΦΛ⟩, -⟩ := hpack
  obtain ⟨-, -, hΛ0⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.isDomain_noetherian_charZero_of_localization Λ K M
  have hBK : Function.Injective (algebraMap B LL) := IsFractionRing.injective B LL
  have hιΛ : ∀ r, ιK (algebraMap Λ K r) = algebraMap B LL (ψ (algΛ' r)) := fun r => by
    have e := hιK (algebraMap Λ D.R r) (D.algΛ r) (D.ιΛ r)
    rw [← RingHom.comp_apply L.Φ, hΦΛ] at e
    exact e
  have hΛinj : Function.Injective (ψ.comp algΛ') := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    have h0 : ιK (algebraMap Λ K a) = 0 := by rw [hιΛ]; simp only [RingHom.comp_apply] at ha; rw [ha, map_zero]
    exact (FaithfulSMul.algebraMap_injective Λ K) (by rw [(map_eq_zero_iff ιK ιK.injective).1 h0, map_zero])
  have hβF : ψ (C'.equation p) = 0 := hBz.1
  have hβp : algebraMap B LL (ψ (p : S')) ≠ 0 := by
    rw [map_ne_zero_iff _ hBK]
    have : (p : S') = algΛ' (p : Λ) := (map_natCast algΛ' p).symm
    rw [this, ← RingHom.comp_apply, ← map_zero (ψ.comp algΛ')]
    intro h
    exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) (hΛinj h)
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
  letI iΛ : Algebra Λ LL := ((algebraMap B LL).comp (ψ.comp algΛ')).toAlgebra
  have hΛLL : ∀ r, algebraMap Λ LL r = algebraMap B LL (ψ (algΛ' r)) := fun _ => rfl
  have hΛc : ∀ r, ιK (algebraMap Λ K r) = algebraMap Λ LL r := hιΛ
  have phim : ∀ x : R, φ x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ := fun x => Subring.subset_closure (Or.inl ⟨x, rfl⟩)
  have psim : ∀ y : S', ψ y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ := fun y => Subring.subset_closure (Or.inr ⟨y, rfl⟩)
  have hπR : ((D.πR : D.R) : K) ∈ R := hGR (hDG (D.πR).2)
  set xπ : R := ⟨_, hπR⟩
  have hφπ : φ xπ = ψ (∏ l, C'.coord l ^ C'.α l) * ψ L.wπ := by
    apply hBK
    rw [hφ.1, ← map_mul, ← L.hπ]
    exact hιK D.πR _ D.hπ
  have hxπ0 : (xπ : K) ≠ 0 := fun h => by
    have : φ xπ = 0 := by
      apply hBK; rw [hφ.1, map_zero]; change ιK (xπ : K) = 0; rw [h, map_zero]
    rw [hφπ] at this
    exact mul_ne_zero hπne ((L.wπ_unit.map ψ).ne_zero) this
  obtain ⟨w, hw, hval⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.exists_seminorm_of_generatedSubring R ψ ιK φ algΛ' hΛLL hBz hφ hNF hVT hftΛ' hΛinj hΛc G₀ hG₀ hGR hRloc Q hQ
    ⟨xπ, hDG (D.πR).2, hπm hπR, hxπ0⟩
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
    have hm := (hQ xπ).2 (hπm hπR)
    have e : (⟨φ xπ, phim xπ⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) = ⟨ψ (∏ l, C'.coord l ^ C'.α l), psim _⟩ * ⟨ψ L.wπ, psim _⟩ :=
      Subtype.ext (by simp only [Subring.coe_mul]; exact hφπ)
    rw [e] at hm
    rcases hQp.mem_or_mem hm with h | h
    · exact h
    · exact absurd h hwu
  have hπ1 : w.v (algebraMap B LL (ψ (∏ l, C'.coord l ^ C'.α l))) < 1 := (hval _).2.2 hπQ
  have hc : ∀ f ∈ R, w.v (ιK f) ≤ 1 ∧ (w.v (ιK f) < 1 ↔ ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R f) := by
    intro f hf
    have e : ιK f = algebraMap B LL (φ ⟨f, hf⟩) := (hφ.1 ⟨f, hf⟩).symm
    rw [e]
    refine ⟨(hval ⟨_, phim _⟩).1, ?_⟩
    rw [(hval ⟨_, phim _⟩).2, hQ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isUnitIn_iff_isUnit R ⟨f, hf⟩, mem_maximalIdeal, mem_nonunits_iff]
  obtain ⟨j₂, τ₂, P₂, hl, hd, hn, hP, hU⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.exists_lift_of_seminorm V D C' L ψ ιK hιK M hAC hF1 hCR w hw hβF hβp h1 hπ0 hπ1
    _ R hRc.1 hc
  have hFz : C'.equation p ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.seminormLtOneIdeal ((algebraMap B LL).comp ψ) w hw h1 := by
    change w.v (algebraMap B LL (ψ (C'.equation p))) < 1
    rw [hβF, map_zero, (w.supp 0 (top 0)).2 (fun h => h.2.1 rfl)]; exact one_pos
  have hzz := (hCDu _ j₂ τ₂ P₂ R (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isPrime_seminormLtOneIdeal _ w hw h1) hFz hπ1 hl hd hn hP hU).1.1 rfl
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

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.UniquePrimeOver
