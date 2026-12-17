import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.BallSupNormPow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.MonomialBallSupPow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.DvdExponentsOfUnitMulMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.MonomialPowSpanLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.UntiltIdealNormMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.BallSupNormGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SupremumOnCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ZariskiChartLogLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.SupremumOnChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall

universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem nonUnitsMemBoundaryIdeal_of_boundaryContainsParameters {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
    {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : FrobeniusLiftBase Λ p κ red s t φ)
    {K : Type u} [Field K] [Algebra Λ K] {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (hFp : F.p = p) (hsc : BoundaryContainsParameters F t) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.NonUnitsMemBoundaryIdeal F := by
  intro R hR a ha
  obtain ⟨A, hA, -, hRA, hAX⟩ := F.inv R hR
  obtain ⟨S0, -, -, -, hS⟩ := F.idl A hA hAX
  have hπ := hS R hRA
  have hmax : a ∈ IsLocalRing.maximalIdeal Λ := (IsLocalRing.mem_maximalIdeal a).2 ha
  rw [hB.maxl] at hmax
  have hp : (p : K) ∈ F.π R := hFp ▸ F.pπ R hR
  have ht : ∀ i, algebraMap Λ K (t i) ∈ F.π R := fun i => hsc R hR i
  rw [hπ] at hp ht ⊢
  clear ha
  induction hmax using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨i, rfl⟩
    · rw [map_natCast]; exact hp
    · exact ht i
  | zero => rw [map_zero]; exact (Submodule.span R S0).zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact (Submodule.span R S0).add_mem hx hy
  | smul c x _ hx =>
    rw [smul_eq_mul, map_mul]
    have e1 : algebraMap Λ K c * algebraMap Λ K x = (⟨algebraMap Λ K c, R.algebraMap_mem c⟩ : R) • algebraMap Λ K x := rfl
    rw [e1]; exact (Submodule.span R S0).smul_mem _ hx

theorem supremumOnChart_of_finiteNormalization (hFN : FiniteNormalization Λ) (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsZariskiChartWithRegularLogCoordsOfFaithful Λ)
    (hBR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated Λ) : SupremumOnChart Λ p κ red s t φ := by
  classical
  intro hB K _ _ _ O _ _ _ Vp j F eqv V T r₀ hVP hWin I hI _hII hIc R hRV hR1
  obtain ⟨hFp, hsc, -, -, -, -, hAC⟩ := hVP
  have hM : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN
  have hVar : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB
  obtain ⟨⟨W, hWm, hVW⟩, hsnc, -, -, -, hTm, hTpi, -⟩ := hWin
  have hvar := hM.var hWm
  have hVv : IsNormalVariety V := hVar.openVar K V W hvar.1 hVW ⟨R, hRV⟩
  have sepV : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.IsSeparatedSpace V := hVv.2
  obtain ⟨g, hgM, hTg⟩ := hTm.2.2 R hRV
  have hr : 0 < r₀ := by
    rcases Nat.eq_zero_or_pos r₀ with h0 | h0
    · exfalso; apply hR1
      rw [hTpi R hRV g hTg, h0, pow_zero]; exact Submodule.subset_span rfl
    · exact h0
  have hnn : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.NonUnitsMemBoundaryIdeal F := nonUnitsMemBoundaryIdeal_of_boundaryContainsParameters hB F hFp hsc
  subst hFp
  have hBase : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsBaseRingOrFinitePBasisField F.p Λ := Or.inl ⟨inferInstance, κ, inferInstance, inferInstance, red, e, m, s, t, φ, hB⟩
  have hpK : (F.p : K) ≠ 0 ∨ (F.p : Λ) = 0 := by
    by_cases h : (F.p : Λ) = 0
    · exact Or.inr h
    · refine Or.inl fun hK => h ?_
      apply FaithfulSMul.algebraMap_injective Λ K
      rw [map_natCast, map_zero]; exact hK
  obtain ⟨c, hRc, -, -, hloc, hxR, hxm, hli⟩ := hZ K j F W V R hBase hpK hnn hWm hVW hRV (hsnc R hRV) hR1
  obtain ⟨γ, hγ⟩ := MonomialExponents.exists_mul_eq_exponent_of_eq_spanIn_pow MonomialIdealNorm.dvdExponentsOfPowEqUnitMulMonomial c R hRc hxR hxm hli g hgM.2.1 hgM.1 r₀ hr (hTpi R hRV g hTg)
  obtain ⟨S0, hS0f, hS0A, -, hIS⟩ := hI c.A c.chart c.sub
  set H : Finset c.A := hS0f.toFinset.subtype (· ∈ c.A) with hHdef
  have hHS : (fun a : c.A => (a : K)) '' (H : Set c.A) = S0 := by
    ext x; constructor
    · rintro ⟨a, ha, rfl⟩; exact (Set.Finite.mem_toFinset _).1 (Finset.mem_subtype.1 (Finset.mem_coe.1 ha))
    · intro hx
      exact ⟨⟨x, hS0A hx⟩, Finset.mem_coe.2 (Finset.mem_subtype.2 ((Set.Finite.mem_toFinset _).2 hx)), rfl⟩
  choose lf hlf using fun a : c.A => Ideal.Quotient.mk_surjective (I := Ideal.span {c.C.definingEquation F.p}) (c.fch.ι a)
  have hIH : ∀ R' ∈ spec c.A, I R' = spanIn R' ((fun a : c.A => (a : K)) '' (H : Set c.A)) := by
    intro R' hR'; rw [hHS]; exact hIS R' hR'
  obtain ⟨Mp, b, hPow⟩ := MonomialIdealNorm.monomialPowMemSpanLifts Λ K F.p (pullback F.X F.π) V c H lf (fun a _ => hlf a) (fun R' hR' => by
    rw [← hIH R' hR']; exact hIc R' (c.sub hR'))
  have hγ1 : ∀ i ∈ c.C.xs, 1 ≤ γ i := fun i hi => by
    rcases Nat.eq_zero_or_pos (γ i) with h0 | h0
    · have := c.C.α_pos i hi; rw [← hγ i, h0, mul_zero] at this; exact absurd this (by norm_num)
    · exact h0
  have hγ0 : ∀ i ∉ c.C.xs, γ i = 0 := fun i hi => by
    have := c.C.α_zero i hi; rw [← hγ i] at this
    exact (mul_eq_zero.1 this).resolve_left hr.ne'
  have hγα : ∀ i, γ i ≤ c.C.α i := fun i => by
    rw [← hγ i]; exact Nat.le_mul_of_pos_left (γ i) hr
  obtain ⟨d, TT, hd, ⟨e', he⟩, hq⟩ := monomialBallSupPowEqSup Vp hAC c.C (H.image lf) γ Mp hγ1 hγ0 hγα
  choose aT yT hapx using (c.fch.modπ e').1
  refine ⟨c.A, c.chart, hRc, c.sub, d, TT.image (fun s' => ((aT s' : c.A) : K)) ∪
    {(((∏ i, c.xA i ^ c.C.α i) ^ e' : c.A) : K)}, hd, ?_, ?_, ?_⟩
  · intro f hf
    rcases Finset.mem_union.1 hf with hf | hf
    · obtain ⟨s', -, rfl⟩ := Finset.mem_image.1 hf; exact (aT s').2
    · rw [Finset.mem_singleton.1 hf]; exact ((∏ i, c.xA i ^ c.C.α i) ^ e').2
  · intro R' hR' f hf
    rw [c.pi R' hR'] at hf
    obtain ⟨b', rfl⟩ := Submodule.mem_span_singleton.1 hf
    have hAR := MonomialExponents.le_of_mem_spec hR'
    have hxa : (((∏ i, c.xA i ^ c.C.α i : c.A)) : K) ∈ R' := hAR (∏ i, c.xA i ^ c.C.α i : c.A).2
    refine ⟨by change (b' : K) * _ ∈ R'; exact R'.mul_mem b'.2 hxa, e', ?_⟩
    have hmem : (((∏ i, c.xA i ^ c.C.α i : c.A)) : K) ^ e' ∈
        ((TT.image (fun s' => ((aT s' : c.A) : K)) ∪ {(((∏ i, c.xA i ^ c.C.α i) ^ e' : c.A) : K)} : Finset K) : Set K) := by
      rw [Finset.coe_union, Finset.coe_singleton]
      exact Or.inr (by simp only [SubmonoidClass.coe_pow]; rfl)
    rw [smul_pow]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Submodule.subset_span hmem))
  · rintro P hP ⟨R', hR', hcP⟩
    exact BallSupNormPow.ballSupNorm_pow_eq_iSup_seminorm (ChartLiftSupNorm.supNormOnBallEqSupGenerators_of_existsLiftNear Λ hBR) MonomialIdealNorm.untiltIdealNormEqMonomialNorm Vp t F V T I r₀ hsc hAC ⟨W, hWm, hVW⟩ sepV hTm hTpi hr c γ
      hγ H lf (fun a _ => hlf a) hIH Mp b hPow d TT e' he aT yT (fun s' _ => hapx s') (fun j' τ₀ hL hD => hq j' τ₀ hL hD)
      P hP R' hR' hcP

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.SupremumOnChart
