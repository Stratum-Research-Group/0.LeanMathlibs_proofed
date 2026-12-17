import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartMonomialFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChartExistence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

section
variable {Λ K : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ}
  {t : Fin m → Λ} {φ : Λ →+* Λ} {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

theorem logCoordinatesMonomialUnderDomination_of_frobeniusLiftBase (hB : FrobeniusLiftBase Λ p κ red s t φ) (hM : ModelProperties Λ) : LogCoordinatesMonomialUnderDomination (p := p) F := by
  classical
  intro V W hV hW hWV c c' R R' hRc hR'c hR'W hdom h1 i hi
  obtain ⟨⟨V0, hV0m, hVV0⟩, -, -, -⟩ := id hV
  obtain ⟨⟨W0, hW0m, hWW0⟩, -, -, -⟩ := id hW
  have hRV : R ∈ V := c.sub hRc
  obtain ⟨R0, hR0X, hdom0⟩ : ∃ R0 ∈ F.X, Dominates R R0 := by
    have hR0 := hVV0.1 hRV
    obtain ⟨J, -, hJ⟩ := hV0m
    rw [hJ] at hR0
    obtain ⟨R0, hR0X, -, -, -, -, -, -, hd⟩ := hR0
    exact ⟨R0, hR0X, hd⟩
  obtain ⟨⟨w, hwX, -, hwc⟩, -⟩ := hM.surj hW0m (hWW0.1 hR'W)
  have cen : ∀ R1 : Subalgebra Λ K, Dominates R' R1 → w.IsCentredAt R1 := by
    intro R1 hd
    refine ⟨le_trans hd.1 hwc.1, fun f hf => ⟨(hwc.2 f (hd.1 hf)).1, ?_⟩⟩
    rw [(hwc.2 f (hd.1 hf)).2]
    constructor
    · intro hn hu; exact hn ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
    · intro hn hu; exact (hd.2 ⟨hf, hn⟩).2 hu
  have hdom0' : Dominates R' R0 := ⟨le_trans hdom0.1 hdom.1, fun f hf => hdom.2 (hdom0.2 hf)⟩
  obtain ⟨R₃, -, huniq⟩ := hM.centre (hM.self F).1 hwX
  have uniq : ∀ R1 ∈ F.X, Dominates R' R1 → R1 = R0 := fun R1 hR1 hd =>
    (huniq R1 ⟨hR1, cen R1 hd⟩).trans (huniq R0 ⟨hR0X, cen R0 hdom0'⟩).symm
  set xa : K := ((∏ j, c.xA j ^ c.C.α j : c.A) : K) with hxa
  set xa' : K := ((∏ l, c'.xA l ^ c'.C.α l : c'.A) : K) with hxa'
  have hAR : ∀ a ∈ c.A, a ∈ R' := fun a ha => hdom.1 (by
    obtain ⟨q, -, rfl⟩ := hRc
    exact Algebra.subset_adjoin (Or.inl ha))
  have hpR : pullback F.X F.π R = spanIn R {xa} := c.pi R hRc
  have hpR' : pullback F.X F.π R' = spanIn R' {xa'} := c'.pi R' hR'c
  have hsub : pullback F.X F.π R' ⊆ spanIn R' {xa} := by
    show ((Submodule.span R' {f | ∃ R₀ ∈ F.X, Dominates R' R₀ ∧ f ∈ F.π R₀} : Submodule R' K) : Set K) ⊆
      ((Submodule.span R' {xa} : Submodule R' K) : Set K)
    refine Submodule.span_le.2 ?_
    rintro f ⟨R1, hR1, hd, hf⟩
    rw [uniq R1 hR1 hd] at hf
    have hfR : f ∈ pullback F.X F.π R := Submodule.subset_span ⟨R0, hR0X, hdom0, hf⟩
    rw [hpR] at hfR
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hfR
    rw [← hr]
    have := Submodule.smul_mem (Submodule.span R' {xa}) (⟨(r : K), hdom.1 r.2⟩ : R')
      (Submodule.subset_span (Set.mem_singleton xa))
    exact this
  have hxa'mem : xa' ∈ spanIn R' {xa} := hsub (by rw [hpR']; exact Submodule.subset_span rfl)
  obtain ⟨r', hr'⟩ := Submodule.mem_span_singleton.1 hxa'mem
  have hxa'0 : xa' ≠ 0 := by
    obtain ⟨invariantChart, hA0, -, hR0A, hA0X⟩ := F.inv R0 hR0X
    obtain ⟨S0, -, -, ⟨f, hfS, hf0⟩, hS0⟩ := F.idl invariantChart hA0 hA0X
    have hfπ : f ∈ F.π R0 := by rw [hS0 R0 hR0A]; exact Submodule.subset_span hfS
    have hfp : f ∈ pullback F.X F.π R' := Submodule.subset_span ⟨R0, hR0X, hdom0', hfπ⟩
    rw [hpR'] at hfp
    obtain ⟨s0, hs0⟩ := Submodule.mem_span_singleton.1 hfp
    intro h0
    apply hf0
    rw [← hs0, show s0 • xa' = (s0 : K) * xa' from rfl, h0, mul_zero]
  have hαi : c.C.α i ≠ 0 := Nat.one_le_iff_ne_zero.1 (c.C.α_pos i hi)
  obtain ⟨w0, hw0⟩ : c.xA i ∣ ∏ j, c.xA j ^ c.C.α j :=
    (dvd_pow_self _ hαi).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have hxq : xa' = ((c.xA i : c.A) : K) * ((r' : K) * ((w0 : c.A) : K)) := by
    rw [← hr', show r' • xa = (r' : K) * xa from rfl, hxa, hw0, MulMemClass.coe_mul]; ring
  have hqR : (r' : K) * ((w0 : c.A) : K) ∈ R' := R'.mul_mem r'.2 (hAR _ w0.2)
  refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.monomialEqProdChartCoordMulUnit Λ p κ red s t φ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints.logCoordIsUnitOrPrime Λ) hB K _ W c' R' hR'c h1 _
    ⟨hAR _ (c.xA i).2, fun h0 => hxa'0 (by rw [hxq, h0, zero_mul]), fun f hf => ?_⟩
  have hf' : f ∈ spanIn R' {xa'} := hpR' ▸ hf
  obtain ⟨g, rfl⟩ := Submodule.mem_span_singleton.1 hf'
  have e1 : g • xa' = ((g : K) * ((r' : K) * ((w0 : c.A) : K))) * ((c.xA i : c.A) : K) := by
    rw [show g • xa' = (g : K) * xa' from rfl, hxq]; ring
  refine ⟨by rw [e1]; exact R'.mul_mem (R'.mul_mem g.2 hqR) (hAR _ (c.xA i).2), 1, ?_⟩
  rw [pow_one, e1]
  exact Submodule.mem_span_singleton.2 ⟨⟨_, R'.mul_mem g.2 hqR⟩, rfl⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
