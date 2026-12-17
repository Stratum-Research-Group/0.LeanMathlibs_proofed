import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ZariskiChartsOfWindows
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.InvertibleBoundaryChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {j : ℕ}

theorem pow_mem_piece (G : TorusGrading Λ K j) {x : K} {l : Fin j → ℤ} (hx : x ∈ G.pc l) (n : ℕ) : x ^ n ∈ G.pc (n • l) := by
  induction n with
  | zero =>
    rw [pow_zero, zero_smul]
    exact G.one
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact G.mul _ _ _ _ ih hx

theorem prod_pow_mem_piece (G : TorusGrading Λ K j) {ι : Type*} (s : Finset ι) (x : ι → K) (a : ι → ℕ) (w : ι → Fin j → ℤ)
    (h : ∀ i ∈ s, a i ≠ 0 → x i ∈ G.pc (w i)) : ∏ i ∈ s, x i ^ a i ∈ G.pc (∑ i ∈ s, a i • w i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using G.one
  · intro i s hi ih h
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    refine G.mul _ _ _ _ ?_ (ih fun i' hi' => h i' (Finset.mem_insert_of_mem hi'))
    by_cases ha : a i = 0
    · rw [ha, pow_zero, zero_smul]
      exact G.one
    · exact pow_mem_piece G (h i (Finset.mem_insert_self i s) ha) _
end

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem exists_gradedZariskiChart_of_mem (hB : FrobeniusLiftBase Λ p κ red s t φ) (hFN : FiniteNormalization Λ) (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsGradedStrictChartWithDimension Λ)
    {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {eqv : PointSpace Λ K → Prop}
    {V : PointSpace Λ K} {T : IdealSheaf Λ K} {r₀ : ℕ} (hFp : F.p = p) (hsc : BoundaryContainsParameters F t) (hW : WindowHypotheses (p := p) F eqv V T r₀)
    {R : Subalgebra Λ K} (hR : R ∈ V) (h1 : (1 : K) ∉ pullback F.X F.π R) :
    ∃ c : ZariskiChart p (pullback F.X F.π) V, R ∈ spec c.A ∧ F.G.IsHomogeneous c.A ∧
      ∃ 𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) c.C j, (∀ i ∈ c.C.xs, ((c.xA i : c.A) : K) ∈ F.G.pc (𝒢.wt i)) ∧
        (∀ (l : Fin j → ℤ) (a : c.A), (a : K) ∈ F.G.pc l → ∃ s ∈ 𝒢.𝒜 l, Ideal.Quotient.mk _ s = c.fch.ι a) := by
  obtain ⟨F', hX, hπ, hG, hM⟩ := exists_invertibleBoundaryVariety_of_windowHypotheses hB hFN F hFp hsc hW ⟨R, hR⟩
  have hVW := hW.1.choose_spec.2
  have hps : ∀ R' ∈ V, pullback F'.X F'.π R' = pullback F.X F.π R' := by
    intro R' hR'
    have h := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB).pull_self F'.var F'.idl (show R' ∈ F'.toEquivariantBoundaryVariety.X from hX ▸ hR')
    rw [h]
    change F'.π R' = pullback F.X F.π R'
    rw [hπ]
  have hinv : F'.G.IsCoveredByHomogeneousCharts V := by
    have h := hW.2.2.1
    change F'.toEquivariantBoundaryVariety.G.IsCoveredByHomogeneousCharts V
    rw [hG]
    exact h
  obtain ⟨c₀, hc₀, hinv₀, -, 𝒢, hwt, hlift, -⟩ := hZ p κ red e m s t φ hB K j F' V V R hM ⟨subset_rfl, hVW.2⟩ hinv hR
    (isStrictNormalCrossingsAt_congr (hps R hR).symm (hW.2.1 R hR)) (by rw [hps R hR]; exact h1)
  let c : ZariskiChart p (pullback F.X F.π) V :=
    { c₀ with pi := fun R' hR' => by rw [← hps R' (c₀.sub hR')]; exact c₀.pi R' hR' }
  have hG' : F'.toEquivariantBoundaryVariety.G = F.G := hG
  rw [hG'] at hinv₀ hwt hlift
  exact ⟨c, hc₀, hinv₀, 𝒢, hwt, hlift⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.InvertibleBoundaryChart
