import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.ThickStableCharts
import Desingularization.LogResolution.ThickLocalUniformization.RingAndMonomialsPreservation
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.CenterRingClosure
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ProductCharts
open scoped NNReal
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
universe u

theorem isGaussTuple_of_le_carrier {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {N : ℕ}
    (L : IntermediateField (PrimeField Ω) Ω) (Lk : IntermediateField k Ω) (h : ∀ z, z ∈ Lk → z ∈ L) (a : Fin N → Ω)
    {r : Fin N → ℝ≥0} (hG : IsGaussTuple (normValuation Ω) L.val a r) : IsGaussTuple (normValuation Ω) Lk.val a r := by
  refine ⟨hG.1, fun q d => ?_⟩
  let ψ : Lk →+* L := (Lk.val : Lk →+* Ω).codRestrict L.toSubfield fun z => h _ z.2
  have hq := hG.2 (MvPolynomial.map ψ q) d
  rw [MvPolynomial.coeff_map, MvPolynomial.eval₂_map] at hq
  exact hq

theorem stableChartKeepsFamilyOfThick (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : StableChartKeepsFamilyOfThick k := by
  classical
  intro K _ _ Ω _ _ _ _ _ N η P L a R₀ S p e g C C' hP hL hT hG hc₀ hF hD hCG hRel hg hRep hst
  obtain ⟨hpr, hcp⟩ := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k Desingularization.LogResolution.FFiniteCharPos.pos
  haveI : Fact (ringExpChar k).Prime := ⟨hpr⟩
  haveI : CharP Ω (ringExpChar k) := charP_of_injective_algebraMap (algebraMap k Ω).injective _
  have hk : ∀ c : PrimeField Ω, algebraMap (PrimeField Ω) Ω c ∈ (⊥ : Subfield Ω) := fun c => c.2
  let Lk : IntermediateField k Ω := P.fieldRange
  have hLk : IsImageField P Lk := fun z => AlgHom.mem_fieldRange
  have hGk : IsGaussTuple (normValuation Ω) Lk.val a 1 :=
    isGaussTuple_of_le_carrier L Lk (fun z hz => (hL z).2 (AlgHom.mem_fieldRange.1 hz)) a hG
  have hch := (Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.isNoetherianRing_centerRing_and_small_mem_pow hk (ringExpChar k) C' hT).2
  obtain ⟨D, hDR, -⟩ := Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.existsChartAdjoinGaussUnits (ringExpChar k) hk L C' N a hG.1 fun Q d => by simpa using hG.2 Q d
  have hcs : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.centerSubring (normValuation Ω) (C'.R ⊔ Algebra.adjoin (PrimeField Ω) (Set.range a)) = D.R.toSubring := by
    rw [hDR]
    ext x
    rw [Desingularization.LogResolution.ThickLocalUniformization.henselValues.mem_centerSubring_iff]
    rfl
  have hN : IsNoetherianRing (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.centerSubring (normValuation Ω) (C'.R ⊔ Algebra.adjoin (PrimeField Ω) (Set.range a))) := by
    rw [hcs]
    exact D.isNoetherianRing_centerRing hk
  have hκ : ∀ c ∈ groundField k Ω, c ∈ C'.R := fun c hc => by
    obtain ⟨B, hB, hR⟩ := hCG
    have hcB : c ∈ B := hB.1.1 c hc
    have hc' : c ∈ (C'.R : Set Ω) := by
      rw [hR]; exact ⟨c, hcB, 1, one_mem _, map_one _, (div_one c).symm⟩
    exact hc'
  obtain ⟨hr, hxr⟩ := hRel.2
  refine Desingularization.LogResolution.ThickLocalUniformization.ChevalleyLemma.preservesRingAndMonomialsOfHenselization k η P Lk a R₀ S p e g.toRingEquiv C (PrimeField Ω) (groundField k Ω) C'.R hP hLk hGk hc₀ hF hD hg hRep
    hRel.1 hκ hch hN ?_ fun i => ?_
  · intro z hz
    rw [← hst.1]
    exact hz
  · have hi := hst.2 (Fin.cast hr.symm i)
    rw [hxr] at hi
    simpa using hi

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer
