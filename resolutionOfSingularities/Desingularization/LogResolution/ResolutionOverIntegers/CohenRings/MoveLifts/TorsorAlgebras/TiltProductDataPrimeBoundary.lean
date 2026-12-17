import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.PrimeHomogeneousTiltProductData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltProductDataExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedDoubleChart
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (IsBoundaryConnected)

theorem exists_tiltProductData_boundaryComponentsPrime {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red s t φ) (h7 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltWithProductStructure Vp Λ hB)
    (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (jj : ℕ) (F : EquivariantBoundaryVariety Λ K jj) (hp : F.p = p)
    (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F t) (qp : Nonempty (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuasiProjectiveSections F))
    (hsnc : ∀ R ∈ F.X, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) (hb : ∃ R ∈ F.X, (1 : K) ∉ pullback F.X F.π R) (hc : IsBoundaryConnected F) :
    ∃ TD : TiltProductData Vp Λ kb red K t jj F, BoundaryComponentsPrime TD ∧ HasHomogeneousChartPairs TD := by
  obtain ⟨Kh, fKh, aKh, faKh, Kb, fKb, aKb, -, ι, algKKh, tower, r, α, T, AA, AAb, X, Xb, eκ, hcl⟩ :=
    h7 K jj F hp hsc qp hsnc hb hc
  have hpr := hcl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhom := hcl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨⟨Kh, fKh, aKh, faKh, Kb, fKb, aKb, ι, algKKh, tower, r, α, T, AA, AAb, X, Xb, eκ, hcl⟩, ?_, ?_⟩
  · intro i a b ha hb'
    have ea : a = X i := Subtype.ext ha
    have eb : b = Xb i := Subtype.ext hb'
    subst ea eb
    exact hpr i
  · intro R hR h1 R₀ hR₀ h2 h3 zc hzc hR0 O' hO' hinv' hRO
    obtain ⟨D, hD, hRD, hsub, htie, hpc⟩ := hhom R hR h1 R₀ hR₀ h2 h3 zc hzc hR0 O' hO' hinv' hRO
    exact ⟨D, hD, hRD, hsub, hpc, htie.1, htie.2.2.1, htie⟩

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.BoundaryParameters Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.Domination in
theorem tiltProductDataExists_of_existsTiltWithProductStructure {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ExistsTiltProductDataPrimeHomogeneous Vp Λ kb := by
  intro hFO hQP red mt t e s φ hB hBoundaryDescent KV _ _ _ j F eqv V Tv r₀ hp hsc hwin hconn
  obtain ⟨⟨W, hW, hVW⟩, hsnc, hinv, -, ⟨qp⟩, -⟩ := hwin
  have hW' := hW
  obtain ⟨J, hJ, rfl⟩ := hW
  have hne : V.Nonempty := by
    obtain ⟨R, hR, -⟩ := hconn.1
    exact ⟨R, hR⟩
  obtain ⟨FV, hX, hG, hπ, hpV⟩ := hFO KV j F _ V ⟨J, hJ, rfl⟩ hVW hne hinv
  have qpV : Nonempty (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuasiProjectiveSections FV) :=
    hQP KV j F J V FV ⟨qp⟩ hJ hVW hne hinv hX hG (fun R _ => by rw [hπ])
  have key : ∀ R ∈ FV.X, pullback FV.X FV.π R = pullback F.X F.π R := by
    intro R hR
    rw [hπ, hX]
    exact pullback_pullback_of_mem F.X V F.π (hX ▸ hR)
  have hsncV : ∀ R ∈ FV.X, IsStrictNormalCrossingsPrincipal (pullback FV.X FV.π) R := fun R hR =>
    isStrictNormalCrossingsPrincipal_congr (key R hR).symm (hsnc R (hX ▸ hR))
  have hb : ∃ R ∈ FV.X, (1 : KV) ∉ pullback FV.X FV.π R := by
    obtain ⟨R, hR, h1⟩ := hconn.1
    have hR' : R ∈ FV.X := hX ▸ hR
    exact ⟨R, hR', by rwa [key R hR']⟩
  exact ⟨FV, hX, hG, hπ, hpV, exists_tiltProductData_boundaryComponentsPrime Vp Λ kb hB hBoundaryDescent KV j FV (hpV.trans hp)
    (boundaryContainsParameters_of_isOpenSubspace F t hsc _ V hW' hVW FV hX hπ) qpV hsncV hb (isBoundaryConnected_of_isBoundaryNonemptyConnected F V FV hX hπ hconn)⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
