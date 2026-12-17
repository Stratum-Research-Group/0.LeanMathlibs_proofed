import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.IntegralClosureOfBoundedIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DescendedNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousComponentIntegralClosure
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct (preimageSpace homogeneous_component_mem_idealIntegralClosure)
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K Kh : Type u} [CommRing Λ] [Field K] [Field Kh] [Algebra Λ K] [Algebra Λ Kh] [Algebra K Kh]
  [IsScalarTower Λ K Kh] [FaithfulSMul Λ K] [FaithfulSMul Λ Kh] {mm : ℕ} {tt : Fin mm → Λ}

theorem isHomogeneousIdeal_boundedIdeal (hB : ChartAxioms Λ) (hVar : VarietyProperties Λ) (hId : IdealSheafProperties Λ) (hI : IntegralClosureProperties Λ) (hV : ValuativeCriterion Λ) (hPt : ValuativePointProperties Λ)
    (hGr : GradingProperties Λ) (hIclInv : IntegralClosureInvariant Λ) (hTo : UntiltPointHasSeminorm Λ tt) {κ : Type u} [Field κ] [CharP κ p] (hOf : SeminormPointLiftsToUntiltPoint Λ tt κ p)
    {V : PerfectCompleteValuation p O} (hC : UntiltFieldIsValued V) (hAC : MonicPolynomialsHaveRoots V) (hF1 : BoundedSeminormsArePullbacks V κ) {jj jj' : ℕ} (F : EquivariantBoundaryVariety Λ K jj) (Fh : EquivariantBoundaryVariety Λ Kh jj')
    (O' : PointSpace Λ K) (J : IdealSheaf Λ Kh) (φ : (Fin jj → ℤ) →+ (Fin jj' → ℤ)) (hφ : Function.Injective φ)
    (hlink : ∀ (l : Fin jj → ℤ) (x : K), x ∈ F.G.pc l → algebraMap K Kh x ∈ Fh.G.pc (φ l))
    (hFp : F.p = p) (hsc : BoundaryContainsParameters F tt) (hO : IsOpenSubspace O' F.X) (hOnto : IsSurjectiveOnLocalRings F.X Fh.X)
    (hπ : ∀ R' ∈ Fh.X, pullback Fh.X Fh.π R' = pullToExtension F.X (pullback F.X F.π) R') (hLF : HasLocalMaxForm V tt F Fh O' J)
    (hJ : IsCoherentIdeal (preimageSpace Fh.X O') J) (hJinv : Fh.G.IsHomogeneousIdeal (preimageSpace Fh.X O') J)
    (hJcos : IsCosupportedIn (preimageSpace Fh.X O') J (pullback Fh.X Fh.π)) (hpreOO : IsOpenSubspace (preimageSpace Fh.X O') (preimageSpace Fh.X O'))
    (hIdl0 : IsCoherentIdeal O' (boundedIdeal F O' (descendedNorm V tt Fh O' J) 1)) : F.G.IsHomogeneousIdeal O' (boundedIdeal F O' (descendedNorm V tt Fh O' J) 1) := by
  intro A hA hAinv hAO
  obtain ⟨S₀, -, hS₀A, -, hS₀⟩ := hIdl0 A hA hAO
  obtain ⟨-, hgen⟩ := hId.sec_gen (A := A) (J := boundedIdeal F O' (descendedNorm V tt Fh O' J) 1) ⟨hS₀A, hS₀⟩
  refine ⟨{f | f ∈ sections A (boundedIdeal F O' (descendedNorm V tt Fh O' J) 1) ∧ IsHomogeneous F.G f}, fun f hf => hf.1.1, fun f hf => hf.2,
    fun R hR => ?_⟩
  have hAR : A ≤ R := ((hB.spec_iff (A := A) (R := R)).mp hR).2.1
  have hsecSH : sections A (boundedIdeal F O' (descendedNorm V tt Fh O' J) 1) ⊆
      spanIn A {f | f ∈ sections A (boundedIdeal F O' (descendedNorm V tt Fh O' J) 1) ∧ IsHomogeneous F.G f} := by
    intro f hf
    obtain ⟨s, c, hc, hfc⟩ := hGr.decomp hAinv hf.1
    have hcond := mem_idealIntegralClosure_of_mem_boundedIdeal hB hVar hId hI hV hPt hTo hOf hC hAC hF1 F Fh O' J hFp hsc hO hOnto hπ hLF hJ hJcos
      hpreOO hAO hf.1 hf.2
    have hcomps := homogeneous_component_mem_idealIntegralClosure hB hVar hGr hIclInv F Fh O' J hJ hJinv φ hφ hlink hA hAinv hAO s c hc hfc hcond
    rw [hfc]
    apply Submodule.sum_mem
    intro l hl
    apply Submodule.subset_span
    exact ⟨⟨(hc l).2, mem_boundedIdeal_of_mem_idealIntegralClosure hB hVar hId hI hPt F Fh O' J hO hLF hJ hpreOO hAO (hc l).2 (hcomps l hl)⟩,
      ⟨l, (hc l).1⟩⟩
  rw [hgen.2 R hR]
  apply le_antisymm (α := Set K)
  · calc spanIn R (sections A (boundedIdeal F O' (descendedNorm V tt Fh O' J) 1))
        ⊆ spanIn R (spanIn A {f | f ∈ sections A (boundedIdeal F O' (descendedNorm V tt Fh O' J) 1) ∧ IsHomogeneous F.G f}) :=
          Submodule.span_mono hsecSH
      _ = spanIn R {f | f ∈ sections A (boundedIdeal F O' (descendedNorm V tt Fh O' J) 1) ∧ IsHomogeneous F.G f} := spanIn_spanIn_of_le hAR _
  · exact Submodule.span_mono (fun f hf => hf.1)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
