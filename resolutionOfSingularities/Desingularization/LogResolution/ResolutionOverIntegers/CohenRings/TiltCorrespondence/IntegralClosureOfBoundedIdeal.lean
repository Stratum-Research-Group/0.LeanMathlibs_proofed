import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.BoundedIdealOfIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DescendedNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.RestrictUntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DescendedNormEqIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.LaurentChartGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryIdealNonUnits
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct (preimageSpace withResidueChar exists_dominates_and_mem_preimageSpace mem_comapBase not_isUnitIn_of_mem_boundaryIdeal)
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K Kh : Type u} [CommRing Λ] [Field K] [Field Kh] [Algebra Λ K] [Algebra Λ Kh] [Algebra K Kh]
  [IsScalarTower Λ K Kh] [FaithfulSMul Λ K] [FaithfulSMul Λ Kh] {mm : ℕ} {tt : Fin mm → Λ}

theorem mem_idealIntegralClosure_of_mem_boundedIdeal (hB : ChartAxioms Λ) (hVar : VarietyProperties Λ) (hId : IdealSheafProperties Λ) (hI : IntegralClosureProperties Λ) (hV : ValuativeCriterion Λ) (hPt : ValuativePointProperties Λ)
    (hTo : UntiltPointHasSeminorm Λ tt) {κ : Type u} [Field κ] [CharP κ p] (hOf : SeminormPointLiftsToUntiltPoint Λ tt κ p) {V : PerfectCompleteValuation p O} (hC : UntiltFieldIsValued V)
    (hAC : MonicPolynomialsHaveRoots V) (hF1 : BoundedSeminormsArePullbacks V κ)
    {jj jj' : ℕ} (F : EquivariantBoundaryVariety Λ K jj) (Fh : EquivariantBoundaryVariety Λ Kh jj') (O' : PointSpace Λ K) (J : IdealSheaf Λ Kh) (hFp : F.p = p) (hsc : BoundaryContainsParameters F tt)
    (hO : IsOpenSubspace O' F.X) (hOnto : IsSurjectiveOnLocalRings F.X Fh.X)
    (hπ : ∀ R' ∈ Fh.X, pullback Fh.X Fh.π R' = pullToExtension F.X (pullback F.X F.π) R') (hLF : HasLocalMaxForm V tt F Fh O' J)
    (hJ : IsCoherentIdeal (preimageSpace Fh.X O') J) (hJcos : IsCosupportedIn (preimageSpace Fh.X O') J (pullback Fh.X Fh.π))
    (hpreOO : IsOpenSubspace (preimageSpace Fh.X O') (preimageSpace Fh.X O')) {A : Subalgebra Λ K} (hAO : spec A ⊆ O') {x : K}
    (hxA : x ∈ A) (hsec : ∀ R ∈ spec A, x ∈ boundedIdeal F O' (descendedNorm V tt Fh O' J) 1 R) :
    ∀ R' ∈ Fh.X, mapToExtensionField (K' := Kh) A ≤ R' → algebraMap K Kh x ∈ idealIntegralClosure R' (J R') := by
  intro R' hR'X hup
  obtain ⟨R₁, hR₁A, hd₁, hR'pre⟩ := exists_dominates_and_mem_preimageSpace hB hVar Fh.var hAO hR'X hup
  have hR₁X : R₁ ∈ F.X := hO.1 (hAO hR₁A)
  have hxR' : algebraMap K Kh x ∈ R' := hup (Subalgebra.mem_map.mpr ⟨x, hxA, rfl⟩)
  obtain ⟨hJR, hJspan, T, hTfin, ⟨g0, hg0T, hg00⟩, hJT⟩ := hId.at_pt hpreOO hJ hR'pre
  have hTR : T ⊆ R' := fun y hy => hJR (by rw [hJT]; exact Submodule.subset_span hy)
  obtain ⟨A', hA', hR'A', -⟩ := hVar.pt Fh.var hR'X
  have hpt : IsChartPoint R' := ⟨A', hA', hR'A'⟩
  by_cases hz : (1 : Kh) ∈ pullback Fh.X Fh.π R'
  · obtain ⟨-, n, hn⟩ := hJcos R' hR'pre hz
    rw [one_pow, hJspan] at hn
    have hxJ : algebraMap K Kh x ∈ J R' := by
      rw [← hJspan]
      have : algebraMap K Kh x = (⟨algebraMap K Kh x, hxR'⟩ : R') • (1 : Kh) := by
        rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span hn)
    exact hI.span.2.2.1 (Submodule.subset_span hxJ)
  · rw [hJT, hI.span.2.1, hV.test hpt hTfin ⟨g0, hg0T, hg00⟩]
    intro w' hw'top hw'c
    have hpπR : ∀ R ∈ Fh.X, ((F.p : ℕ) : Kh) ∈ Fh.π R := by
      intro R hR
      obtain ⟨R₂, hR₂X, hd₂⟩ := hOnto.1 R hR
      rw [← hId.pull_self Fh.var Fh.idl hR, hπ R hR]
      apply Submodule.subset_span
      refine ⟨(F.p : K), ⟨R₂, hR₂X, hd₂, ?_⟩, map_natCast _ _⟩
      rw [hId.pull_self F.var F.idl hR₂X]; exact F.pπ R₂ hR₂X
    have hwp : w'.v (p : Kh) < 1 := by
      have hpπ' : (p : Kh) ∈ Fh.π R' := by rw [← hFp]; exact hpπR R' hR'X
      exact (hw'c.2 _ (natCast_mem R' p)).2.mpr (not_isUnitIn_of_mem_boundaryIdeal hVar hId Fh hR'X hz hpπ')
    have htπR : ∀ R ∈ Fh.X, ∀ i, algebraMap Λ Kh (tt i) ∈ Fh.π R := by
      intro R hR i
      obtain ⟨R₂, hR₂X, hd₂⟩ := hOnto.1 R hR
      rw [← hId.pull_self Fh.var Fh.idl hR, hπ R hR]
      apply Submodule.subset_span
      refine ⟨algebraMap Λ K (tt i), ⟨R₂, hR₂X, hd₂, ?_⟩, (IsScalarTower.algebraMap_apply Λ K Kh (tt i)).symm⟩
      rw [hId.pull_self F.var F.idl hR₂X]; exact hsc R₂ hR₂X i
    have hwt : ∀ i, w'.v (algebraMap Λ Kh (tt i)) < 1 := fun i =>
      (hw'c.2 _ (R'.algebraMap_mem (tt i))).2.mpr (not_isUnitIn_of_mem_boundaryIdeal hVar hId Fh hR'X hz (htπR R' hR'X i))
    obtain ⟨Ph', hPh'⟩ := hOf Kh O V hAC hF1 jj' (withResidueChar Fh F.p F.p_prime F.p_nonunit hpπR) hFp w'
      ⟨by rw [hw'top]; exact hVar.top Fh.var, by rw [hw'top]; exact one_mem_boundaryIdeal_top hVar Fh, R', hR'X, hw'c⟩ hwp hwt
    obtain ⟨w₀, hw₀⟩ := hTo K p O V hC (restrictToBase (K := K) Ph')
    have hq₀ := isImageUntiltPoint_restrictToBase (K := K) Ph'
    have hc₀ : w₀.IsCentredAt R₁ := isCentredAt_of_dominates_comapBase hq₀ hw₀ hPh' hw'c hd₁
    have hw₀R : w₀.R = ⊤ := by
      rw [hw₀.1]
      show comapBase Ph'.R = ⊤
      rw [← hPh'.1, hw'top]
      ext y; simp [mem_comapBase]
    have hR₁z : (1 : K) ∉ pullback F.X F.π R₁ := by
      intro h1; apply hz
      rw [hπ R' hR'X]; exact Submodule.subset_span ⟨1, ⟨R₁, hR₁X, hd₁, h1⟩, map_one _⟩
    have hw₀t : w₀ ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F O' := ⟨by rw [hw₀R]; exact hVar.top F.var,
      by rw [hw₀R]; exact one_mem_boundaryIdeal_top hVar F, R₁, ⟨hAO hR₁A, hR₁z⟩, hc₀⟩
    have hw't : w' ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube Fh (preimageSpace Fh.X O') := ⟨by rw [hw'top]; exact hVar.top Fh.var,
      by rw [hw'top]; exact one_mem_boundaryIdeal_top hVar Fh, R', ⟨hR'pre, hz⟩, hw'c⟩
    have hG := descendedNorm_eq_idealNorm hLF hw₀t hq₀ hw₀ hPh' hw't
    have hxJ := (hsec R₁ hR₁A).2 w₀ hw₀t hc₀
    rw [pow_one, hG] at hxJ
    obtain ⟨⟨g, hgT, hg⟩, -⟩ := hPt.norm Fh.var hR'X hw'c hTfin ⟨g0, hg0T⟩ hTR hJT
    refine ⟨g, hgT, ?_⟩
    rw [← hg, hPh'.2, seminorm_algebraMap_of_isImageUntiltPoint hq₀, ← hw₀.2]; exact hxJ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
