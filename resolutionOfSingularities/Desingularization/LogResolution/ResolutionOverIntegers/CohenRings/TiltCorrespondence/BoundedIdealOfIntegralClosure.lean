import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.RestrictToBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.HomogeneousIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DescendedNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct (preimageSpace)
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K Kh : Type u} [CommRing Λ] [Field K] [Field Kh] [Algebra Λ K] [Algebra Λ Kh] [Algebra K Kh]
  [IsScalarTower Λ K Kh] [FaithfulSMul Λ K] [FaithfulSMul Λ Kh] {mm : ℕ} {tt : Fin mm → Λ}

theorem descendedNorm_eq_idealNorm {V : PerfectCompleteValuation p O} {jj jj' : ℕ} {F : EquivariantBoundaryVariety Λ K jj} {Fh : EquivariantBoundaryVariety Λ Kh jj'} {O' : PointSpace Λ K}
    {J : IdealSheaf Λ Kh} (hLF : HasLocalMaxForm V tt F Fh O' J) {w : LocalSeminorm Λ K} (hw : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F O') {P : UntiltPoint V Λ K tt}
    {Ph : UntiltPoint V Λ Kh tt} {wh : LocalSeminorm Λ Kh} (hq : IsImageUntiltPoint P Ph) (hPw : P.LiesOver w) (hPhw : Ph.LiesOver wh)
    (hwh : wh ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube Fh (preimageSpace Fh.X O')) : descendedNorm V tt Fh O' J w = idealNorm Fh.X J wh := by
  obtain ⟨hwX, hwπ, R, ⟨hRO, hRz⟩, hRc⟩ := hw
  obtain ⟨A, -, hRA, -, T, -, -, hv⟩ := hLF R hRO hRz
  have hwA : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F (spec A) := ⟨hwX, hwπ, R, ⟨hRA, hRz⟩, hRc⟩
  have hmem : idealNorm Fh.X J wh ∈ liftIdealNorms V tt Fh O' J w := ⟨P, Ph, wh, hq, hPw, hPhw, hwh, rfl⟩
  unfold descendedNorm
  rw [(hv w hwA).2] at hmem ⊢
  rw [csSup_singleton]; exact hmem.symm

theorem exists_lift_mem_boundaryTube {V : PerfectCompleteValuation p O} {jj jj' : ℕ} {F : EquivariantBoundaryVariety Λ K jj} {Fh : EquivariantBoundaryVariety Λ Kh jj'} {O' : PointSpace Λ K}
    {J : IdealSheaf Λ Kh} (hLF : HasLocalMaxForm V tt F Fh O' J) {w : LocalSeminorm Λ K} (hw : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F O') :
    ∃ (P : UntiltPoint V Λ K tt) (Ph : UntiltPoint V Λ Kh tt) (wh : LocalSeminorm Λ Kh), IsImageUntiltPoint P Ph ∧ P.LiesOver w ∧ Ph.LiesOver wh ∧
      wh ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube Fh (preimageSpace Fh.X O') := by
  obtain ⟨hwX, hwπ, R, ⟨hRO, hRz⟩, hRc⟩ := hw
  obtain ⟨A, -, hRA, -, T, -, -, hv⟩ := hLF R hRO hRz
  have hwA : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F (spec A) := ⟨hwX, hwπ, R, ⟨hRA, hRz⟩, hRc⟩
  have hc : (⨆ f ∈ T, w.v f) ∈ liftIdealNorms V tt Fh O' J w := by rw [(hv w hwA).2]; rfl
  obtain ⟨P, Ph, wh, hq, hPw, hPhw, hwh, -⟩ := hc
  exact ⟨P, Ph, wh, hq, hPw, hPhw, hwh⟩

theorem mem_boundedIdeal_of_mem_idealIntegralClosure (hB : ChartAxioms Λ) (hVar : VarietyProperties Λ) (hId : IdealSheafProperties Λ) (hI : IntegralClosureProperties Λ) (hPt : ValuativePointProperties Λ) {V : PerfectCompleteValuation p O}
    {jj jj' : ℕ} (F : EquivariantBoundaryVariety Λ K jj) (Fh : EquivariantBoundaryVariety Λ Kh jj') (O' : PointSpace Λ K) (J : IdealSheaf Λ Kh) (hO : IsOpenSubspace O' F.X)
    (hLF : HasLocalMaxForm V tt F Fh O' J) (hJ : IsCoherentIdeal (preimageSpace Fh.X O') J)
    (hpreOO : IsOpenSubspace (preimageSpace Fh.X O') (preimageSpace Fh.X O')) {A : Subalgebra Λ K} (hAO : spec A ⊆ O') {x : K}
    (hxA : x ∈ A) (hcond : ∀ R' ∈ Fh.X, mapToExtensionField (K' := Kh) A ≤ R' → algebraMap K Kh x ∈ idealIntegralClosure R' (J R')) :
    ∀ R ∈ spec A, x ∈ boundedIdeal F O' (descendedNorm V tt Fh O' J) 1 R := by
  intro R hR
  have hAR : A ≤ R := ((hB.spec_iff (A := A) (R := R)).mp hR).2.1
  refine ⟨hAR hxA, fun w hw hc => ?_⟩
  obtain ⟨P, Ph, wh, hq, hPw, hPhw, hwh⟩ := exists_lift_mem_boundaryTube hLF hw
  rw [pow_one, descendedNorm_eq_idealNorm hLF hw hq hPw hPhw hwh]
  have hwh' := hwh
  obtain ⟨-, -, R'', ⟨⟨hR''X, R₁, hR₁O, hd₁⟩, -⟩, hc''⟩ := hwh'
  have hR₁ : R₁ = R := eq_of_isCentredAt_of_dominates hPt F.var hq hPw hPhw (hO.1 (hAO hR)) (hO.1 hR₁O) hc hc'' hd₁
  subst hR₁
  have hup : mapToExtensionField (K' := Kh) A ≤ R'' := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.mp hy
    exact hd₁.1 (hAR ha)
  have hicl := hcond R'' hR''X hup
  have hR''pre : R'' ∈ preimageSpace Fh.X O' := ⟨hR''X, R₁, hR₁O, hd₁⟩
  obtain ⟨hJR, -, T, hTfin, ⟨t0, ht0, -⟩, hJT⟩ := hId.at_pt hpreOO hJ hR''pre
  have hTR : T ⊆ R'' := fun y hy => hJR (by rw [hJT]; exact Submodule.subset_span hy)
  obtain ⟨⟨g0, -, hg0⟩, hle⟩ := hPt.norm Fh.var hR''X hc'' hTfin ⟨t0, ht0⟩ hTR hJT
  have hxR'' : algebraMap K Kh x ∈ R'' := hd₁.1 (hAR hxA)
  have := hI.norm hc'' (fun y hy => hc''.1 (hJR hy)) (hc''.1 hxR'') hicl (by rw [hg0]; exact wh.nonneg _) hle
  rw [hPhw.2, seminorm_algebraMap_of_isImageUntiltPoint hq, ← hPw.2] at this
  exact this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
