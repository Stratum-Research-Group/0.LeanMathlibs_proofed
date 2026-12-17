import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DominatingCenters
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.GaussNormRoots Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K Kh : Type u} [CommRing Λ] [Field K] [Field Kh] [Algebra Λ K] [Algebra Λ Kh] [Algebra K Kh]
  [IsScalarTower Λ K Kh] [FaithfulSMul Λ K] [FaithfulSMul Λ Kh] {mm : ℕ} {tt : Fin mm → Λ}

theorem one_notMem_pullToExtension (hVar : VarietyProperties Λ) (hId : IdealSheafProperties Λ) (hPt : ValuativePointProperties Λ) {V : PerfectCompleteValuation p O} {jj : ℕ}
    (F : EquivariantBoundaryVariety Λ K jj) {P : UntiltPoint V Λ K tt} {Ph : UntiltPoint V Λ Kh tt} (hq : IsImageUntiltPoint P Ph) {w : LocalSeminorm Λ K} {wh : LocalSeminorm Λ Kh}
    (hPw : P.LiesOver w) (hPhw : Ph.LiesOver wh) {R : Subalgebra Λ K} (hRX : R ∈ F.X) (hRz : (1 : K) ∉ pullback F.X F.π R)
    (hc : w.IsCentredAt R) {R'' : Subalgebra Λ Kh} (hc'' : wh.IsCentredAt R'') :
    (1 : Kh) ∉ pullToExtension F.X (pullback F.X F.π) R'' := by
  have hXX : IsOpenSubspace F.X F.X := ⟨subset_rfl, fun R hR => hVar.pt F.var hR⟩
  intro h1
  have key : ∀ y (hy : y ∈ Submodule.span R'' ((algebraMap K Kh) ''
      {f | ∃ R₁ ∈ F.X, Dominates (comapBase R'') R₁ ∧ f ∈ pullback F.X F.π R₁})), y ∈ R'' ∧ wh.v y < 1 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, ⟨R₁, hR₁, hd, hf⟩, rfl⟩ := hx
      have he := eq_of_isCentredAt_of_dominates hPt F.var hq hPw hPhw hRX hR₁ hc hc'' hd
      subst he
      rw [hId.pull_self F.var F.idl hRX] at hf hRz
      have hfR : f ∈ R₁ := (hId.at_pt hXX F.idl hRX).1 hf
      have hnu : ¬ IsUnitIn R₁ f := by
        intro hu
        apply hRz
        rw [← (hId.at_pt hXX F.idl hRX).2.1]
        have : (1 : K) = (⟨f⁻¹, hu.2.2⟩ : R₁) • f := by
          rw [Subalgebra.smul_def]; exact (inv_mul_cancel₀ hu.2.1).symm
        rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span hf)
      refine ⟨hd.1 hfR, ?_⟩
      rw [hPhw.2, seminorm_algebraMap_of_isImageUntiltPoint hq, ← hPw.2]
      exact (hc.2 f hfR).2.mpr hnu
    | zero => exact ⟨R''.zero_mem, by rw [toFun_zero]; norm_num⟩
    | add x y _ _ hx hy =>
      refine ⟨R''.add_mem hx.1 hy.1, ?_⟩
      exact lt_of_le_of_lt (wh.add x (hc''.1 hx.1) y (hc''.1 hy.1)) (max_lt hx.2 hy.2)
    | smul r x _ hx =>
      refine ⟨by rw [Subalgebra.smul_def]; exact R''.mul_mem r.2 hx.1, ?_⟩
      rw [Subalgebra.smul_def, smul_eq_mul, wh.mul _ (hc''.1 r.2) _ (hc''.1 hx.1)]
      calc wh.v r * wh.v x ≤ 1 * wh.v x := by
            gcongr
            · exact wh.nonneg _
            · exact (hc''.2 r r.2).1
        _ < 1 := by rw [one_mul]; exact hx.2
  have := (key 1 h1).2
  rw [wh.one] at this
  exact lt_irrefl _ this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
