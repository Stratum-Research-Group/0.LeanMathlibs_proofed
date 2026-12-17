import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.PullToExtension
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DescendedNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfCoords
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.AwayFiniteGeneration
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.LaurentChartGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.WittClassAbsoluteValue
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.GaussNormRoots Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct (preimageSpace adjoinCoords le_away mem_comapBase untiltFieldAbsoluteValue isNonarchimedean_untiltFieldAbsoluteValue mvPolynomialEvalCoords mvPolynomialEvalCoords_mem_adjoinCoords exists_mvPolynomialEvalCoords_eq_of_mem)
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K Kh : Type u} [CommRing Λ] [Field K] [Field Kh] [Algebra Λ K] [Algebra Λ Kh] [Algebra K Kh]
  [IsScalarTower Λ K Kh] [FaithfulSMul Λ K] [FaithfulSMul Λ Kh] {mm : ℕ} {tt : Fin mm → Λ}

theorem mem_boundaryTube_of_liesOver_liftedUntiltPoint (hB : ChartAxioms Λ) (hVar : VarietyProperties Λ) (hId : IdealSheafProperties Λ) (hPt : ValuativePointProperties Λ) {V : PerfectCompleteValuation p O} (hC : UntiltFieldIsValued V)
    {jj jj' : ℕ} (F : EquivariantBoundaryVariety Λ K jj) (Fh : EquivariantBoundaryVariety Λ Kh jj') (O' : PointSpace Λ K) (hO'X : O' ⊆ F.X)
    (hπ : ∀ R' ∈ Fh.X, pullback Fh.X Fh.π R' = pullToExtension F.X (pullback F.X F.π) R')
    (P : UntiltPoint V Λ K tt) [IsDomain (UntiltRing V P.ξ)] (w : LocalSeminorm Λ K) (hPw : P.LiesOver w) (hw : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F O')
    (A : Subalgebra Λ K) (hA : A ≤ P.R) (hloc : ∀ x ∈ P.R, ∃ a ∈ A, ∃ b ∈ A, IsUnitIn P.R b ∧ x = a / b)
    (hA1 : ∀ a ∈ A, w.v a ≤ 1) {n : ℕ} (z : Fin n → Kh) (hz : AlgebraicIndependent K z) {D : Kh}
    (hsub : spec (away (adjoinCoords A z) D) ⊆ preimageSpace Fh.X O') (t : Fin n → UntiltField V P.ξ)
    (ht : ∀ i, untiltFieldAbsoluteValue V hC P.dist (t i) ≤ 1) (mD : MvPolynomial (Fin n) A) (hmD : mvPolynomialEvalCoords A z mD = D)
    (htD : untiltFieldAbsoluteValue V hC P.dist (MvPolynomial.eval t (MvPolynomial.map (untiltHomRestrict P A hA) mD)) = 1)
    (wh : LocalSeminorm Λ Kh) (hwh : (liftedUntiltPoint P A hA z hz t).LiesOver wh) :
    wh ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube Fh (preimageSpace Fh.X O') ∧ ∃ R'' ∈ spec (away (adjoinCoords A z) D), wh.IsCentredAt R'' := by
  have hq := isImageUntiltPoint_liftedUntiltPoint P A hA z hz hloc t
  set vv := untiltFieldAbsoluteValue V hC P.dist
  have hna := isNonarchimedean_untiltFieldAbsoluteValue V hC P.dist
  obtain ⟨hwX, hwπ, R, ⟨hRO, hRz⟩, hc⟩ := hw
  have hRX : R ∈ F.X := hO'X hRO
  have hvA : ∀ a : A, vv (untiltHomRestrict P A hA a) = w.v a := by
    intro a; rw [hPw.2 a]; unfold UntiltPoint.seminorm; rw [dif_pos (hA a.2)]; rfl
  have hval : ∀ m, wh.v (mvPolynomialEvalCoords A z m) = vv (MvPolynomial.eval t (MvPolynomial.map (untiltHomRestrict P A hA) m)) := by
    intro m
    have hm : mvPolynomialEvalCoords A z m ∈ liftedPointSupport P A hA z hz t := le_localizationAt _ _ (mvPolynomialEvalCoords_mem_adjoinCoords A z m)
    rw [hwh.2]; unfold UntiltPoint.seminorm
    rw [dif_pos (show mvPolynomialEvalCoords A z m ∈ (liftedUntiltPoint P A hA z hz t).R from hm)]
    exact congrArg (fun y => (untiltFieldNorm V P.ξ y : ℝ)) (liftedPointEval_mvPolynomialEvalCoords P A hA z hz t m hm)
  have hle1 : ∀ m, wh.v (mvPolynomialEvalCoords A z m) ≤ 1 := by
    intro m; rw [hval]
    exact mvPolynomial_eval_le_of_coeff_le hna _ zero_le_one (fun β => by rw [MvPolynomial.coeff_map, hvA]; exact hA1 _ (m.coeff β).2) t ht
  have hD1 : wh.v D = 1 := by rw [← hmD, hval, htD]
  have hDne : MvPolynomial.eval t (MvPolynomial.map (untiltHomRestrict P A hA) mD) ≠ 0 := by
    intro h0; rw [h0, map_zero] at htD; exact zero_ne_one htD
  have hDq : (⟨mvPolynomialEvalCoords A z mD, mvPolynomialEvalCoords_mem_adjoinCoords A z mD⟩ : adjoinCoords A z) ∉
      RingHom.ker (evalCoordsHom P A hA z hz t : adjoinCoords A z →+* UntiltField V P.ξ) := by
    rw [RingHom.mem_ker]; show evalCoordsHom P A hA z hz t _ ≠ 0
    rw [evalCoordsHom_mvPolynomialEvalCoords, ← MvPolynomial.eval_map]; exact hDne
  have hDinv : D⁻¹ ∈ liftedPointSupport P A hA z hz t := by rw [← hmD]; exact inv_mem_localizationAt _ _ hDq
  have hawRT : away (adjoinCoords A z) D ≤ liftedPointSupport P A hA z hz t := by
    apply Algebra.adjoin_le
    rintro x (hx | rfl)
    · exact le_localizationAt _ _ hx
    · exact hDinv
  have hSupportMemSpec : liftedPointSupport P A hA z hz t ∈ spec (away (adjoinCoords A z) D) :=
    hB.mid (A := adjoinCoords A z) ⟨_, inferInstance, rfl⟩ (le_away _ _) hawRT
  have hwhR : wh.R = liftedPointSupport P A hA z hz t := hwh.1
  have hall : ∀ x ∈ away (adjoinCoords A z) D, x ∈ wh.R ∧ wh.v x ≤ 1 := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | rfl
      · obtain ⟨m, rfl⟩ := exists_mvPolynomialEvalCoords_eq_of_mem A z hx
        exact ⟨by rw [hwhR]; exact le_localizationAt _ _ (mvPolynomialEvalCoords_mem_adjoinCoords A z m), hle1 m⟩
      · have hDR : D ∈ wh.R := by rw [hwhR, ← hmD]; exact le_localizationAt _ _ (mvPolynomialEvalCoords_mem_adjoinCoords A z mD)
        have hDiR : D⁻¹ ∈ wh.R := by rw [hwhR]; exact hDinv
        have hD0 : D ≠ 0 := by intro h0; rw [h0, toFun_zero] at hD1; exact zero_ne_one hD1
        have hm := wh.mul D hDR D⁻¹ hDiR
        rw [mul_inv_cancel₀ hD0, wh.one, hD1, one_mul] at hm
        exact ⟨hDiR, hm.symm.le⟩
    | algebraMap r => exact ⟨Subalgebra.algebraMap_mem _ r, wh.triv r⟩
    | add x y _ _ hx hy =>
      exact ⟨wh.R.add_mem hx.1 hy.1, (wh.add x hx.1 y hy.1).trans (max_le hx.2 hy.2)⟩
    | mul x y _ _ hx hy =>
      refine ⟨wh.R.mul_mem hx.1 hy.1, ?_⟩
      rw [wh.mul x hx.1 y hy.1]
      calc wh.v x * wh.v y ≤ 1 * 1 := by
            gcongr
            · exact wh.nonneg _
            · exact hx.2
            · exact hy.2
        _ = 1 := one_mul 1
  obtain ⟨R'', hR''sp, hc''⟩ := hPt.cen_ex (A := away (adjoinCoords A z) D) (w := wh) (fun x hx => (hall x hx).1)
    (fun x hx => (hall x hx).2)
  refine ⟨⟨(hsub (by rw [hwhR]; exact hSupportMemSpec)).1, ?_, R'', ⟨hsub hR''sp, ?_⟩, hc''⟩, R'', hR''sp, hc''⟩
  · have hwhX : wh.R ∈ Fh.X := (hsub (by rw [hwhR]; exact hSupportMemSpec)).1
    rw [← hId.pull_self Fh.var Fh.idl hwhX, hπ _ hwhX]
    have hdown : comapBase wh.R = P.R := by
      ext x; rw [mem_comapBase, hwhR]; exact (hq.2.1 x).symm
    apply Submodule.subset_span
    refine ⟨1, ⟨P.R, ?_, ?_, ?_⟩, map_one _⟩
    · rw [← hPw.1]; exact hwX
    · rw [hdown]; exact ⟨le_refl _, subset_rfl⟩
    · rw [hId.pull_self F.var F.idl (by rw [← hPw.1]; exact hwX), ← hPw.1]; exact hwπ
  · rw [hπ _ (hsub hR''sp).1]
    exact one_notMem_pullToExtension hVar hId hPt F hq hPw hwh hRX hRz hc hc''

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
