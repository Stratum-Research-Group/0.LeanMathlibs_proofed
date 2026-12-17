import Foliation.AllRanks.Local.Slicing.RootedBoundaryParameters
import Foliation.AllRanks.Local.Slicing.LiftedPolynomialRoots

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1600000

universe u

namespace Foliation.AllRanks.Local.Slicing

section

open Statement.RationalCharts MvPowerSeries Slicing

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P)

theorem truncatedFlow_mem_chartIntersectBase {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) (N : ℕ) {f : E} (hf : f ∈ chartIntersectBase P.chart) : truncatedFlow P.normalizedDerivation P.sliceElement N f ∈ chartIntersectBase P.chart := by
  obtain ⟨hS, hP1, hR1, hR1R, hComp, hSlE⟩ := hQ.1
  have h5 := derivationAndFlowOnCompletion_holds k Ω n ρ E D P.chart P.derivation P.degree P.scalingExponent P.sliceCoordinate P.affineRing hS hP1 P.gradingLattice P.gradingExponent P.boundaryScale hR1 hR1R hComp P.sliceCoefficient P.sliceExponent hSlE
  exact h5.2.2.1.2.2.2.1 N f hf

theorem exists_isFractionImage_degreeZeroLift {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) {z : Q.sliceAmbient} {f g : E} (hL : Q.IsDegreeZeroLift z f g) (N : ℕ) :
    ∃ x, Q.IsFractionImage (truncatedFlow P.normalizedDerivation P.sliceElement N f / truncatedFlow P.normalizedDerivation P.sliceElement N g) x := by
  obtain ⟨-, -, -, -, -, -, -, hf, hg, -, -⟩ := hL
  exact exists_isFractionImage_div Q hQ ⟨_, (mem_chartRing_inf_field_iff.mp (truncatedFlow_mem_chartIntersectBase Q hQ N hf)).1⟩ ⟨_, (mem_chartRing_inf_field_iff.mp (truncatedFlow_mem_chartIntersectBase Q hQ N hg)).1⟩

theorem exists_isSliceFractionImage_of_memLocalizationAwayXPrime {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) {z : Q.sliceAmbient} (hz : Q.sliceChart.MemLocalizationAwayXPrime z) : ∃ aF, Q.IsSliceFractionImage z aF := by
  obtain ⟨M, hM⟩ := hz
  have hQ' := hQ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hRat, -, -, -, -, -, -, -, -, -, -, -, hcmpH, hincl, -⟩ := hQ'
  have hinj : Function.Injective (fun z : Q.sliceChart.R => Q.completionInclusion (Q.sliceCompletionMap z)) :=
    (injective_of_renameSome Q.completionInclusion hincl.1 hincl.2.1 hincl.2.2).comp (completion_injective_of_isHenselizationAtOrigin hRat.1.isHenselizationAtOrigin hcmpH)
  have hxp : ∀ j, ((Q.sliceChart.monomialParam j : Q.sliceChart.R) : Q.sliceAmbient) ≠ 0 := fun j h0 => by
    apply hRat.2.1.2.2.2.1 j
    have : Q.sliceChart.monomialParam j = 0 := Subtype.ext h0
    rw [this, map_zero]
  set den : Q.sliceChart.R := (∏ j, Q.sliceChart.monomialParam j) ^ M with hden
  have hden0 : (den : Q.sliceAmbient) ≠ 0 := by
    rw [hden]; push_cast
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun j _ => hxp j)
  have hTd : fracImageOfSliceChart Q den ≠ 0 := fracImageOfSliceChart_ne_zero Q hinj (fun h => hden0 (by rw [h]; rfl))
  refine ⟨fracImageOfSliceChart Q ⟨_, hM⟩ / fracImageOfSliceChart Q den, ⟨_, hM⟩, den, hden0, ?_, (mul_div_cancel₀ _ hTd).symm⟩
  show z = (∏ j, ((Q.sliceChart.monomialParam j : Q.sliceChart.R) : Q.sliceAmbient)) ^ M * z / ((den : Q.sliceChart.R) : Q.sliceAmbient)
  rw [hden]; push_cast
  exact (mul_div_cancel_left₀ z (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun j _ => hxp j))).symm

theorem degreeZeroCoordinate_lift_and_root {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) (p : Fin Q.sliceChart.c) (hap : Q.sliceChart.center p ≠ 0) (yf yg : E)
    (hy : Q.IsDegreeZeroLift (Q.sliceChart.y p) yf yg) (fl gl : Fin (Q.sliceChart.numCenterParams p) → E) (hfl : ∀ l, Q.IsDegreeZeroLift (Q.sliceChart.centerParam p l) (fl l) (gl l))
    (xf xg : Fin Q.sliceChart.r → E) (hx : ∀ j, Q.IsDegreeZeroLift (Q.sliceChart.x j) (xf j) (xg j)) :
    ∃ Da : ℕ, ∀ N, Da ≤ N → ∃ yt atF : Q.ExtendedFractionField,
      Q.IsFractionImage (truncatedFlow P.normalizedDerivation P.sliceElement N yf / truncatedFlow P.normalizedDerivation P.sliceElement N yg) yt ∧
      (∃ aF, Q.IsSliceFractionImage (Q.sliceChart.center p) aF ∧ ∃ s, Q.IsBoundarySmall (N + 1 - Da) s ∧ atF - aF = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField s) ∧
      (∃ φ : Algebra.adjoin k (Set.range (Q.sliceChart.centerParam p)) →ₐ[k] E,
        (∀ l, φ ⟨Q.sliceChart.centerParam p l, Algebra.subset_adjoin (Set.mem_range_self l)⟩ =
          truncatedFlow P.normalizedDerivation P.sliceElement N (fl l) / truncatedFlow P.normalizedDerivation P.sliceElement N (gl l)) ∧
        ∃ cF : ℕ → Q.ExtendedFractionField, (∀ i, Q.IsFractionImage (((Q.sliceChart.centerPoly p).map φ.toRingHom).coeff i) (cF i)) ∧
          ∑ i ∈ Finset.range (((Q.sliceChart.centerPoly p).map φ.toRingHom).natDegree + 1), cF i * atF ^ i = 0) := by
  classical
  have hQ' := hQ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hRat, -⟩ := hQ'
  obtain ⟨D10, hD10⟩ := liftedPolynomialRoots k Ω n ρ E D P Q hQ p hap fl gl hfl xf xg hx

  have hB := (hRat.2.2.1 p).2.2.resolve_left hap
  obtain ⟨-, -, -, hirr, hroot, hInRx, -⟩ := hB
  have hmem : Q.sliceChart.center p ∈ centrePolynomialRoots Q.sliceChart p := by
    unfold centrePolynomialRoots
    have hne : (Q.sliceChart.centerPoly p).map (algebraMap (Algebra.adjoin k (Set.range (Q.sliceChart.centerParam p))) Q.sliceAmbient) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (f := algebraMap (Algebra.adjoin k (Set.range (Q.sliceChart.centerParam p))) Q.sliceAmbient)
        (fun a b h => Subtype.ext h)).mpr hirr.ne_zero
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hroot
  obtain ⟨aF, haF⟩ := exists_isSliceFractionImage_of_memLocalizationAwayXPrime Q hQ (hInRx _ hmem)
  refine ⟨2 * D10, fun N hN => ?_⟩
  obtain ⟨-, φ10, hφ10, -, θF, hθF, h2, -⟩ := hD10 N hN
  obtain ⟨at', ⟨hat'root, -, s, hs, hse⟩, -⟩ := h2 _ hmem aF haF
  obtain ⟨yt, hyt⟩ := exists_isFractionImage_degreeZeroLift Q hQ hy N
  let S := Algebra.adjoin k (Set.range (fun l => truncatedFlow P.normalizedDerivation P.sliceElement N (fl l) / truncatedFlow P.normalizedDerivation P.sliceElement N (gl l)))
  let φ : Algebra.adjoin k (Set.range (Q.sliceChart.centerParam p)) →ₐ[k] E := S.val.comp φ10.toAlgHom
  refine ⟨yt, at', hyt, ⟨aF, haF, s, Ideal.pow_le_pow_right (by omega) hs, hse⟩, φ, fun l => ?_, ?_⟩
  · show ((φ10 ⟨Q.sliceChart.centerParam p l, _⟩ : S) : E) = _
    rw [hφ10 l]
  · set Pm := (Q.sliceChart.centerPoly p).map φ10.toAlgHom.toRingHom with hPm
    refine ⟨fun i => θF (Pm.coeff i), fun i => ?_, ?_⟩
    · have e1 : ((Q.sliceChart.centerPoly p).map φ.toRingHom).coeff i = ((Pm.coeff i : S) : E) := by
        rw [Polynomial.coeff_map, hPm, Polynomial.coeff_map]; rfl
      rw [e1]; exact hθF _
    · have hdeg : ((Q.sliceChart.centerPoly p).map φ.toRingHom).natDegree = Pm.natDegree := by
        have e2 : (Q.sliceChart.centerPoly p).map φ.toRingHom = Pm.map S.val.toRingHom := by
          rw [hPm, Polynomial.map_map]; rfl
        rw [e2]
        exact Polynomial.natDegree_map_eq_of_injective Subtype.val_injective _
      have hlt : (Pm.map θF.toRingHom).natDegree < ((Q.sliceChart.centerPoly p).map φ.toRingHom).natDegree + 1 := by
        rw [hdeg]; exact Nat.lt_succ_of_le (Polynomial.natDegree_map_le)
      have hev := hat'root
      rw [Polynomial.IsRoot.def, Polynomial.eval_eq_sum_range' hlt] at hev
      rw [← hev]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.coeff_map]; rfl

end

end Foliation.AllRanks.Local.Slicing
