import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.RadiusCapAppend
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StabilizingChartTheoremCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

open Classical in
theorem existsStabilizingChart_of_append_gaussVariable (hCo : TranslationCoeffsUniqueOnAdjoin (k := k) (Ω := Ω)) (hCtr : CenterSupAdjoinEqCenter (k := k) (Ω := Ω)) (hTorStab : TorusStability k Ω)
    (hFamExt : FamiliesExtend k Ω) [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω)
    {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ}
    (St : FlowConfiguration κg K₀ j T N a n) (hN : 0 < N) {u₀ : Ω} {r₀ : ℝ≥0} (hr0 : 0 < r₀) (hr1 : r₀ < 1)
    {M : IntermediateField k Ω} (hMa : adjoinTuple (adjoinTuple K₀ T) a ≤ M) (hGu : IsGaussTuple (normValuation Ω) M.val ![u₀] ![r₀])
    (St' : FlowConfiguration κg K₀ (j + 1) (Fin.append T ![u₀]) N a (n + 2)) (ι : Fin St.m → Fin St'.m)
    (hFF : ∀ t, (∀ f ∈ adjoinTuple K₀ T, (St'.family (Fin.castAdd 2 t)).g f = (St.family t).g f) ∧
      (St'.family (Fin.castAdd 2 t)).g u₀ = u₀)
    (hAx : ∀ l, St'.var (ι l) = Fin.castAdd 1 (St.var l) ∧ (St'.rigid (ι l) ↔ St.rigid l) ∧
      (St.Ax l).IsExtensionTo (adjoinTuple_le_adjoinTuple_append K₀ T ![u₀]) (Set.range ![u₀]) (St'.Ax (ι l)) ∧
      (St'.Ax (ι l)).radius = (St.Ax l).radius ∧
      ((St'.Ax (ι l)).Sg : Set Ω) = centerSubalgebra (normValuation Ω) ((St.Ax l).Sg ⊔ Algebra.adjoin k (Set.range ![u₀])))
    (hV : ∀ i ∈ St'.V, (∃ i₀ ∈ St.V, i = Fin.castAdd 1 i₀) ∨ i = Fin.natAdd j 0)
    (ha' : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ (Fin.append T ![u₀])).val a 1)
    (hE' : IsSmallFiniteTypeOverGround κg (adjoinTuple K₀ (Fin.append T ![u₀]))) (hE : IsSmallFiniteTypeOverGround κg (adjoinTuple K₀ T))
    {g : ℝ≥0} {A : Subalgebra k Ω} {Ψ : Finset Ω} (hA : IsAffineModel κg (normValuation Ω) (adjoinTuple K₀ T) A)
    (h : ExistsStabilizingChart k Ω K₀ (j + 1) (Fin.append T ![u₀]) N a (n + 2) St' (M ⊔ k⟮u₀⟯) g (A ⊔ Algebra.adjoin k {u₀})
      (insert u₀ Ψ)) :
    ExistsStabilizingChart k Ω K₀ j T N a n St M g A Ψ := by
  obtain ⟨s, u, c, z, C, FF', hc, hG, hDen, hSees, hSu, hAxDen, hFam, hTor, hAxes⟩ := h
  have hF := adjoinTuple_adjoinTuple_append_single K₀ T u₀ u
  have hu : ‖u₀‖₊ = r₀ := by
    have := hGu.1 0
    simpa [normValuation] using this
  have hCG : C.IsCenterOfFiniteType κg := by
    classical
    have hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := AdjoinedVariable.normValuation_algebraMap_eq_one_of_isLargeHahnField hB
    have hA1 := Desingularization.LogResolution.LocalMonomialization.IsAffineModel.sup_adjoin hw hA {u₀} (by
      intro y hy
      rw [Finset.mem_singleton] at hy
      rw [hy]
      have : ‖u₀‖₊ ≤ 1 := hu ▸ hr1.le
      simpa [normValuation] using this)
    rw [adjoinTuple_sup_adjoin_eq_append] at hA1
    have hA1' : IsAffineModel κg (normValuation Ω) (adjoinTuple K₀ (Fin.append T ![u₀])) (A ⊔ Algebra.adjoin k {u₀}) := by
      simpa using hA1
    have hA2 := Desingularization.LogResolution.LocalMonomialization.IsAffineModel.sup_adjoin hw hA1' (Finset.univ.image u) (by
      intro z hz
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      rw [hG.1 i]; exact (hc i).2.le)
    have hr : ((Finset.univ.image u : Finset Ω) : Set Ω) = Set.range u := by simp
    rw [hr] at hA2
    exact isCenterOfFiniteType_of_hasMonomialDenominators hA2 hDen
  refine ⟨1 + s, Fin.append ![u₀] u, Fin.append ![r₀] c, fun l => Fin.cast (Nat.add_assoc j 1 s) (z (ι l)),
    chartOfEq hF C, fun t => familyOfEq hF (FF' (Fin.castAdd 2 t)), ?_, isGaussTuple_append_of_isGaussTuple hMa hGu hG, ?_, ?_, ?_, ?_,
    fun t => isStableAt_familyOfEq_chartOfEq_of_append St St' hFF hF C FF' hFam t, ?_, fun l => ?_⟩
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [Fin.append_left, Matrix.cons_val_fin_one]; exact ⟨hr0, hr1⟩
    · rw [Fin.append_right]; exact hc i
  · rw [hasMonomialDenominators_chartOfEq_iff, ← sup_adjoin_sup_adjoin_eq_append]; exact hDen
  · intro ψ hψ; rw [isAdaptedMonomial_chartOfEq_iff]; exact hSees ψ (Finset.mem_insert_of_mem hψ)
  · intro i; rw [isAdaptedMonomial_chartOfEq_iff]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [Fin.append_left, Matrix.cons_val_fin_one]; exact hSees u₀ (Finset.mem_insert_self _ _)
    · rw [Fin.append_right]; exact hSu i
  · intro l B hBa hBs
    rw [hasMonomialDenominators_chartOfEq_iff]
    exact hasMonomialDenominators_append_of_localSubalgebra_eq hCtr hB hr1 hu C u (St.Ax l) (St'.Ax (ι l)) (hAx l).2.2.2.2 (hAxDen (ι l)) B hBa hBs
  · exact isStableAt_chartOfEq_of_isTorusAction hTorStab hFamExt hB hN St' hE' hE ha' (fun i => (hc i).1) (isGaussTuple_of_le le_sup_right hG) hF C
      hCG FF' hFam hTor
  · exact norm_le_radiusCap_and_coeffs_of_append hCo St St' ι l (hAx l).1 (hAx l).2.1 (hAx l).2.2.1 (hAx l).2.2.2.1 hV hF C g (z (ι l))
      (hAxes (ι l))

end StabilizingChartTheoremCorankSucc
end Desingularization.LogResolution.PushedBall
