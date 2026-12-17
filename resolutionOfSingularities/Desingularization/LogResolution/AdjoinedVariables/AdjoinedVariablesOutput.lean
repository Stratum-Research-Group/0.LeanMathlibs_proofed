import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.FormalFlow
import Desingularization.LogResolution.StableChartRefinement.RadiusCapAppend
import Desingularization.LogResolution.StableChartRefinement.FamilyTransportAlongEq
import Desingularization.LogResolution.StableChartRefinement.StabilizingChartCorankInduction
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.GaussTuples.GaussVariableCorank
import Desingularization.LogResolution.StableChartRefinement.AffineModelSupAdjoin
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization

section
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

def ChartAndFamilyWithAdjoinedVariables {κg : Subfield Ω} (K₀ : IntermediateField k Ω) (j : ℕ) (T : Fin j → Ω) (N : ℕ) (a : Fin N → Ω) (n : ℕ)
    (St : FlowConfiguration κg K₀ j T N a n) (M : IntermediateField k Ω) (g : ℝ≥0) (A : Subalgebra k Ω) (Ψ : Finset Ω)
    (s : ℕ) (u : Fin s → Ω) (c : Fin s → ℝ≥0) : Prop :=
  ∃ (z : Fin St.m → Fin (j + s)) (C : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) u))
    (FF' : Fin n → AutomorphismFamily κg (adjoinTuple (adjoinTuple K₀ T) u) a),
    (∀ i, 0 < c i ∧ c i < 1) ∧ IsGaussTuple (normValuation Ω) (M ⊔ adjoinTuple (adjoinTuple K₀ T) a).val u c ∧
    C.HasMonomialDenominators (A ⊔ Algebra.adjoin k (Set.range u)) ∧ (∀ ψ ∈ Ψ, C.IsAdaptedMonomial ψ) ∧ (∀ i, C.IsAdaptedMonomial (u i)) ∧
    (∀ l (B : Subalgebra k Ω), IsAffineModel κg (normValuation Ω) (adjoinTuple K₀ T) B → ((St.Ax l).Sg : Set Ω) = centerLocalization (normValuation Ω) B →
      C.HasMonomialDenominators (B ⊔ Algebra.adjoin k (Set.range u))) ∧
    (∀ t, (∀ f ∈ adjoinTuple K₀ T, (FF' t).g f = (St.family t).g f) ∧ (∀ i, (FF' t).g (u i) = u i) ∧ IsStableAt κg C a (FF' t).g) ∧
    (∀ (Φ : AutomorphismFamily κg (adjoinTuple (adjoinTuple K₀ T) u) a) i, Φ.IsTorusAction (adjoinTuple K₀ T) u i → IsStableAt κg C a Φ.g) ∧
    ∀ l, ‖Fin.append T u (z l)‖₊ ≤ (St.Ax l).cap ∧ ‖Fin.append T u (z l)‖₊ < (St.Ax l).radius * g ∧
      (St.rigid l → z l = Fin.castAdd s (St.var l)) ∧
      ((∃ i ∈ St.V, z l = Fin.castAdd s i) ∨ ∃ i, z l = Fin.natAdd j i) ∧
      ∀ A' : FormalFlow (adjoinTuple (adjoinTuple K₀ T) u), (St.Ax l).IsExtensionTo le_sup_left (Set.range u) A' →
        ScaledCoeffsIntegral A' C (Fin.append T u (z l)) ∧ (‖Fin.append T u (z l)‖₊ < (St.Ax l).cap → ExistsScaledCoeffUnit A' C (Fin.append T u (z l)))

end

namespace StabilizingChartTheoremCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

open Classical in
theorem exists_witness_fin_append_of_output_append (hCo : TranslationCoeffsUniqueOnAdjoin (k := k) (Ω := Ω)) (hCtr : CenterSupAdjoinEqCenter (k := k) (Ω := Ω)) (hTorStab : TorusStability k Ω)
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
    ∃ (s : ℕ) (u : Fin s → Ω) (c : Fin s → ℝ≥0),
      ChartAndFamilyWithAdjoinedVariables k Ω K₀ j T N a n St M g A Ψ (1 + s) (Fin.append ![u₀] u) (Fin.append ![r₀] c) := by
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
    have hA1' : IsAffineModel κg (normValuation Ω) (adjoinTuple K₀ (Fin.append T ![u₀])) (A ⊔ Algebra.adjoin k {u₀}) := by simpa using hA1
    have hA2 := Desingularization.LogResolution.LocalMonomialization.IsAffineModel.sup_adjoin hw hA1' (Finset.univ.image u) (by
      intro z hz
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      rw [hG.1 i]; exact (hc i).2.le)
    have hr : ((Finset.univ.image u : Finset Ω) : Set Ω) = Set.range u := by simp
    rw [hr] at hA2
    exact isCenterOfFiniteType_of_hasMonomialDenominators hA2 hDen
  refine ⟨s, u, c, ?_⟩
  unfold ChartAndFamilyWithAdjoinedVariables
  refine ⟨fun l => Fin.cast (Nat.add_assoc j 1 s) (z (ι l)),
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
  · exact isStableAt_chartOfEq_of_isTorusAction hTorStab hFamExt hB hN St' hE' hE ha' (fun i => (hc i).1) (isGaussTuple_of_le le_sup_right hG) hF C hCG FF'
      hFam hTor
  · exact norm_le_radiusCap_and_coeffs_of_append hCo St St' ι l (hAx l).1 (hAx l).2.1 (hAx l).2.2.1 (hAx l).2.2.2.1 hV hF C g (z (ι l))
      (hAxes (ι l))

theorem isInductionLevel_append_and_corank_eq [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω)
    {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω}
    (hS : IsInductionLevel κg K₀ T a) (hHasLocalMonomialization : HasLocalMonomialization κg (normValuation Ω) (adjoinTuple K₀ T))
    {M : IntermediateField k Ω} {g : ℝ≥0} {A : Subalgebra k Ω} {Ψ : Finset Ω} (hC : IsInductionInput κg K₀ T a M g A Ψ)
    {u₀ : Ω} {r₀ : ℝ≥0} (hr0 : 0 < r₀) (hr1 : r₀ < 1) (hGu : IsGaussTuple (normValuation Ω) M.val ![u₀] ![r₀])
    (ha' : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ (Fin.append T ![u₀])).val a 1) :
    IsInductionLevel κg K₀ (Fin.append T ![u₀]) a ∧ corank κg (adjoinTuple K₀ (Fin.append T ![u₀])) = corank κg (adjoinTuple K₀ T) ∧
      IsInductionInput κg K₀ (Fin.append T ![u₀]) a (M ⊔ k⟮u₀⟯) g (A ⊔ Algebra.adjoin k {u₀}) Ψ := by
  have hL' : adjoinTuple K₀ (Fin.append T ![u₀]) = adjoinTuple K₀ T ⊔ k⟮u₀⟯ := by rw [← adjoinTuple_adjoinTuple_eq_append, adjoinTuple_singleton]
  have hLM : adjoinTuple K₀ T ≤ M := le_sup_left.trans hC.1
  have hGL : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ T).val ![u₀] ![r₀] := isGaussTuple_of_le hLM hGu
  have hG : IsGaussVariable (normValuation Ω) (adjoinTuple K₀ T) u₀ := Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.isGaussVariable_of_isGaussTuple_of_pos hr0 hGL
  have hEL : IsSmallFiniteTypeOverGround κg (adjoinTuple K₀ T) := hS.2.2.2.1.1
  have htr : Transcendental (adjoinTuple K₀ T) u₀ := Desingularization.LogResolution.LocalUniformizationCharts.GaussExtensionResidues.transcendental_of_isGaussVariable hG
  have hu1 : normValuation Ω u₀ ≤ 1 := by
    have := hGL.1 0
    simp only [Matrix.cons_val_zero] at this
    rw [this]; exact hr1.le
  refine ⟨⟨hS.1, AdjoinedVariable.algebraicIndependent_append_single K₀ hS.2.1 htr, hS.2.2.1, ?_, ?_, hS.2.2.2.2.2.1, ha'⟩, ?_, ?_⟩
  · rw [hL']; exact AdjoinedVariable.isValuedFunctionFieldOverGround_sup_adjoin hB hS.2.2.2.1 u₀
  · rw [hL']
    exact Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.isFull_sup_adjoin_of_isGaussTuple hEL hS.2.2.2.2.1 hr0 hGL
  · rw [hL']; exact Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.corank_sup_adjoin_eq_of_isGaussVariable hEL hHasLocalMonomialization hG
  · refine ⟨?_, ?_, hC.2.2.1, ?_, fun ψ hψ => ⟨?_, (hC.2.2.2.2 ψ hψ).2⟩⟩
    · rw [hL']
      refine sup_le (sup_le (hLM.trans le_sup_left) le_sup_right) ?_
      exact (le_sup_right : adjoin k (Set.range a) ≤ adjoinTuple (adjoinTuple K₀ T) a).trans (hC.1.trans le_sup_left)
    · exact hC.2.1.sup_adjoin_simple u₀
    · rw [hL']; exact AdjoinedVariable.isAffineModel_sup_adjoin hB hC.2.2.2.1 hu1
    · rw [hL']; exact (le_sup_left : adjoinTuple K₀ T ≤ adjoinTuple K₀ T ⊔ k⟮u₀⟯) (hC.2.2.2.2 ψ hψ).1

end StabilizingChartTheoremCorankSucc
end Desingularization.LogResolution.PushedBall
