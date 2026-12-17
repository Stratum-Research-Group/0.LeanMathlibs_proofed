import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LogCoordinates
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.HasseDerivMonomialIdeal
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LevelTaylorMap
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LevelAtVerticalPoint
import Desingularization.SemistableReduction.LogChartAlgebra.TaylorStableIdealOfApproximation
import Desingularization.SemistableReduction.LogChartAlgebra.TaylorApproximationProperty
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalProperties
open scoped NNReal
open Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorApproximation Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

private theorem isFunctionField_of_fg_of_forall_eq_div {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]
    (B : Subalgebra g.vE.integer K) (hB : B.FG) (hF : ∀ x : K, ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ x = a / b) : Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K := by
  obtain ⟨s, rfl⟩ := hB
  refine ⟨s, eq_top_iff.2 fun x _ => ?_⟩
  have key : ∀ y ∈ Algebra.adjoin g.vE.integer (s : Set K), y ∈ IntermediateField.adjoin g.Eb (s : Set K) := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy => exact IntermediateField.subset_adjoin _ _ hy
    | algebraMap r => exact (IntermediateField.adjoin g.Eb (s : Set K)).algebraMap_mem (r : g.Eb)
    | add y z _ _ hy hz => exact add_mem hy hz
    | mul y z _ _ hy hz => exact mul_mem hy hz
  obtain ⟨a, ha, b, hb, _, rfl⟩ := hF x
  exact div_mem (key a ha) (key b hb)

private theorem single_inl_last_apply_inl (r c d : ℕ) :
    (fun i : Fin (r + 1) => (Pi.single (Sum.inl (Fin.last r) : Fin (r + 1) ⊕ Fin c ⊕ Fin d) (1 : ℤ) :
      Fin (r + 1) ⊕ Fin c ⊕ Fin d → ℤ) (Sum.inl i)) = Pi.single (Fin.last r) 1 := by
  funext i
  by_cases hi : i = Fin.last r
  · subst hi; simp
  · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne]
    intro h; exact hi (Sum.inl.inj h)

theorem taylorStable_isMonomial_at_vertical : Desingularization.SemistableReduction.LevelSubrings.TaylorStableIsMonomialAtVertical.{u} := by
  classical
  intro p _ kk _ _ _ g K _ _ R πR hR hV C τ I ⟨h0, hT, hIdealSubsetRing, hsp, hk⟩
  have hI0 : (0 : K) ∈ I := by rw [← hsp]; exact Submodule.zero_mem _
  have hIadd : ∀ a ∈ I, ∀ b ∈ I, a + b ∈ I := fun a ha b hb => by
    rw [← hsp]; exact Submodule.add_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)
  have hImul : ∀ r ∈ R, ∀ a ∈ I, r * a ∈ I := fun r hr a ha => by
    rw [← hsp]; exact Submodule.smul_mem _ (⟨r, hr⟩ : R) (Submodule.subset_span ha)
  apply Set.Subset.antisymm
  · intro f hf
    obtain ⟨L, ⟨fs, hfs⟩, hP, hpt, he, hy, hW, ht⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_level_at_verticalPoint kk g K R πR hR hV C f
    have hF : Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K := by
      obtain ⟨A, hA, -⟩ := hR
      exact isFunctionField_of_fg_of_forall_eq_div A hA.1 hA.2.1
    choose ys hys using hy
    choose Ws hWs using hW
    obtain ⟨tt, htt⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_valuation_eq_uniformizer_zpow L.toDiscretelyValuedSubfield C.t ht
    set Cs := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.verticalLevelLogCoord p L R (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.logCoordWithUniformizer C) hF hV hP he ys hys Ws hWs tt htt with hCs
    have hB := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties kk
    obtain ⟨hex, -⟩ := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.existsUniqueTaylorMapAtPoint kk L.formField L.uniformizerIdeal (L.comapSubalgebra R) hpt Cs
    obtain ⟨τf, h0f, hTf, hkeep⟩ := hex 1
    have hK : ∀ x ∈ L.comapSubalgebra R, Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn ((L.comapSubalgebra R : Subalgebra kk L.formField) : Set L.formField) (τf x) := hkeep (one_mem _)
    have hyne : ∀ j, Cs.y j ≠ 0 := fun j => by
      have := (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.logCoordSeparatingTranscendenceBasis kk L.formField L.uniformizerIdeal (L.comapSubalgebra R) hpt Cs).1.ne_zero (Sum.inr (Sum.inl j))
      simpa using this
    let Q : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorApproximation.TaylorChartData kk L.formField := ⟨L.comapSubalgebra R, L.uniformizerIdeal (L.comapSubalgebra R), Cs, τf, h0f, hTf, hK, hyne, fun x => hB.isU_iff x⟩
    have hpt' := hB.pt hpt
    haveI : IsLocalRing (L.comapSubalgebra R) := hB.loc_iff.1 hpt'.1
    haveI : IsNoetherianRing (L.comapSubalgebra R) := hpt'.2.2.2.1
    haveI : IsLocalRing Q.R := hB.loc_iff.1 hpt'.1
    haveI : IsNoetherianRing Q.R := hpt'.2.2.2.1
    let J : Ideal Q.R :=
      { carrier := {x | L.incl (x : L.formField) ∈ I}
        add_mem' := fun {a b} ha hb => by
          show L.incl ((a + b : Q.R) : L.formField) ∈ I
          rw [Subalgebra.coe_add, map_add]; exact hIadd _ ha _ hb
        zero_mem' := by
          show L.incl ((0 : Q.R) : L.formField) ∈ I
          rw [Subalgebra.coe_zero, map_zero]; exact hI0
        smul_mem' := fun r a ha => by
          show L.incl ((r * a : Q.R) : L.formField) ∈ I
          rw [Subalgebra.coe_mul, map_mul]; exact hImul _ r.2 _ ha }
    let i₀ : Q.TaylorVars := Sum.inl (Fin.last C.r)
    have hstab : ∀ N : Q.TaylorVars →₀ ℕ, N i₀ = 0 → ∀ x ∈ J, Q.taylorSystem.D N x ∈ J := by
      intro N hN x hx
      obtain ⟨N', hN'⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelTaylorMapRestrictsTaylorMap p kk g K L R (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.logCoordWithUniformizer C) hF hV hP he ys hys Ws hWs tt htt hpt τ τf h0 hT h0f hTf
        (x : L.formField) N hN
      show L.incl ((Q.hasseOperator N x : Q.R) : L.formField) ∈ I
      rw [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorApproximation.TaylorChartData.coe_hasseOperator]
      exact hN' ▸ hk _ hx N'
    have hVal : Q.taylorSystem.Valid (Pi.single i₀ 1) := by
      refine ⟨?_, fun j => ?_, fun j => ?_⟩
      · have h := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.single_last_mem_levelMonoid tt
        rw [← single_inl_last_apply_inl C.r C.c C.d] at h
        exact h
      · rw [Pi.single_eq_of_ne (by simp [i₀])]
      · rw [Pi.single_eq_of_ne (by simp [i₀])]
    have hyl : ∀ q, Q.taylorSystem.ylead q i₀ = 0 := by
      intro q
      show Q.yExponent q i₀ = 0
      simp only [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorApproximation.TaylorChartData.yExponent, Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorApproximation.TaylorChartData.isParameterVar, i₀, Finsupp.equivFunOnFinite_symm_apply_apply]
      rfl
    have hIdealEqMonomialSpan := Desingularization.SemistableReduction.LevelSubrings.MonomialHasseProjection.ideal_eq_span_monomial_of_hasseDeriv_mem Q.taylorSystem (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorApproximation.taylorApproximationProperty kk L.formField Q) i₀ hVal hyl J hstab
    have hfJ : (⟨fs, show L.incl fs ∈ R from hfs ▸ hIdealSubsetRing hf⟩ : Q.R) ∈ J := by
      show L.incl fs ∈ I
      rw [hfs]; exact hf
    rw [hIdealEqMonomialSpan] at hfJ
    have key : ∀ x ∈ Ideal.span {x | ∃ q, Q.taylorSystem.Valid q ∧ (∀ i, Q.taylorSystem.isY i = true → q i = 0) ∧ Q.taylorSystem.mon q ∈ J ∧ x = Q.taylorSystem.mon q},
        L.incl (x : L.formField) ∈ Submodule.span R (I ∩ {m | ∃ q ∈ C.monoid, q.1 ≠ 0 ∧ m = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e q}) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨q, hq, hqy, hqJ, rfl⟩ := hx
        refine Submodule.subset_span ⟨hqJ, (L.ϖ ^ q (Sum.inl (Fin.last C.r)), fun i => q (Sum.inl (Fin.castSucc i))),
          (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_polytopeMonoid_iff_mem_levelMonoid L.toDiscretelyValuedSubfield C.t tt htt (fun i => q (Sum.inl i))).mpr hq.1, zpow_ne_zero _ L.ne, ?_⟩
        show L.incl ((Q.monomial q : Q.R) : L.formField) = _
        rw [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorApproximation.TaylorChartData.coe_monomial _ hq, Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorApproximation.laurentMonomial_of_parameterVar_eq_zero Q hqy]
        exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_prod_levelCoordinates_zpow L C.e he (fun i => q (Sum.inl i))
      | zero => rw [Subalgebra.coe_zero, map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [Subalgebra.coe_add, map_add]; exact Submodule.add_mem _ hx hy
      | smul r x _ hx =>
        rw [smul_eq_mul, Subalgebra.coe_mul, map_mul]
        exact Submodule.smul_mem _ (⟨L.incl (r : L.formField), r.2⟩ : R) hx
    have := key _ hfJ
    rw [← hfs]
    exact this
  · intro f hf
    have : f ∈ (Submodule.span R I : Set K) := Submodule.span_mono Set.inter_subset_left hf
    rwa [show ((Submodule.span R I : Submodule R K) : Set K) = I from hsp] at this

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
