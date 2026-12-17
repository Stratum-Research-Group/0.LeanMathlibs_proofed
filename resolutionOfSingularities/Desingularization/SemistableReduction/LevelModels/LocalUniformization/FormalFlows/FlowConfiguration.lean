import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GaussTuples.TransportedSeriesDatum
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussExtensionOfFlows
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.InductionOnGaussTuples
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CenterSubalgebraSupAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FieldRangeRestrict
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace GaussTupleAdjoinParams
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem essFiniteType_and_corank_adjoinParams_of_isGaussTuple [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hB : IsLargeExtension k Ω) :
    ∀ (m : ℕ) (K : IntermediateField k Ω) (b : Fin m → Ω) (r : Fin m → ℝ≥0), (∀ i, r i ≠ 0) →
      IsGaussTuple (normValuation Ω) K.val b r → Algebra.EssFiniteType k K → Algebra.trdeg k K < Cardinal.aleph0 →
      Algebra.EssFiniteType k (adjoinParams K b) ∧ corank (adjoinParams K b) = corank K := by
  intro m
  induction m with
  | zero =>
    intro K b r _ _ hE _
    rw [CastChart.adjoinParams_zero]
    exact ⟨hE, rfl⟩
  | succ m ih =>
    intro K b r hr hG hE hfin
    obtain ⟨h1, h2⟩ :=
      ih K (Fin.tail b) (Fin.tail r) (fun i => hr i.succ) (MonomialChartOfGaussTuple.isGaussTuple_tail hG) hE hfin
    have hg : IsGaussVariable (normValuation Ω) (adjoinParams K (Fin.tail b)) (b 0) := MonomialChartOfGaussTuple.isGaussVariable_head_of_ne_zero hG (hr 0)
    have hw := StabilizingGaussExtensionCorankSucc.AdjoinTranscendental.isGround_of_isLargeExtension hB
    rw [CastChart.adjoinParams_succ]
    refine ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.HenselianInvariance.essFiniteType_sup h1 _, ?_⟩
    rw [StabilizingGaussExtensionCorankSucc.AdjoinTranscendental.corank_sup_adjoin_eq_of_transcendental (CastChart.trdeg_adjoinParams_lt_of_trdeg_lt hfin _) (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.ratRankResTrdegOfGaussExtension_of_isGround hw _ _ h1 hg).1
      (StabilizingGaussExtensionCorankSucc.AdjoinTranscendental.rationalRank_add_residueTrdeg_sup_of_isGaussVariable hB h1 hg), h2]

theorem algebraicIndependent_append_of_isGaussTuple {K₀ L : IntermediateField k Ω} {j m : ℕ} {T₀ : Fin j → Ω} {b : Fin m → Ω}
    {r : Fin m → ℝ≥0} (hadj : adjoinParams K₀ T₀ = L) (hAI : AlgebraicIndependent K₀ T₀) (hb : IsGaussTuple (normValuation Ω) L.val b r)
    (hr : ∀ i, 0 < r i) : AlgebraicIndependent K₀ (Fin.append T₀ b) := by
  have hR : ∀ z : Algebra.adjoin K₀ (Set.range T₀),
      algebraMap (Algebra.adjoin K₀ (Set.range T₀)) Ω z ∈ L := by
    rintro ⟨z, hz⟩
    show z ∈ L
    rw [← hadj]
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact CastChart.apply_mem_adjoinParams K₀ T₀ i
    | algebraMap c => exact CastChart.mem_adjoinParams_of_mem K₀ T₀ c.2
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  have hy : AlgebraicIndependent (Algebra.adjoin K₀ (Set.range T₀)) b :=
    JacobianBound.algebraicIndependent_of_isGaussTuple L hR Subtype.val_injective hb hr
  have hs := hAI.sumElim hy
  refine (algebraicIndependent_equiv' (finSumFinEquiv.symm.trans (Equiv.sumComm _ _)) ?_).2 hs
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

theorem trdeg_sup_adjoinParams_lt_alephZero {M₀ F L : IntermediateField k Ω} (hM : Algebra.trdeg k M₀ < Cardinal.aleph0)
    (hF : Algebra.EssFiniteType k F) (hL : Algebra.EssFiniteType k L) {N e : ℕ} (a : Fin N → Ω) (x : Fin e → Ω) :
    Algebra.trdeg k (M₀ ⊔ adjoinParams (adjoinParams F a) x ⊔ L : IntermediateField k Ω) < Cardinal.aleph0 := by
  have e1 : (M₀ ⊔ adjoinParams (adjoinParams F a) x : IntermediateField k Ω) = adjoinParams (adjoinParams (M₀ ⊔ F) a) x := by
    simp only [adjoinParams, sup_assoc]
  rw [e1]
  refine PushedEmbedding.trdeg_sup_finite_of_fg _ L ?_ (IntermediateField.essFiniteType_iff.1 hL)
  exact CastChart.trdeg_adjoinParams_lt_of_trdeg_lt (CastChart.trdeg_adjoinParams_lt_of_trdeg_lt
    (PushedEmbedding.trdeg_sup_finite_of_fg M₀ F hM (IntermediateField.essFiniteType_iff.1 hF)) a) x

theorem centerSubalgebra_sup_adjoin_eq_adjoin_insert (S : Set Ω) (u : Ω) {m : ℕ} (b : Fin m → Ω) (Sg : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω)
    (h : (Sg : Set Ω) = localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) S ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) {u})) :
    (localizationAtCenterSubalgebra (normValuation Ω) (Sg ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range b)) : Set Ω) =
      localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) S ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert u (Set.range b))) := by
  rw [StabilizingGaussExtensionCorankSucc.centerSubalgebra_sup_adjoin_eq Sg _ h (Set.range b), sup_assoc, ← Algebra.adjoin_union, ← Set.insert_eq]
  rfl

theorem exists_flowConfiguration_of_adjoinParams_eq {K₀' F : IntermediateField k Ω} {J N' n₁ m : ℕ} {T₁ : Fin J → Ω} {a' : Fin N' → Ω}
    (h : adjoinParams K₀' T₁ = F)
    (FF : Fin n₁ → ParameterFamily F a') (grp : ∀ t, (FF t).HasGroupLaw) (tori : ∀ i, ∃ t, (FF t).IsTorusAction K₀' T₁ i)
    (Ax : Fin m → FormalFlow F) (var : Fin m → Fin J) (fam : Fin m → Fin n₁) (par : Fin m → Fin N')
    (isAx : ∀ l, IsFlowFamily (Ax l) (T₁ (var l)) (par l) (FF (fam l))) (var_norm : ∀ l, ‖T₁ (var l)‖₊ = (Ax l).radius)
    (V : Set (Fin J)) (var_mem : ∀ l, var l ∈ V)
    (fix_vars : ∀ l, ∀ i ∈ V, ∀ f : F, (f : Ω) = T₁ i → (Ax l).τ f = PowerSeries.C f)
    (semi : ∀ t, ∀ i ∈ V, (FF t).IsSemiInvariant (T₁ i)) :
    ∃ (St : FlowConfiguration K₀' J T₁ N' a' n₁) (em : Fin St.m ≃ Fin m), (∀ t, (St.family t).g = (FF t).g) ∧
      (∀ l, St.var l = var (em l) ∧ (St.Ax l).cap = (Ax (em l)).cap ∧ (St.Ax l).radius = (Ax (em l)).radius ∧
        (St.Ax l).Sg = (Ax (em l)).Sg ∧
        (∀ e (f : F) (f' : adjoinParams K₀' T₁), (f : Ω) = f' → (St.Ax l).coeff e f' = (Ax (em l)).coeff e f) ∧
        (∀ (f : F) (f' : adjoinParams K₀' T₁), (f : Ω) = f' → (Ax (em l)).τ f = PowerSeries.C f →
          (St.Ax l).τ f' = PowerSeries.C f')) ∧ (∀ l, ¬ St.markedTight l) ∧ St.V = V := by
  subst h
  refine ⟨⟨FF, grp, tori, m, Ax, var, fam, par, isAx, var_norm, V, var_mem, fix_vars, semi,
     fun _ => False, fun _ h => h.elim⟩, Equiv.refl _, fun _ => rfl,
     fun l => ⟨rfl, rfl, rfl, rfl, fun e f f' hf => ?_, fun f f' hf hτ => ?_⟩, fun _ h => h, rfl⟩
  · obtain rfl : f = f' := Subtype.ext hf
    rfl
  · obtain rfl : f = f' := Subtype.ext hf
    exact hτ

end GaussTupleAdjoinParams
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction
