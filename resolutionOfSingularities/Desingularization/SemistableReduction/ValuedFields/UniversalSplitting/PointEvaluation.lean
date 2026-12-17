import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.TruncationEvaluation
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.NegativeExponentSeries
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.EvaluationAtPoint
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.UniversalSplitting.EliminationStandardForm

variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

instance instEquivCof {ι κ : Type} (e : ι ≃ κ) : Filter.TendstoCofinite e := ⟨e.injective.tendsto_cofinite⟩

lemma evalAt_rename_equiv {ι κ : Type} (e : ι ≃ κ) (c : κ → Q) (f : MvPowerSeries ι Q) :
    evalAt c (rename e f) = evalAt (c ∘ e) f := by
  unfold evalAt
  rw [← (Finsupp.domCongr e).toEquiv.tsum_eq]
  refine tsum_congr fun I => ?_
  have h1 : (Finsupp.domCongr e).toEquiv I = Finsupp.embDomain e.toEmbedding I := by
    ext k
    obtain ⟨i, rfl⟩ := e.surjective k
    rw [show e i = e.toEmbedding i from rfl, Finsupp.embDomain_apply_self]
    simp
  have h2 := coeff_embDomain_rename (R := Q) e.toEmbedding f I
  rw [h1]
  erw [h2]
  rw [← h1]
  show _ * (Finsupp.equivMapDomain e I).prod _ = _
  rw [Finsupp.prod_equivMapDomain]
  rfl

lemma evalAt_X {σ : Type} [Finite σ] (a : σ → Q) (m : σ) : evalAt a (X m : MvPowerSeries σ Q) = a m := by
  haveI := Fintype.ofFinite σ
  letI : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  exact eval_X a m

lemma evalAt_neg {σ : Type} (a : σ → Q) (f : MvPowerSeries σ Q) : evalAt a (-f) = -evalAt a f := by
  unfold evalAt
  simp only [map_neg, neg_mul, tsum_neg]

theorem evalAt_subst {ι σ : Type} [Fintype ι] [Finite σ] {a : ι → MvPowerSeries σ Q}
    (ha0 : ∀ i, constantCoeff (a i) = 0) (ha1 : ∀ i, IntegralityCondition (a i)) {b : σ → Q} (hb : ∀ m, ‖b m‖ < 1)
    {f : MvPowerSeries ι Q} (hf : IsBounded f) :
    evalAt b (subst a f) = evalAt (fun i => evalAt b (a i)) f := by
  classical
  haveI := Fintype.ofFinite σ
  letI : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  set e := Fintype.equivFin ι
  have hX : HasSubst (X ∘ e : ι → MvPowerSeries (Fin (Fintype.card ι)) Q) := HasSubst.X_comp _
  have ha' : ∀ i, constantCoeff ((a ∘ e.symm) i) = 0 := fun i => ha0 _
  have hsa := hasSubst_of_constantCoeff_zero ha'
  have key : subst a f = subst (a ∘ e.symm) (subst (X ∘ e : ι → MvPowerSeries (Fin (Fintype.card ι)) Q) f) := by
    rw [subst_comp_subst_apply hX hsa]
    congr 1; funext i
    simp [subst_X hsa]
  have hbd : IsBounded (subst (X ∘ e : ι → MvPowerSeries (Fin (Fintype.card ι)) Q) f) :=
    hasBoundedCoeffs_subst_of_isIntegral (fun i => by simp) (fun i => isIntegral_X _) hf
  rw [key, Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.OrthogonalTruncation.evalAt_subst ha' (fun i => ha1 _) hb hbd, ← rename_eq_subst, evalAt_rename_equiv]
  congr 1; funext i; simp

lemma evalAt_none_eq_zero {α : Type} {c : Option α → Q} (hc : c none = 0) (f : MvPowerSeries (Option α) Q) :
    evalAt c f = ∑' I : α →₀ ℕ, coeff (Finsupp.mapDomain some I) f * I.prod fun l k => c (some l) ^ k := by
  classical
  unfold evalAt
  have hinj : Function.Injective (Finsupp.mapDomain (M := ℕ) (some : α → Option α)) :=
    Finsupp.mapDomain_injective (Option.some_injective α)
  refine Eq.trans (hinj.tsum_eq (f := fun d => coeff d f * d.prod fun m e => c m ^ e) ?_).symm
    (tsum_congr fun I => ?_)
  · intro d hd
    by_cases h0 : d none = 0
    · refine ⟨Finsupp.comapDomain some d (Option.some_injective α).injOn, ?_⟩
      ext o
      cases o with
      | none => rw [h0, Finsupp.mapDomain_of_notMem_range]; simp
      | some l => rw [Finsupp.mapDomain_apply_of_injective (Option.some_injective α), Finsupp.comapDomain_apply]
    · exfalso; apply hd
      show coeff d f * d.prod (fun m e => c m ^ e) = 0
      rw [Finsupp.prod, Finset.prod_eq_zero (i := none) (Finsupp.mem_support_iff.2 h0)
        (by rw [hc, zero_pow h0]), mul_zero]
  · show coeff _ f * _ = _
    rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.EvaluationAtPoint
