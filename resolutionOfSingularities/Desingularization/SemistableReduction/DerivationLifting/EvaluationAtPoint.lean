import Desingularization.SemistableReduction.OrthonormalFrames.TotalDegreeTruncation
import Desingularization.SemistableReduction.DerivationLifting.SupNormUnderSubstitution
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.EvalAtSubstitution
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerSumApproximation

variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

instance instEquivCof {ι κ : Type} (e : ι ≃ κ) : Filter.TendstoCofinite e := ⟨e.injective.tendsto_cofinite⟩

lemma evalAt_rename_equiv {ι κ : Type} (e : ι ≃ κ) (c : κ → Q) (f : MvPowerSeries ι Q) :
    Desingularization.NonarchimedeanAnalysis.evalTsum c (rename e f) = Desingularization.NonarchimedeanAnalysis.evalTsum (c ∘ e) f := by
  unfold Desingularization.NonarchimedeanAnalysis.evalTsum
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

lemma evalAt_X {σ : Type} [Finite σ] (a : σ → Q) (m : σ) : Desingularization.NonarchimedeanAnalysis.evalTsum a (X m : MvPowerSeries σ Q) = a m := by
  haveI := Fintype.ofFinite σ
  letI : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X a m

lemma evalAt_neg {σ : Type} (a : σ → Q) (f : MvPowerSeries σ Q) : Desingularization.NonarchimedeanAnalysis.evalTsum a (-f) = -Desingularization.NonarchimedeanAnalysis.evalTsum a f := by
  unfold Desingularization.NonarchimedeanAnalysis.evalTsum
  simp only [map_neg, neg_mul, tsum_neg]

theorem evalAt_subst_of_isBdd {ι σ : Type} [Fintype ι] [Finite σ] {a : ι → MvPowerSeries σ Q}
    (ha0 : ∀ i, constantCoeff (a i) = 0) (ha1 : ∀ i, CoeffsNormLeOne (a i)) {b : σ → Q} (hb : ∀ m, ‖b m‖ < 1)
    {f : MvPowerSeries ι Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.evalTsum b (subst a f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => Desingularization.NonarchimedeanAnalysis.evalTsum b (a i)) f := by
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
  have hbd : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst (X ∘ e : ι → MvPowerSeries (Fin (Fintype.card ι)) Q) f) :=
    isBdd_subst_of_coeffsNormLeOne (fun i => by simp) (fun i => coeffsNormLeOne_X _) hf
  rw [key, Desingularization.SemistableReduction.AffinoidFrames.ShiftedMonomials.evalAt_subst ha' (fun i => ha1 _) hb hbd, ← rename_eq_subst, evalAt_rename_equiv]
  congr 1; funext i; simp

lemma evalAt_eq_tsum_of_apply_none_eq_zero {α : Type} {c : Option α → Q} (hc : c none = 0) (f : MvPowerSeries (Option α) Q) :
    Desingularization.NonarchimedeanAnalysis.evalTsum c f = ∑' I : α →₀ ℕ, coeff (Finsupp.mapDomain some I) f * I.prod fun l k => c (some l) ^ k := by
  classical
  unfold Desingularization.NonarchimedeanAnalysis.evalTsum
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

end Desingularization.SemistableReduction.ArtinSchreierDiscs.EvalAtSubstitution
