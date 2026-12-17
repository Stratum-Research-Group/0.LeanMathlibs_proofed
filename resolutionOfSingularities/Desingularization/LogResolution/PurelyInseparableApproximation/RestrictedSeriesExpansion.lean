import Desingularization.LogResolution.PurelyInseparableApproximation.MonomialProductIndependence
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.ShiftedMonomials
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {σ : Type} {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma norm_map_of_trivialOnGraded {k : Type u} [Field k] [Algebra k Q] {g : Q ≃ₐ[k] Q} (hg : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) (x : Q) :
    ‖g x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have h := hg x hx
  apply le_antisymm
  · have := IsUltrametricDist.norm_add_le_max (g x - x) x
    rw [sub_add_cancel] at this
    exact this.trans (max_le h.le le_rfl)
  · have := IsUltrametricDist.norm_add_le_max (x - g x) (g x)
    rw [sub_add_cancel, norm_sub_rev] at this
    rcases le_total ‖g x - x‖ ‖g x‖ with h' | h'
    · rwa [max_eq_right h'] at this
    · rw [max_eq_left h'] at this; linarith

lemma hasBoundedCoeffs_aeval {m : ℕ} {y : Fin m → MvPowerSeries σ Q} (hy : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (y l))
    (G : MvPolynomial (Fin m) Q) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (MvPolynomial.aeval y G) := by
  induction G using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.aeval_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C c
  | add p q hp hq => rw [map_add]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add hp hq
  | mul_X p l hp => rw [map_mul, MvPolynomial.aeval_X]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hp (hy l)

variable [CompleteSpace Q] [LinearOrder σ] [Finite σ]

lemma evalTsum_sum {b : σ → Q} (hb : ∀ m, ‖b m‖ < 1) {ι : Type*} (s : Finset ι)
    (f : ι → MvPowerSeries σ Q) (hf : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f i)) :
    Desingularization.NonarchimedeanAnalysis.evalTsum b (∑ i ∈ s, f i) = ∑ i ∈ s, Desingularization.NonarchimedeanAnalysis.evalTsum b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hb (hf a)
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i _ => hf i), ih]

lemma evalTsum_prod {b : σ → Q} (hb : ∀ m, ‖b m‖ < 1) {ι : Type*} (s : Finset ι)
    (f : ι → MvPowerSeries σ Q) (hf : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f i)) :
    Desingularization.NonarchimedeanAnalysis.evalTsum b (∏ i ∈ s, f i) = ∏ i ∈ s, Desingularization.NonarchimedeanAnalysis.evalTsum b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hb (hf a)
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_prod _ _ fun i _ => hf i), ih]

lemma norm_evalTsum_sub_constantCoeff_le {b : σ → Q} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hb : ∀ m, ‖b m‖ ≤ r)
    {f : MvPowerSeries σ Q} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ I, ‖coeff I f‖ ≤ B) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum b f - constantCoeff f‖ ≤ B * r := by
  classical
  have hb' : ∀ m, ‖b m‖ < 1 := fun m => lt_of_le_of_lt (hb m) hr1
  have hfb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨B, hf⟩
  have e : Desingularization.NonarchimedeanAnalysis.evalTsum b f - constantCoeff f = Desingularization.NonarchimedeanAnalysis.evalTsum b (f - C (constantCoeff f)) := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hb' hfb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
  rw [e]
  have := norm_evalTsum_le_mul_pow_of_coeff_eq_zero hr0 hr1.le hb hB (g := f - C (constantCoeff f)) (N := 1) (fun I => by
      rw [map_sub, coeff_C]; split_ifs with h
      · rw [h, coeff_zero_eq_constantCoeff_apply, sub_self, norm_zero]; exact hB
      · rw [sub_zero]; exact hf I) (fun I hI => by
      have : I = 0 := (Finsupp.degree_eq_zero_iff I).1 (by omega)
      rw [this, map_sub, coeff_C, if_pos rfl, coeff_zero_eq_constantCoeff_apply, sub_self])
  simpa using this

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}

def sumLinearOrder (n n' : ℕ) : LinearOrder (Fin n ⊕ Fin n') :=
  LinearOrder.lift' finSumFinEquiv finSumFinEquiv.injective

lemma isRestricted_of_mem_span_expansion (T : SettingWithHull p η n n' j m) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P}
    (hf : f ∈ Submodule.span T.K' (Set.range T.H.ex)) : Desingularization.NonarchimedeanAnalysis.IsRestricted f := by
  induction hf using Submodule.span_induction with
  | mem x hx => obtain ⟨h, rfl⟩ := hx; exact T.H.restr h
  | zero => exact Desingularization.LogResolution.FiberSystems.TranslationComposition.isRestricted_zero
  | add x y _ _ hx hy => exact Desingularization.LogResolution.FiberSystems.TranslationComposition.isRestricted_add hx hy
  | smul a x _ hx => exact Desingularization.LogResolution.FiberSystems.TranslationComposition.isRestricted_smul (a : P) hx

lemma norm_ambientCoords_le_one (hp : 0 < p) (T : UltrametricSetting p η n n' j) (i : Fin n ⊕ Fin n') : ‖(T.ε i : P)‖ ≤ 1 :=
  (T.opbK.2 (fun _ => 0) (fun _ => ⟨0, hp⟩)).2 i

end

end Desingularization.LogResolution.DeckTransformations.ShiftedMonomials
