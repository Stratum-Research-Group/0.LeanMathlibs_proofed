import Desingularization.SemistableReduction.OrthonormalFrames.DeckTransformations
import Desingularization.SemistableReduction.PthRootSeries.ExtendVars
import Desingularization.SemistableReduction.PthRootSeries.BaseEmbedding
import Desingularization.ReductionOrder.AdmissibleSubst
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ExtendVarsEvaluation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AffinoidFrames

section
variable {P : Type u} [NormedField P] {n j : ℕ}

lemma coeff_extendVars_embDomain (hj : j ≤ n) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (d : Fin j →₀ ℕ) :
    coeff (Finsupp.embDomain (BaseChangeJacobian.baseEmbedding hj) d) (extendVars hj g) = coeff d g := by
  rw [BaseChangeJacobian.extendVars_eq_rename]
  exact coeff_embDomain_rename _ _ _

lemma isBdd_of_isBdd_extendVars (hj : j ≤ n) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (extendVars hj g)) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, fun d => ?_⟩
  rw [← coeff_extendVars_embDomain hj g d]
  exact hB _

lemma supN_extendVars (hj : j ≤ n) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.supNorm (extendVars hj g) = Desingularization.NonarchimedeanAnalysis.supNorm g := by
  classical
  have hu := BaseFiberDescent.isBdd_extendVars hj hg
  apply le_antisymm
  · refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun I => ?_
    rw [BaseFiberDescent.coeff_extendVars]
    split_ifs
    · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hg _
    · simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg]
  · refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun d => ?_
    rw [← coeff_extendVars_embDomain hj g d]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hu _

lemma extendVars_mul (hj : j ≤ n) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : extendVars hj (f * g) = extendVars hj f * extendVars hj g := by
  simp only [← BaseFiberDescent.extendVarsAlgHom_apply, map_mul]

lemma extendVars_add (hj : j ≤ n) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : extendVars hj (f + g) = extendVars hj f + extendVars hj g := by
  simp only [← BaseFiberDescent.extendVarsAlgHom_apply, map_add]

lemma extendVars_sub (hj : j ≤ n) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : extendVars hj (f - g) = extendVars hj f - extendVars hj g := by
  simp only [← BaseFiberDescent.extendVarsAlgHom_apply, map_sub]

lemma extendVars_one (hj : j ≤ n) : extendVars hj (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 1 := by
  simp only [← BaseFiberDescent.extendVarsAlgHom_apply, map_one]

lemma extendVars_zero (hj : j ≤ n) : extendVars hj (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by
  simp only [← BaseFiberDescent.extendVarsAlgHom_apply, map_zero]

lemma extendVars_pow (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (e : ℕ) : extendVars hj (f ^ e) = extendVars hj f ^ e := by
  simp only [← BaseFiberDescent.extendVarsAlgHom_apply, map_pow]

end

section
variable {P : Type u} [NormedField P] {j : ℕ} {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

lemma subst_mul_of_constantCoeff_eq_zero (hw : ∀ m, constantCoeff (w m) = 0) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    subst w (f * g) = subst w f * subst w g := by
  have hs := Desingularization.NilpotentDerivations.OrderIdeals.hasSubst_of_constantCoeff_eq_zero hw
  simp only [← MvPowerSeries.substAlgHom_apply hs, map_mul]

lemma subst_one_of_constantCoeff_eq_zero (hw : ∀ m, constantCoeff (w m) = 0) : subst w (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 1 := by
  have hs := Desingularization.NilpotentDerivations.OrderIdeals.hasSubst_of_constantCoeff_eq_zero hw
  simp only [← MvPowerSeries.substAlgHom_apply hs, map_one]

lemma subst_zero_of_constantCoeff_eq_zero (hw : ∀ m, constantCoeff (w m) = 0) : subst w (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by
  have hs := Desingularization.NilpotentDerivations.OrderIdeals.hasSubst_of_constantCoeff_eq_zero hw
  simp only [← MvPowerSeries.substAlgHom_apply hs, map_zero]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j ≤ n} {κ : DiscQuotientKind}
    (Y : LevelData p η t j hj κ)

noncomputable def evaluationExtendVars (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) : P := by
  classical
  exact if h : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (extendVars hj g) then Y.ξ ⟨extendVars hj g, (Y.O_eq _).2 h⟩ else 0

lemma seriesEvaluation_eq_evaluationExtendVars (f : Y.O) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (h : (f : MvPowerSeries (Fin n) Y.P₀) = extendVars hj g) :
    Y.ξ f = evaluationExtendVars Y g := by
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (extendVars hj g) := h ▸ (Y.O_eq _).1 f.2
  rw [evaluationExtendVars, dif_pos hb]
  congr 1
  exact Subtype.ext h

lemma evaluationExtendVars_eq_seriesEvaluation {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    evaluationExtendVars Y g = Y.ξ ⟨extendVars hj g, (Y.O_eq _).2 (BaseFiberDescent.isBdd_extendVars hj hg)⟩ :=
  (seriesEvaluation_eq_evaluationExtendVars Y _ g rfl).symm

lemma norm_evaluationExtendVars {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : ‖evaluationExtendVars Y g‖ = Desingularization.NonarchimedeanAnalysis.supNorm g := by
  rw [evaluationExtendVars_eq_seriesEvaluation Y hg, Y.ξ_iso]
  exact supN_extendVars hj hg

lemma evaluationExtendVars_mul {g g' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (hg' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g') : evaluationExtendVars Y (g * g') = evaluationExtendVars Y g * evaluationExtendVars Y g' := by
  rw [evaluationExtendVars_eq_seriesEvaluation Y hg, evaluationExtendVars_eq_seriesEvaluation Y hg', evaluationExtendVars_eq_seriesEvaluation Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hg hg'), ← map_mul]
  congr 1
  exact Subtype.ext (extendVars_mul hj g g')

lemma evaluationExtendVars_add {g g' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (hg' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g') : evaluationExtendVars Y (g + g') = evaluationExtendVars Y g + evaluationExtendVars Y g' := by
  rw [evaluationExtendVars_eq_seriesEvaluation Y hg, evaluationExtendVars_eq_seriesEvaluation Y hg', evaluationExtendVars_eq_seriesEvaluation Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add hg hg'), ← RingHom.map_add]
  congr 1
  exact Subtype.ext (extendVars_add hj g g')

lemma evaluationExtendVars_sub {g g' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (hg' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g') : evaluationExtendVars Y (g - g') = evaluationExtendVars Y g - evaluationExtendVars Y g' := by
  rw [evaluationExtendVars_eq_seriesEvaluation Y hg, evaluationExtendVars_eq_seriesEvaluation Y hg', evaluationExtendVars_eq_seriesEvaluation Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hg hg'), ← RingHom.map_sub]
  congr 1
  exact Subtype.ext (extendVars_sub hj g g')

lemma evaluationExtendVars_pow {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (e : ℕ) : evaluationExtendVars Y (g ^ e) = evaluationExtendVars Y g ^ e := by
  rw [evaluationExtendVars_eq_seriesEvaluation Y hg, evaluationExtendVars_eq_seriesEvaluation Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hg e), ← map_pow]
  congr 1
  exact Subtype.ext (extendVars_pow hj g e)

lemma evaluationExtendVars_one : evaluationExtendVars Y (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) = 1 := by
  rw [evaluationExtendVars_eq_seriesEvaluation Y Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one, ← map_one Y.ξ]
  congr 1
  exact Subtype.ext (extendVars_one hj)

lemma evaluationExtendVars_zero : evaluationExtendVars Y (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) = 0 := by
  rw [evaluationExtendVars_eq_seriesEvaluation Y Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero, ← map_zero Y.ξ]
  congr 1
  exact Subtype.ext (extendVars_zero hj)

lemma evaluationExtendVars_sum {ι : Type*} (s : Finset ι) (f : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (hf : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f i)) :
    evaluationExtendVars Y (∑ i ∈ s, f i) = ∑ i ∈ s, evaluationExtendVars Y (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evaluationExtendVars_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      evaluationExtendVars_add Y (hf a) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum s f fun i _ => hf i), ih]

def MemEvaluatedInitialSubst (x : P) : Prop := ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ x = evaluationExtendVars Y (subst Y.w₀ g)

lemma initialLevelSeries_isInt_and_constantCoeff_eq_zero : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Y.w₀ m) ∧ constantCoeff (Y.w₀ m) = 0 := Y.st₀.quot.1

lemma memEvaluatedInitialSubst_mul {x y : P} (hx : MemEvaluatedInitialSubst Y x) (hy : MemEvaluatedInitialSubst Y y) : MemEvaluatedInitialSubst Y (x * y) := by
  obtain ⟨g, hg, rfl⟩ := hx
  obtain ⟨g', hg', rfl⟩ := hy
  refine ⟨g * g', Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hg hg', ?_⟩
  rw [subst_mul_of_constantCoeff_eq_zero (fun m => (initialLevelSeries_isInt_and_constantCoeff_eq_zero Y m).2), evaluationExtendVars_mul Y (Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_subst (initialLevelSeries_isInt_and_constantCoeff_eq_zero Y) hg)
    (Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_subst (initialLevelSeries_isInt_and_constantCoeff_eq_zero Y) hg')]

lemma memEvaluatedInitialSubst_one : MemEvaluatedInitialSubst Y (1 : P) :=
  ⟨1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one, by rw [subst_one_of_constantCoeff_eq_zero (fun m => (initialLevelSeries_isInt_and_constantCoeff_eq_zero Y m).2), evaluationExtendVars_one]⟩

lemma memEvaluatedInitialSubst_zero : MemEvaluatedInitialSubst Y (0 : P) :=
  ⟨0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero, by rw [subst_zero_of_constantCoeff_eq_zero (fun m => (initialLevelSeries_isInt_and_constantCoeff_eq_zero Y m).2), evaluationExtendVars_zero]⟩

lemma memEvaluatedInitialSubst_prod {ι : Type*} (s : Finset ι) (f : ι → P) (hf : ∀ i, MemEvaluatedInitialSubst Y (f i)) : MemEvaluatedInitialSubst Y (∏ i ∈ s, f i) :=
  Finset.prod_induction f (MemEvaluatedInitialSubst Y) (fun _ _ => memEvaluatedInitialSubst_mul Y) (memEvaluatedInitialSubst_one Y) fun i _ => hf i

lemma mem_coeffField_of_memEvaluatedInitialSubst {x : P} (hx : MemEvaluatedInitialSubst Y x) : x ∈ Y.T.K' := by
  obtain ⟨g, hg, rfl⟩ := hx
  have hb := Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_subst (initialLevelSeries_isInt_and_constantCoeff_eq_zero Y) hg
  rw [evaluationExtendVars_eq_seriesEvaluation Y hb]
  exact Y.K'_O _ g hg rfl

lemma norm_evaluationExtendVars_subst_initialLevelSeries_le {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : ‖evaluationExtendVars Y (subst Y.w₀ g)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm g := by
  rw [norm_evaluationExtendVars Y (Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_subst (initialLevelSeries_isInt_and_constantCoeff_eq_zero Y) hg)]
  exact Desingularization.NilpotentDerivations.OrderIdeals.supNorm_subst_le (initialLevelSeries_isInt_and_constantCoeff_eq_zero Y) hg

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.ExtendVarsEvaluation
