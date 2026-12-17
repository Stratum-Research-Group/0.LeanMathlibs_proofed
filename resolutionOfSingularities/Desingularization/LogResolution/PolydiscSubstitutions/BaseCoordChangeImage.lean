import Desingularization.LogResolution.PurelyInseparableApproximation.DeckTransformation
import Desingularization.LogResolution.ContractionFlows.BaseVariableInclusion
import Desingularization.LogResolution.ContractionFlows.ConstantNormEvaluation
import Desingularization.ReductionOrder.AdmissibleSubst
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BaseCoordinateChange
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations

section
variable {P : Type u} [NormedField P] {n j : ℕ}

lemma coeff_baseToAll_embDomain (hj : j ≤ n) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (d : Fin j →₀ ℕ) :
    coeff (Finsupp.embDomain (BaseChangeConjugation.baseEmbedding hj) d) (baseToAll hj g) = coeff d g := by
  rw [BaseChangeConjugation.baseToAll_eq_rename]
  exact coeff_embDomain_rename _ _ _

lemma hasBoundedCoeffs_of_baseToAll (hj : j ≤ n) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseToAll hj g)) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, fun d => ?_⟩
  rw [← coeff_baseToAll_embDomain hj g d]
  exact hB _

lemma supNorm_baseToAll (hj : j ≤ n) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.supNorm (baseToAll hj g) = Desingularization.NonarchimedeanAnalysis.supNorm g := by
  classical
  have hu := DescendedModel.hasBoundedCoeffs_baseToAll hj hg
  apply le_antisymm
  · refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun I => ?_
    rw [DescendedModel.coeff_baseToAll]
    split_ifs
    · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hg _
    · simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg]
  · refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun d => ?_
    rw [← coeff_baseToAll_embDomain hj g d]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hu _

lemma baseToAll_mul (hj : j ≤ n) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : baseToAll hj (f * g) = baseToAll hj f * baseToAll hj g := by
  simp only [← DescendedModel.baseToAllAlgHom_apply, map_mul]

lemma baseToAll_add (hj : j ≤ n) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : baseToAll hj (f + g) = baseToAll hj f + baseToAll hj g := by
  simp only [← DescendedModel.baseToAllAlgHom_apply, map_add]

lemma baseToAll_sub (hj : j ≤ n) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : baseToAll hj (f - g) = baseToAll hj f - baseToAll hj g := by
  simp only [← DescendedModel.baseToAllAlgHom_apply, map_sub]

lemma baseToAll_one (hj : j ≤ n) : baseToAll hj (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 1 := by
  simp only [← DescendedModel.baseToAllAlgHom_apply, map_one]

lemma baseToAll_zero (hj : j ≤ n) : baseToAll hj (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by
  simp only [← DescendedModel.baseToAllAlgHom_apply, map_zero]

lemma baseToAll_pow (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (e : ℕ) : baseToAll hj (f ^ e) = baseToAll hj f ^ e := by
  simp only [← DescendedModel.baseToAllAlgHom_apply, map_pow]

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
    [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j ≤ n} {κ : QuotientKind}
    (Y : DescentLevel p η t j hj κ)

noncomputable def boundedEvalBaseToAll (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) : P := by
  classical
  exact if h : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseToAll hj g) then Y.ξ ⟨baseToAll hj g, (Y.O_eq _).2 h⟩ else 0

lemma boundedEval_eq_boundedEvalBaseToAll (f : Y.O) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (h : (f : MvPowerSeries (Fin n) Y.P₀) = baseToAll hj g) :
    Y.ξ f = boundedEvalBaseToAll Y g := by
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseToAll hj g) := h ▸ (Y.O_eq _).1 f.2
  rw [boundedEvalBaseToAll, dif_pos hb]
  congr 1
  exact Subtype.ext h

lemma boundedEvalBaseToAll_eq_boundedEval {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    boundedEvalBaseToAll Y g = Y.ξ ⟨baseToAll hj g, (Y.O_eq _).2 (DescendedModel.hasBoundedCoeffs_baseToAll hj hg)⟩ :=
  (boundedEval_eq_boundedEvalBaseToAll Y _ g rfl).symm

lemma norm_boundedEvalBaseToAll {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : ‖boundedEvalBaseToAll Y g‖ = Desingularization.NonarchimedeanAnalysis.supNorm g := by
  rw [boundedEvalBaseToAll_eq_boundedEval Y hg, Y.ξ_iso]
  exact supNorm_baseToAll hj hg

lemma boundedEvalBaseToAll_mul {g g' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (hg' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g') : boundedEvalBaseToAll Y (g * g') = boundedEvalBaseToAll Y g * boundedEvalBaseToAll Y g' := by
  rw [boundedEvalBaseToAll_eq_boundedEval Y hg, boundedEvalBaseToAll_eq_boundedEval Y hg', boundedEvalBaseToAll_eq_boundedEval Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hg hg'), ← map_mul]
  congr 1
  exact Subtype.ext (baseToAll_mul hj g g')

lemma boundedEvalBaseToAll_add {g g' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (hg' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g') : boundedEvalBaseToAll Y (g + g') = boundedEvalBaseToAll Y g + boundedEvalBaseToAll Y g' := by
  rw [boundedEvalBaseToAll_eq_boundedEval Y hg, boundedEvalBaseToAll_eq_boundedEval Y hg', boundedEvalBaseToAll_eq_boundedEval Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add hg hg'), ← RingHom.map_add]
  congr 1
  exact Subtype.ext (baseToAll_add hj g g')

lemma boundedEvalBaseToAll_sub {g g' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (hg' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g') : boundedEvalBaseToAll Y (g - g') = boundedEvalBaseToAll Y g - boundedEvalBaseToAll Y g' := by
  rw [boundedEvalBaseToAll_eq_boundedEval Y hg, boundedEvalBaseToAll_eq_boundedEval Y hg', boundedEvalBaseToAll_eq_boundedEval Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hg hg'), ← RingHom.map_sub]
  congr 1
  exact Subtype.ext (baseToAll_sub hj g g')

lemma boundedEvalBaseToAll_pow {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (e : ℕ) : boundedEvalBaseToAll Y (g ^ e) = boundedEvalBaseToAll Y g ^ e := by
  rw [boundedEvalBaseToAll_eq_boundedEval Y hg, boundedEvalBaseToAll_eq_boundedEval Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hg e), ← map_pow]
  congr 1
  exact Subtype.ext (baseToAll_pow hj g e)

lemma boundedEvalBaseToAll_one : boundedEvalBaseToAll Y (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) = 1 := by
  rw [boundedEvalBaseToAll_eq_boundedEval Y Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one, ← map_one Y.ξ]
  congr 1
  exact Subtype.ext (baseToAll_one hj)

lemma boundedEvalBaseToAll_zero : boundedEvalBaseToAll Y (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) = 0 := by
  rw [boundedEvalBaseToAll_eq_boundedEval Y Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero, ← map_zero Y.ξ]
  congr 1
  exact Subtype.ext (baseToAll_zero hj)

lemma boundedEvalBaseToAll_sum {ι : Type*} (s : Finset ι) (f : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (hf : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f i)) :
    boundedEvalBaseToAll Y (∑ i ∈ s, f i) = ∑ i ∈ s, boundedEvalBaseToAll Y (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [boundedEvalBaseToAll_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      boundedEvalBaseToAll_add Y (hf a) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum s f fun i _ => hf i), ih]

def IsInBaseCoordChangeImage (x : P) : Prop := ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ x = boundedEvalBaseToAll Y (subst Y.w₀ g)

lemma baseCoordChange_hasIntegralCoeffs_constantCoeff_eq_zero : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Y.w₀ m) ∧ constantCoeff (Y.w₀ m) = 0 := Y.st₀.quot.1

lemma isInBaseCoordChangeImage_mul {x y : P} (hx : IsInBaseCoordChangeImage Y x) (hy : IsInBaseCoordChangeImage Y y) : IsInBaseCoordChangeImage Y (x * y) := by
  obtain ⟨g, hg, rfl⟩ := hx
  obtain ⟨g', hg', rfl⟩ := hy
  refine ⟨g * g', Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hg hg', ?_⟩
  rw [subst_mul_of_constantCoeff_eq_zero (fun m => (baseCoordChange_hasIntegralCoeffs_constantCoeff_eq_zero Y m).2), boundedEvalBaseToAll_mul Y (Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_subst (baseCoordChange_hasIntegralCoeffs_constantCoeff_eq_zero Y) hg)
    (Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_subst (baseCoordChange_hasIntegralCoeffs_constantCoeff_eq_zero Y) hg')]

lemma isInBaseCoordChangeImage_one : IsInBaseCoordChangeImage Y (1 : P) :=
  ⟨1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one, by rw [subst_one_of_constantCoeff_eq_zero (fun m => (baseCoordChange_hasIntegralCoeffs_constantCoeff_eq_zero Y m).2), boundedEvalBaseToAll_one]⟩

lemma isInBaseCoordChangeImage_zero : IsInBaseCoordChangeImage Y (0 : P) :=
  ⟨0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero, by rw [subst_zero_of_constantCoeff_eq_zero (fun m => (baseCoordChange_hasIntegralCoeffs_constantCoeff_eq_zero Y m).2), boundedEvalBaseToAll_zero]⟩

lemma isInBaseCoordChangeImage_prod {ι : Type*} (s : Finset ι) (f : ι → P) (hf : ∀ i, IsInBaseCoordChangeImage Y (f i)) : IsInBaseCoordChangeImage Y (∏ i ∈ s, f i) :=
  Finset.prod_induction f (IsInBaseCoordChangeImage Y) (fun _ _ => isInBaseCoordChangeImage_mul Y) (isInBaseCoordChangeImage_one Y) fun i _ => hf i

lemma mem_coeffField_of_isInBaseCoordChangeImage {x : P} (hx : IsInBaseCoordChangeImage Y x) : x ∈ Y.T.K' := by
  obtain ⟨g, hg, rfl⟩ := hx
  have hb := Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_subst (baseCoordChange_hasIntegralCoeffs_constantCoeff_eq_zero Y) hg
  rw [boundedEvalBaseToAll_eq_boundedEval Y hb]
  exact Y.K'_O _ g hg rfl

lemma norm_boundedEvalBaseToAll_subst_le_supNorm {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : ‖boundedEvalBaseToAll Y (subst Y.w₀ g)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm g := by
  rw [norm_boundedEvalBaseToAll Y (Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_subst (baseCoordChange_hasIntegralCoeffs_constantCoeff_eq_zero Y) hg)]
  exact Desingularization.NilpotentDerivations.OrderIdeals.supNorm_subst_le (baseCoordChange_hasIntegralCoeffs_constantCoeff_eq_zero Y) hg

end
end Desingularization.LogResolution.ArtinSchreierFlows.BaseCoordinateChange
