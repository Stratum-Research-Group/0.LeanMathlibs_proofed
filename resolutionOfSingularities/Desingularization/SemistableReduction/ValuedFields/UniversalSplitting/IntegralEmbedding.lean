import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.ChartData
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.EmbeddingKernel
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.RestrictToVars
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.SupNormSubstitution
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.OrthogonalEmbedding
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {P : Type u} [NormedField P] {n j : ℕ}

lemma coeff_embed (hj : j ≤ n) (g : series j P) (d : Fin j →₀ ℕ) :
    coeff (Finsupp.embDomain (JacobianInverse.baseEmbedding hj) d) (chartLift hj g) = coeff d g := by
  rw [JacobianInverse.lift_eq]; exact coeff_embDomain_rename _ _ _

lemma hasBoundedCoeffs_of_embed (hj : j ≤ n) {g : series j P} (h : IsBounded (chartLift hj g)) : IsBounded g := by
  obtain ⟨B, hB⟩ := h
  exact ⟨B, fun d => by rw [← coeff_embed hj g d]; exact hB _⟩

lemma supNorm_embed (hj : j ≤ n) {g : series j P} (hg : IsBounded g) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (chartLift hj g) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g := by
  classical
  have hu := ComparisonSubstitution.hasBoundedCoeffs_embed hj hg
  apply le_antisymm
  · refine supNorm_le (supNorm_nonneg _) fun I => ?_
    rw [ComparisonSubstitution.coeff_embed]; split_ifs
    · exact norm_coeff_le_supNorm hg _
    · simp [supNorm_nonneg]
  · refine supNorm_le (supNorm_nonneg _) fun d => ?_
    rw [← coeff_embed hj g d]; exact norm_coeff_le_supNorm hu _

lemma embed_mul (hj : j ≤ n) (f g : series j P) : chartLift hj (f * g) = chartLift hj f * chartLift hj g := by
  simp only [← ComparisonSubstitution.embedHom_apply, map_mul]
lemma embed_add (hj : j ≤ n) (f g : series j P) : chartLift hj (f + g) = chartLift hj f + chartLift hj g := by
  simp only [← ComparisonSubstitution.embedHom_apply, map_add]
lemma embed_sub (hj : j ≤ n) (f g : series j P) : chartLift hj (f - g) = chartLift hj f - chartLift hj g := by
  simp only [← ComparisonSubstitution.embedHom_apply, map_sub]
lemma embed_one (hj : j ≤ n) : chartLift hj (1 : series j P) = 1 := by
  simp only [← ComparisonSubstitution.embedHom_apply, map_one]
lemma embed_zero (hj : j ≤ n) : chartLift hj (0 : series j P) = 0 := by
  simp only [← ComparisonSubstitution.embedHom_apply, map_zero]
lemma embed_pow (hj : j ≤ n) (f : series j P) (e : ℕ) : chartLift hj (f ^ e) = chartLift hj f ^ e := by
  simp only [← ComparisonSubstitution.embedHom_apply, map_pow]
end

section
variable {P : Type u} [NormedField P] {j : ℕ} {w : Fin j → series j P}

lemma subst_mul (hw : ∀ m, constantCoeff (w m) = 0) (f g : series j P) :
    subst w (f * g) = subst w f * subst w g := by
  have hs := InitialFormDecomposition.hasSubst_C hw
  simp only [← substAlgHom_apply hs, map_mul]
lemma subst_one (hw : ∀ m, constantCoeff (w m) = 0) : subst w (1 : series j P) = 1 := by
  have hs := InitialFormDecomposition.hasSubst_C hw
  simp only [← substAlgHom_apply hs, map_one]
lemma subst_zero (hw : ∀ m, constantCoeff (w m) = 0) : subst w (0 : series j P) = 0 := by
  have hs := InitialFormDecomposition.hasSubst_C hw
  simp only [← substAlgHom_apply hs, map_zero]
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j ≤ n} {κ : ExtensionKind}
    (Y : ChartDatum p η t j hj κ)

noncomputable def unitCoordinate (g : series j Y.P₀) : P := by
  classical
  exact if h : IsBounded (chartLift hj g) then Y.ξ ⟨chartLift hj g, (Y.O_eq _).2 h⟩ else 0

lemma evalVar_of (f : Y.O) (g : series j Y.P₀) (h : (f : MvPowerSeries (Fin n) Y.P₀) = chartLift hj g) :
    Y.ξ f = unitCoordinate Y g := by
  have hb : IsBounded (chartLift hj g) := h ▸ (Y.O_eq _).1 f.2
  rw [unitCoordinate, dif_pos hb]; congr 1; exact Subtype.ext h

lemma evalVar_eq {g : series j Y.P₀} (hg : IsBounded g) :
    unitCoordinate Y g = Y.ξ ⟨chartLift hj g, (Y.O_eq _).2 (ComparisonSubstitution.hasBoundedCoeffs_embed hj hg)⟩ := (evalVar_of Y _ g rfl).symm

lemma norm_evalVar {g : series j Y.P₀} (hg : IsBounded g) : ‖unitCoordinate Y g‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g := by
  rw [evalVar_eq Y hg, Y.ξ_iso]; exact supNorm_embed hj hg

lemma evalVar_mul {g g' : series j Y.P₀} (hg : IsBounded g) (hg' : IsBounded g') : unitCoordinate Y (g * g') = unitCoordinate Y g * unitCoordinate Y g' := by
  rw [evalVar_eq Y hg, evalVar_eq Y hg', evalVar_eq Y (hasBoundedCoeffs_mul hg hg'), ← map_mul]
  congr 1; exact Subtype.ext (embed_mul hj g g')

lemma evalVar_add {g g' : series j Y.P₀} (hg : IsBounded g) (hg' : IsBounded g') : unitCoordinate Y (g + g') = unitCoordinate Y g + unitCoordinate Y g' := by
  rw [evalVar_eq Y hg, evalVar_eq Y hg', evalVar_eq Y (hasBoundedCoeffs_add hg hg'), ← RingHom.map_add]
  congr 1; exact Subtype.ext (embed_add hj g g')

lemma evalVar_sub {g g' : series j Y.P₀} (hg : IsBounded g) (hg' : IsBounded g') : unitCoordinate Y (g - g') = unitCoordinate Y g - unitCoordinate Y g' := by
  rw [evalVar_eq Y hg, evalVar_eq Y hg', evalVar_eq Y (hasBoundedCoeffs_sub hg hg'), ← RingHom.map_sub]
  congr 1; exact Subtype.ext (embed_sub hj g g')

lemma evalVar_pow {g : series j Y.P₀} (hg : IsBounded g) (e : ℕ) : unitCoordinate Y (g ^ e) = unitCoordinate Y g ^ e := by
  rw [evalVar_eq Y hg, evalVar_eq Y (hasBoundedCoeffs_pow hg e), ← map_pow]
  congr 1; exact Subtype.ext (embed_pow hj g e)

lemma evalVar_one : unitCoordinate Y (1 : series j Y.P₀) = 1 := by
  rw [evalVar_eq Y hasBoundedCoeffs_one, ← map_one Y.ξ]
  congr 1; exact Subtype.ext (embed_one hj)

lemma evalVar_zero : unitCoordinate Y (0 : series j Y.P₀) = 0 := by
  rw [evalVar_eq Y hasBoundedCoeffs_zero, ← map_zero Y.ξ]
  congr 1; exact Subtype.ext (embed_zero hj)

lemma evalVar_sum {ι : Type*} (s : Finset ι) (f : ι → series j Y.P₀) (hf : ∀ i, IsBounded (f i)) :
    unitCoordinate Y (∑ i ∈ s, f i) = ∑ i ∈ s, unitCoordinate Y (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalVar_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, evalVar_add Y (hf a) (hasBoundedCoeffs_sum s f fun i _ => hf i), ih]

def IntegralElements (x : P) : Prop := ∃ g : series j Y.P₀, IsBounded g ∧ x = unitCoordinate Y (subst Y.w₀ g)

lemma weight_at_zero : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (Y.w₀ m) ∧ constantCoeff (Y.w₀ m) = 0 := Y.st₀.quot.1

lemma mul_mem_valuationRing {x y : P} (hx : IntegralElements Y x) (hy : IntegralElements Y y) : IntegralElements Y (x * y) := by
  obtain ⟨g, hg, rfl⟩ := hx
  obtain ⟨g', hg', rfl⟩ := hy
  refine ⟨g * g', hasBoundedCoeffs_mul hg hg', ?_⟩
  rw [subst_mul (fun m => (weight_at_zero Y m).2), evalVar_mul Y (InitialFormDecomposition.isBounded_subst (weight_at_zero Y) hg)
    (InitialFormDecomposition.isBounded_subst (weight_at_zero Y) hg')]

lemma one_mem_valuationRing : IntegralElements Y (1 : P) := ⟨1, hasBoundedCoeffs_one, by rw [subst_one (fun m => (weight_at_zero Y m).2), evalVar_one]⟩

lemma zero_mem_valuationRing : IntegralElements Y (0 : P) := ⟨0, hasBoundedCoeffs_zero, by rw [subst_zero (fun m => (weight_at_zero Y m).2), evalVar_zero]⟩

lemma prod_mem_valuationRing {ι : Type*} (s : Finset ι) (f : ι → P) (hf : ∀ i, IntegralElements Y (f i)) : IntegralElements Y (∏ i ∈ s, f i) :=
  Finset.prod_induction f (IntegralElements Y) (fun _ _ => mul_mem_valuationRing Y) (one_mem_valuationRing Y) fun i _ => hf i

lemma algebraMap_mem_valuationRing {x : P} (hx : IntegralElements Y x) : x ∈ Y.T.K' := by
  obtain ⟨g, hg, rfl⟩ := hx
  have hb := InitialFormDecomposition.isBounded_subst (weight_at_zero Y) hg
  rw [evalVar_eq Y hb]; exact Y.K'_O _ g hg rfl

lemma norm_le_one_of_mem_valuationRing {g : series j Y.P₀} (hg : IsBounded g) : ‖unitCoordinate Y (subst Y.w₀ g)‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g := by
  rw [norm_evalVar Y (InitialFormDecomposition.isBounded_subst (weight_at_zero Y) hg)]; exact InitialFormDecomposition.supNorm_subst_le (weight_at_zero Y) hg

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.OrthogonalEmbedding
