import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.IntegralElements
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.StabilizerSubstitution
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j)

def algebraBaseChange : Matrix (Fin U.M) (Fin U.M) U.K' := fun a l => ⟨U.A a l, U.A_mem a l⟩

def algebraEmbedding (m : Fin U.M) : U.AA := ⟨η (U.h m), U.hL _⟩

lemma ringGenerator_eq (a : Fin U.M) : algebraVariable U a = ∑ m, fieldInclusion U (algebraBaseChange U a m) * algebraEmbedding U m := by
  apply Subtype.ext
  simp only [algebraVariable, U.x_eq a, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, fieldInclusion_coe, algebraBaseChange, algebraEmbedding]

lemma det_fieldMatrix_ne_zero : (algebraBaseChange U).det ≠ 0 := by
  have hT : (algebraBaseChange U).BlockTriangular OrderDual.toDual := by
    intro i l hil
    exact Subtype.ext (U.tri i l hil)
  rw [Matrix.det_of_lowerTriangular _ hT, Finset.prod_ne_zero_iff]
  intro a _ h0
  exact (U.diag a).2 (congrArg Subtype.val h0)

lemma ringBasisElement_eq (m : Fin U.M) : algebraEmbedding U m = ∑ l, fieldInclusion U ((algebraBaseChange U)⁻¹ m l) * algebraVariable U l := by
  have hinv : (algebraBaseChange U)⁻¹ * algebraBaseChange U = 1 := Matrix.nonsing_inv_mul _ (Ne.isUnit (det_fieldMatrix_ne_zero U))
  apply Subtype.ext
  simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, fieldInclusion_coe]
  simp only [algebraVariable, U.x_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ k : Fin U.M, ∑ l, (((algebraBaseChange U)⁻¹ m l : U.K') : P) * (U.A l k * η (U.h k)) =
      ((((algebraBaseChange U)⁻¹ * algebraBaseChange U) m k : U.K') : P) * η (U.h k) := by
    intro k
    rw [Matrix.mul_apply, ← Subfield.coe_subtype, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul]; simp only [Subfield.coe_subtype, algebraBaseChange]; ring
  simp only [h1, hinv, Matrix.one_apply]
  rw [Finset.sum_eq_single m (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp [algebraEmbedding]

lemma ringEmbedding_linearIndependent {D : Fin U.M → U.O} (h : ∑ m, U.jO (D m) * U.jA (algebraEmbedding U m) = 0) : D = 0 := by
  set B := (algebraBaseChange U)⁻¹
  have hinv : B * algebraBaseChange U = 1 := Matrix.nonsing_inv_mul _ (Ne.isUnit (det_fieldMatrix_ne_zero U))
  have h2 : ∑ l, U.jO (∑ m, D m * U.taylorExpansion (B m l)) * U.jA (algebraVariable U l) = 0 := by
    rw [← h]
    simp only [ringBasisElement_eq U, map_sum, map_mul, ringEmbedding_fieldInclusion, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hz : ∀ l, ∑ m, D m * U.taylorExpansion (B m l) = 0 := by
    have := (U.orthO U.M (algebraVariable U) (fun a => (U.aff.1 a).2) (fun c hc a => U.orth c hc a)
      (fun l => ∑ m, D m * U.taylorExpansion (B m l)) 0 le_rfl).1 (by rw [h2, norm_zero])
    intro l
    have hs := le_antisymm (this l) (supNorm_nonneg _)
    exact Subtype.ext (by simpa using eq_zero_of_supNorm_eq_zero (isBounded_of_integers U _) hs)
  funext k
  have e : D k = ∑ l, (∑ m, D m * U.taylorExpansion (B m l)) * U.taylorExpansion (algebraBaseChange U l k) := by
    simp only [Finset.sum_mul, mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← map_sum]
    have : ∀ m, ∑ l, B m l * algebraBaseChange U l k = (1 : Matrix (Fin U.M) (Fin U.M) U.K') m k := by
      intro m; rw [← hinv, Matrix.mul_apply]
    simp only [this, Matrix.one_apply]
    rw [Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [e]; simp [hz]

variable (H : U.OO ≃+* U.OO)
  (hT : ∀ a : U.K', ∃ c : U.O, U.jO c = H (U.jO (U.taylorExpansion a)) ∧ supNorm (c : series j P) = ‖(a : P)‖)
  {h : P ≃ₐ[k] P} {σ : Fin j → series j P}

lemma theta_relation (hact : U.IsAction h H σ) (Θ : Matrix (Fin U.M) (Fin U.M) U.O)
    (hΘ : ∀ a, H (U.jA (algebraVariable U a)) = ∑ l, U.jO (Θ a l) * U.jA (algebraVariable U l)) (a m : Fin U.M) :
    ∑ l, Θ a l * U.taylorExpansion (algebraBaseChange U l m) = seriesTruncation U H hT (algebraBaseChange U a m) := by
  have hfix : ∀ m, H (U.jA (algebraEmbedding U m)) = U.jA (algebraEmbedding U m) := fun m => hact.2.1 (U.h m)
  have h1 : H (U.jA (algebraVariable U a)) = ∑ m, U.jO (seriesTruncation U H hT (algebraBaseChange U a m)) * U.jA (algebraEmbedding U m) := by
    rw [ringGenerator_eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, map_mul, ringEmbedding_fieldInclusion, hfix, integersEmbedding_truncatedTaylor]
  have h2 : H (U.jA (algebraVariable U a)) = ∑ m, U.jO (∑ l, Θ a l * U.taylorExpansion (algebraBaseChange U l m)) * U.jA (algebraEmbedding U m) := by
    rw [hΘ]
    simp only [ringGenerator_eq U, map_sum, map_mul, ringEmbedding_fieldInclusion, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hD := ringEmbedding_linearIndependent U (D := fun m => seriesTruncation U H hT (algebraBaseChange U a m) - ∑ l, Θ a l * U.taylorExpansion (algebraBaseChange U l m))
    (by simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← h1, ← h2, sub_self])
  have := congrFun hD m
  simp only [Pi.zero_apply, sub_eq_zero] at this
  exact this.symm

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.StabilizerSubstitution
