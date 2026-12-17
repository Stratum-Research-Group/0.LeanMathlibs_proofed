import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ResidueFieldAlgebraMatrix
open MvPolynomial

universe u
noncomputable section
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.SeriesExtensionStalk
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AnalyticFrame

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j)

lemma uniformizer_spec (s : Finset (U.AA ≃+* U.AA)) (h : ∀ δ ∈ s, supNormBound U δ) : ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
    ∀ δ ∈ s, ∀ y : U.AA, (y : P) ∈ U.K' → (δ y : P) ∈ U.K' ∧ ‖(δ y : P) - y‖ ≤ c * ‖(y : P)‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨c, hc0, hc1, hc⟩ := ih fun δ hδ => h δ (Finset.mem_insert_of_mem hδ)
    obtain ⟨c', hc'1, hc'⟩ := h a (Finset.mem_insert_self _ _)
    refine ⟨max c c', le_max_of_le_left hc0, max_lt hc1 hc'1, fun δ hδ y hy => ?_⟩
    rcases Finset.mem_insert.1 hδ with rfl | hδ
    · exact ⟨(hc' y hy).1, (hc' y hy).2.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩
    · exact ⟨(hc δ hδ y hy).1, (hc δ hδ y hy).2.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩

variable (E : Subgroup (U.AA ≃+* U.AA)) (hE : (E : Set (U.AA ≃+* U.AA)).Finite)

def seriesExtensionField : Finset (U.AA ≃+* U.AA) := hE.toFinset

lemma mem_extension {δ : U.AA ≃+* U.AA} : δ ∈ seriesExtensionField U E hE ↔ δ ∈ E := by simp [seriesExtensionField]

def extensionSum (y : U.AA) : U.AA := ∑ δ ∈ seriesExtensionField U E hE, δ y

lemma seriesSum_inv {ε : U.AA ≃+* U.AA} (hε : ε ∈ E) (y : U.AA) :
    ε (extensionSum U E hE y) = extensionSum U E hE y := by
  simp only [extensionSum, map_sum]
  refine Finset.sum_nbij' (fun δ => ε * δ) (fun δ => ε⁻¹ * δ) ?_ ?_ ?_ ?_ ?_
  · intro δ hδ
    rw [mem_extension] at hδ ⊢
    exact E.mul_mem hε hδ
  · intro δ hδ
    rw [mem_extension] at hδ ⊢
    exact E.mul_mem (E.inv_mem hε) hδ
  · intro δ _
    simp
  · intro δ _
    simp
  · intro δ _
    rfl

lemma seriesSum_mul_inv {t : U.AA} (ht : ∀ ε ∈ E, ε t = t) (y : U.AA) :
    extensionSum U E hE (y * t) = extensionSum U E hE y * t := by
  simp only [extensionSum, map_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun δ hδ => by rw [ht δ ((mem_extension U E hE).1 hδ)]

end

section
variable {P : Type u} [NormedField P]

lemma inv_mem_of_close (A : Subring P) (hA : IsClosed (A : Set P)) {t : P} (ht : t ∈ A)
    (h1 : ‖1 - t‖ < 1) :
    t⁻¹ ∈ A := by
  have hs := hasSum_geometric_of_norm_lt_one h1
  rw [sub_sub_cancel] at hs
  refine hA.mem_of_tendsto hs.tendsto_sum_nat (Filter.Eventually.of_forall fun N => ?_)
  exact A.sum_mem fun i _ => A.pow_mem (A.sub_mem A.one_mem ht) _

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.SeriesExtensionStalk
end
