import Mathlib
import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.IndexDecrease
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkingSubdivision
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.FiniteConeMembership

namespace Desingularization.SemistableReduction.RationalConeComplexes

theorem sum_smul_mem_intSpan {r : ℕ} (T : Finset (RatVec r)) (y : RatVec r → ℚ) (hy : ∀ b ∈ T, IsIntegerRat (y b)) :
    ∑ b ∈ T, y b • b ∈ intSpan T := by
  refine AddSubgroup.sum_mem _ (fun b hb => ?_)
  obtain ⟨k, hk⟩ := hy b hb
  rw [hk, Int.cast_smul_eq_zsmul]
  exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure hb) k

theorem isIntegral_of_mem_intSpan {r : ℕ} {T : Finset (RatVec r)} (hT : ∀ b ∈ T, IsIntegral b) {p : RatVec r}
    (hp : p ∈ intSpan T) : IsIntegral p := by
  induction hp using AddSubgroup.closure_induction with
  | mem x hx => exact hT x hx
  | zero => exact fun k => ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    intro k
    obtain ⟨a, ha⟩ := hx k
    obtain ⟨b, hb⟩ := hy k
    exact ⟨a + b, by simp [ha, hb]⟩
  | neg x _ hx =>
    intro k
    obtain ⟨a, ha⟩ := hx k
    exact ⟨-a, by simp [ha]⟩

theorem mem_ratSpan_of_mem_intSpan {r : ℕ} {S : Finset (RatVec r)} {p : RatVec r} (hp : p ∈ intSpan S) : p ∈ ratSpan S :=
  (AddSubgroup.closure_le (ratSpan S).toAddSubgroup).2 (fun _ ha => Submodule.subset_span ha) hp

theorem mem_ratSpan_of_mem_halfOpenBox {r : ℕ} {S : Finset (RatVec r)} {x : RatVec r} (hx : x ∈ halfOpenBox S) : x ∈ ratSpan S := by
  obtain ⟨a, -, rfl⟩ := hx
  exact Submodule.sum_mem _ (fun v hv => Submodule.smul_mem _ _ (Submodule.subset_span hv))

theorem finiteCone_subset_finiteCone_of_mem {r : ℕ} {S T : Finset (RatVec r)} (h : ∀ v ∈ S, v ∈ finiteCone T) : finiteCone S ⊆ finiteCone T := by
  rintro x ⟨a, ha, rfl⟩
  exact sum_smul_mem_finiteCone S T (fun v => v) h a ha

theorem zero_mem_finiteCone_self {r : ℕ} (T : Finset (RatVec r)) : (0 : RatVec r) ∈ finiteCone T :=
  ⟨0, fun _ => le_rfl, by simp⟩

theorem intSpan_le_of_forall_mem {r : ℕ} {S T : Finset (RatVec r)} (h : ∀ a ∈ S, a ∈ intSpan T) : intSpan S ≤ intSpan T :=
  (AddSubgroup.closure_le _).2 h

theorem exists_int_coeffs_sum_eq_of_mem_intSpan {r : ℕ} {T : Finset (RatVec r)} {p : RatVec r} (hp : p ∈ intSpan T) :
    ∃ k : RatVec r → ℤ, p = ∑ v ∈ T, (k v : ℚ) • v := by
  induction hp using AddSubgroup.closure_induction with
  | mem x hx =>
    refine ⟨fun v => if v = x then 1 else 0, ?_⟩
    have hx' : x ∈ T := hx
    simp [apply_ite (Int.cast : ℤ → ℚ), ite_smul, hx']
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨k', hk'⟩ := hy
    exact ⟨k + k', by simp [hk, hk', add_smul, Finset.sum_add_distrib]⟩
  | neg x _ hx =>
    obtain ⟨k, hk⟩ := hx
    exact ⟨-k, by simp [hk, neg_smul, Finset.sum_neg_distrib]⟩

theorem eq_zero_of_sum_smul_eq_zero {r : ℕ} {ω : Finset (RatVec r)} (h : IsLinearIndep ω) (f : RatVec r → ℚ)
    (hf : ∑ v ∈ ω, f v • v = 0) : ∀ v ∈ ω, f v = 0 :=
  (linearIndepOn_finset_iff.1 h) f (by simpa using hf)

theorem sum_image_smul_eq_map_sum {r r' : ℕ} (f : RatVec r →ₗ[ℚ] RatVec r') (hf : Function.Injective f)
    (S : Finset (RatVec r)) (c : RatVec r' → ℚ) :
    ∑ u ∈ S.image f, c u • u = f (∑ v ∈ S, c (f v) • v) := by
  rw [Finset.sum_image (fun x _ y _ h => hf h), map_sum]
  simp [map_smul]

theorem mem_halfOpenBox_of_subset {r : ℕ} {S T : Finset (RatVec r)} (h : S ⊆ T) {x : RatVec r} (hx : x ∈ halfOpenBox S) :
    x ∈ halfOpenBox T := by
  obtain ⟨a, ha, rfl⟩ := hx
  refine ⟨fun v => if v ∈ S then a v else 0, fun v => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact ha v
    · exact ⟨le_rfl, one_pos⟩
  · rw [← Finset.sum_subset h (fun v _ hv => by simp [hv])]
    exact Finset.sum_congr rfl (fun v hv => by simp [hv])

end Desingularization.SemistableReduction.RationalConeComplexes
