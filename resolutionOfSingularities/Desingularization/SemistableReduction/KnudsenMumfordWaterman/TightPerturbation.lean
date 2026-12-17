import Mathlib
import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeCoordinates

namespace Desingularization.SemistableReduction.RationalConeComplexes

theorem sum_ite_mem_mul_eq_sum {r : ℕ} {S T : Finset (RatVec r)} (h : S ⊆ T) (a w : RatVec r → ℚ) :
    ∑ v ∈ T, (if v ∈ S then a v else 0) * w v = ∑ v ∈ S, a v * w v := by
  symm
  calc ∑ v ∈ S, a v * w v = ∑ v ∈ S, (if v ∈ S then a v else 0) * w v :=
        Finset.sum_congr rfl fun v hv => by rw [if_pos hv]
    _ = _ := Finset.sum_subset h fun v _ hv => by rw [if_neg hv, zero_mul]

theorem exists_pos_forall_of_exists_pos_of_mono {ι : Type*} [DecidableEq ι] (F : Finset ι) (P : ι → ℚ → Prop)
    (hP : ∀ i ∈ F, ∃ δ : ℚ, 0 < δ ∧ P i δ) (hmono : ∀ i δ δ', δ' ≤ δ → P i δ → P i δ') :
    ∃ δ : ℚ, 0 < δ ∧ ∀ i ∈ F, P i δ := by
  induction F using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert x F hx ih =>
    obtain ⟨ε, hε, h⟩ := ih (fun i hi => hP i (Finset.mem_insert_of_mem hi))
    obtain ⟨δx, hδx, hx'⟩ := hP x (Finset.mem_insert_self _ _)
    refine ⟨min ε δx, lt_min hε hδx, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hmono _ _ _ (min_le_right _ _) hx'
    · exact hmono _ _ _ (min_le_left _ _) (h i hi)

theorem exists_pos_forall_near_not_isTight {r : ℕ} (h20 : NotTightOfSmallerCombination) {B S : Finset (RatVec r)} {g : RatVec r → ℚ}
    {D : Finset (Finset (RatVec r))} (hD : ∀ C ∈ D, ∃ m, IsContactSet B g m C)
    (hcov : ∀ p ∈ finiteCone B, ∃ C ∈ D, p ∈ finiteCone C) (hSB : S ⊆ B) (hS : ∀ C ∈ D, ¬ S ⊆ C) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ g' : RatVec r → ℚ, (∀ a ∈ B, |g' a - g a| ≤ δ) → ¬ IsTight B g' S := by
  classical
  have hb : (∑ a ∈ S, (1 : ℚ) • a) ∈ finiteCone B :=
    ⟨fun v => if v ∈ S then 1 else 0, fun v => by
      show (0 : ℚ) ≤ (if v ∈ S then 1 else 0)
      split_ifs <;> norm_num, (sum_ite_mem_smul_eq_sum hSB _).symm⟩
  obtain ⟨C, hCD, lam, hlam, hbC⟩ := hcov _ hb
  obtain ⟨m, hm, hCm⟩ := hD C hCD
  have hCB : C ⊆ B := fun v hv => ((hCm v).mp hv).1
  obtain ⟨a0, ha0S, ha0C⟩ := Finset.not_subset.mp (hS C hCD)
  have e1 : m (∑ a ∈ S, (1 : ℚ) • a) = ∑ a ∈ S, m a := by
    rw [map_sum]; exact Finset.sum_congr rfl fun a _ => by rw [one_smul]
  have e2 : m (∑ a ∈ C, lam a • a) = ∑ a ∈ C, lam a * g a := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [map_smul, smul_eq_mul, ((hCm a).mp ha).2]
  rw [hbC] at e1
  have hlt : ∑ a ∈ S, g a < ∑ a ∈ S, m a := by
    refine Finset.sum_lt_sum (fun a ha => hm a (hSB ha)) ⟨a0, ha0S, ?_⟩
    refine lt_of_le_of_ne (hm a0 (hSB ha0S)) fun h => ha0C ((hCm a0).mpr ⟨hSB ha0S, h.symm⟩)
  set Δ := ∑ a ∈ C, lam a * g a - ∑ a ∈ S, g a with hΔ
  have hΔpos : 0 < Δ := by rw [hΔ]; linarith
  set Λ := ∑ a ∈ C, lam a with hΛ
  have hΛ0 : 0 ≤ Λ := Finset.sum_nonneg fun a _ => hlam a
  have hden : (0 : ℚ) < S.card + Λ + 1 := by positivity
  refine ⟨Δ / (S.card + Λ + 1), div_pos hΔpos hden, fun g' hg' hT => ?_⟩
  set δ := Δ / (S.card + Λ + 1) with hδ
  have hδ0 : 0 < δ := div_pos hΔpos hden
  have hδΔ : δ * (S.card + Λ + 1) = Δ := div_mul_cancel₀ _ hden.ne'
  have s1 : ∑ a ∈ S, g' a ≤ ∑ a ∈ S, g a + S.card * δ := by
    have : ∑ a ∈ S, g' a ≤ ∑ a ∈ S, (g a + δ) := Finset.sum_le_sum fun a ha => by
      have := (abs_le.mp (hg' a (hSB ha))).2; linarith
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at this
    exact this
  have s2 : ∑ a ∈ C, lam a * g a - Λ * δ ≤ ∑ a ∈ C, lam a * g' a := by
    have : ∑ a ∈ C, lam a * (g a - δ) ≤ ∑ a ∈ C, lam a * g' a := Finset.sum_le_sum fun a ha => by
      have := (abs_le.mp (hg' a (hCB ha))).1
      exact mul_le_mul_of_nonneg_left (by linarith) (hlam a)
    have e : ∑ a ∈ C, lam a * (g a - δ) = ∑ a ∈ C, lam a * g a - Λ * δ := by
      rw [hΛ, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    linarith
  have hineq : ∑ a ∈ S, (fun _ => (1 : ℚ)) a * g' a <
      ∑ a ∈ B, (fun v => if v ∈ C then lam v else 0) a * g' a := by
    simp only [one_mul]
    rw [sum_ite_mem_mul_eq_sum hCB lam g']
    have hc : (0 : ℚ) ≤ S.card := Nat.cast_nonneg _
    nlinarith
  refine h20 r B S g' (fun _ => 1) (fun v => if v ∈ C then lam v else 0) hSB
    (fun _ => zero_le_one) (fun v => ?_) ?_ hineq hT
  · show (0 : ℚ) ≤ (if v ∈ C then lam v else 0)
    split_ifs
    · exact hlam v
    · exact le_refl 0
  · rw [sum_ite_mem_smul_eq_sum hCB lam]; exact hbC

theorem tightSubsetContactOfPerturbation (h20 : NotTightOfSmallerCombination) : TightSubsetContactOfPerturbation := by
  intro r B g D hD hcov
  classical
  let F := B.powerset.filter (fun S => ∀ C ∈ D, ¬ S ⊆ C)
  obtain ⟨δ, hδ, hF⟩ := exists_pos_forall_of_exists_pos_of_mono F
    (fun S δ => ∀ g' : RatVec r → ℚ, (∀ a ∈ B, |g' a - g a| ≤ δ) → ¬ IsTight B g' S)
    (fun S hS => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hS
      exact exists_pos_forall_near_not_isTight h20 hD hcov (Finset.mem_powerset.mp h1) h2)
    (fun S δ δ' hle hP g' hg' => hP g' fun a ha => (hg' a ha).trans hle)
  refine ⟨δ, hδ, fun g' hg' S hS => ?_⟩
  by_contra hno
  push Not at hno
  exact hF S (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS.1, hno⟩) g' hg' hS

end Desingularization.SemistableReduction.RationalConeComplexes
