import Mathlib
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.FarkasLemma

namespace Desingularization.SemistableReduction.RationalConeComplexes

open Finset

theorem notTightOfSmallerCombination : NotTightOfSmallerCombination := by
  intro r B S g α lam hSB hα hlam heq hlt hT
  obtain ⟨_, m, hm, hS⟩ := hT
  have h1 : ∑ a ∈ S, α a * g a = m (∑ a ∈ S, α a • a) := by
    rw [map_sum]
    apply sum_congr rfl
    intro a ha
    rw [map_smul, smul_eq_mul, hS a ha]
  have h2 : m (∑ a ∈ B, lam a • a) = ∑ a ∈ B, lam a * m a := by
    rw [map_sum]
    simp [map_smul]
  have h3 : ∑ a ∈ B, lam a * g a ≤ ∑ a ∈ B, lam a * m a :=
    sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hm a ha) (hlam a)
  rw [h1, heq, h2] at hlt
  linarith

theorem exists_mem_pos_of_pos_of_mem_finiteCone {r : ℕ} {B : Finset (RatVec r)} {p : RatVec r} (hp : p ∈ finiteCone B) (u : LinearForm r)
    (hu : 0 < u p) : ∃ a ∈ B, 0 < u a := by
  by_contra h
  push Not at h
  obtain ⟨lam, hlam, hpe⟩ := hp
  have : u p ≤ 0 := by
    rw [hpe, map_sum]
    exact sum_nonpos fun a ha => by
      rw [map_smul, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (hlam a) (h a ha)
  linarith

theorem nonneg_of_mem_finiteCone {r : ℕ} {B : Finset (RatVec r)} {p : RatVec r} (hp : p ∈ finiteCone B) (u : LinearForm r)
    (hu : ∀ a ∈ B, 0 ≤ u a) : 0 ≤ u p := by
  obtain ⟨lam, hlam, hpe⟩ := hp
  rw [hpe, map_sum]
  exact sum_nonneg fun a ha => by
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg (hlam a) (hu a ha)

theorem exists_isContactSet_ratSpan_eq_le_of_isMajorant {r : ℕ} (B : Finset (RatVec r)) (g : RatVec r → ℚ) (p : RatVec r) (hp : p ∈ finiteCone B) :
    ∀ (k : ℕ) (m : LinearForm r), IsMajorant B g m → (B.filter (fun a => m a ≠ g a)).card = k →
    ∃ (m' : LinearForm r) (C : Finset (RatVec r)), IsContactSet B g m' C ∧ ratSpan C = ratSpan B ∧
      (∀ a ∈ B, m a = g a → a ∈ C) ∧ m' p ≤ m p := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro m hm hk
  set C0 := B.filter (fun a => m a = g a) with hC0
  by_cases hfull : ratSpan C0 = ratSpan B
  · exact ⟨m, C0, ⟨hm, fun a => by simp [hC0]⟩, hfull, fun a ha h => by simp [hC0, ha, h],
      le_refl _⟩
  obtain ⟨a0, ha0B, ha0⟩ : ∃ a0 ∈ B, a0 ∉ ratSpan C0 := by
    by_contra h
    push Not at h
    apply hfull
    apply le_antisymm (Submodule.span_mono (coe_subset.2 (filter_subset _ _)))
    rw [Submodule.span_le]
    intro a ha
    exact h a (mem_coe.1 ha)
  obtain ⟨φ, hφ⟩ := exists_linearMap_apply_ne_zero (x := (ratSpan C0).mkQ a0)
    (by rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]; exact ha0)
  set u0 : LinearForm r := φ.comp (ratSpan C0).mkQ with hu0
  have hu0C : ∀ a ∈ C0, u0 a = 0 := by
    intro a ha
    have : (ratSpan C0).mkQ a = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span (mem_coe.2 ha)
    simp [hu0, this]
  have hu0a : u0 a0 ≠ 0 := hφ
  obtain ⟨u, huC, hup, a1, ha1B, ha1⟩ : ∃ u : LinearForm r, (∀ a ∈ C0, u a = 0) ∧ 0 ≤ u p ∧
      ∃ a1 ∈ B, 0 < u a1 := by
    by_cases hup0 : u0 p = 0
    · rcases lt_or_gt_of_ne hu0a with h | h
      · exact ⟨-u0, fun a ha => by simp [hu0C a ha], by simp [hup0], a0, ha0B,
          by simpa using h⟩
      · exact ⟨u0, hu0C, le_of_eq hup0.symm, a0, ha0B, h⟩
    · rcases lt_or_gt_of_ne hup0 with h | h
      · have h' : 0 < (-u0) p := by simpa using h
        exact ⟨-u0, fun a ha => by simp [hu0C a ha], le_of_lt h', exists_mem_pos_of_pos_of_mem_finiteCone hp _ h'⟩
      · exact ⟨u0, hu0C, le_of_lt h, exists_mem_pos_of_pos_of_mem_finiteCone hp _ h⟩
  obtain ⟨a2, ha2P, hmin⟩ := (B.filter (fun a => 0 < u a)).exists_min_image
    (fun a => (m a - g a) / u a) ⟨a1, mem_filter.2 ⟨ha1B, ha1⟩⟩
  rw [mem_filter] at ha2P
  set t := (m a2 - g a2) / u a2 with ht
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 (hm a2 ha2P.1)) (le_of_lt ha2P.2)
  set m2 : LinearForm r := m - t • u with hm2d
  have hm2a : ∀ a, m2 a = m a - t * u a := by intro a; simp [hm2d]
  have hm2 : IsMajorant B g m2 := by
    intro a ha
    rw [hm2a]
    by_cases hua : 0 < u a
    · have h1 : t ≤ (m a - g a) / u a := hmin a (mem_filter.2 ⟨ha, hua⟩)
      have h2 : t * u a ≤ m a - g a := (le_div_iff₀ hua).1 h1
      linarith
    · push Not at hua
      have h1 : t * u a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hua
      have h2 := hm a ha
      linarith
  have hsub : B.filter (fun a => m2 a ≠ g a) ⊆ B.filter (fun a => m a ≠ g a) := by
    intro a
    simp only [mem_filter]
    rintro ⟨ha, hne⟩
    refine ⟨ha, fun heq => hne ?_⟩
    have : u a = 0 := huC a (by simp [hC0, ha, heq])
    rw [hm2a, this, heq]
    ring
  have hss : B.filter (fun a => m2 a ≠ g a) ⊂ B.filter (fun a => m a ≠ g a) := by
    rw [Finset.ssubset_iff_of_subset hsub]
    refine ⟨a2, ?_, ?_⟩
    · rw [mem_filter]
      refine ⟨ha2P.1, fun heq => ?_⟩
      have : u a2 = 0 := huC a2 (by simp [hC0, ha2P.1, heq])
      linarith [ha2P.2]
    · rw [mem_filter, not_and, not_not]
      intro _
      rw [hm2a, ht, div_mul_cancel₀ _ (ne_of_gt ha2P.2)]
      ring
  obtain ⟨m', C, hc, hsp, hCm2, hle⟩ := ih _ (hk ▸ card_lt_card hss) m2 hm2 rfl
  refine ⟨m', C, hc, hsp, ?_, ?_⟩
  · intro a ha heq
    apply hCm2 a ha
    have : u a = 0 := huC a (by simp [hC0, ha, heq])
    rw [hm2a, this, heq]
    ring
  · have : m2 p ≤ m p := by
      rw [hm2a]
      nlinarith
    linarith

theorem existsFullContactLeOfMajorant : ExistsFullContactLeOfMajorant := fun _ B g m p hm hp => exists_isContactSet_ratSpan_eq_le_of_isMajorant B g p hp _ m hm rfl

end Desingularization.SemistableReduction.RationalConeComplexes
