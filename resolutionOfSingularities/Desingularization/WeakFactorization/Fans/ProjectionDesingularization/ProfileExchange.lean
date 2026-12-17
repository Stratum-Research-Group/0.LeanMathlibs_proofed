import Desingularization.WeakFactorization.Fans.ProjectionDesingularization.WeightTransfer
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.ProjectionDesingularization
open Desingularization.WeakFactorization

variable {m : ℕ}

theorem coneProfile_eq_of_normalized_relation (hX : MultiplicityExchangeFormula) {η : Finset (Fin (m + 1) → ℤ)} (hind : RatLinearIndependent η) (hpr : ∀ u ∈ η, projInt u ≠ 0)
    {r : (Fin (m + 1) → ℤ) → ℚ} (hr : IsProjectedRelation η r) (hr1 : ∀ j ∈ η, |r j| ≤ 1) {α : Fin (m + 1) → ℤ} (hα : α ∈ η)
    (hrα : |r α| = 1) :
    (∀ y ∈ η, (generatorWeight η y : ℚ) = (generatorWeight η α : ℚ) * |r y|) ∧ 0 < (generatorWeight η α : ℚ) ∧
    coneInvariant η = natProfile (generatorWeight η α) (η.filter (fun j => |r j| = 1)).card (η.filter (fun j => r j ≠ 0)).card := by
  have hα0 : r α ≠ 0 := by
    intro h
    rw [h, abs_zero] at hrα
    exact zero_ne_one hrα
  have hw : ∀ y ∈ η, (generatorWeight η y : ℚ) = (generatorWeight η α : ℚ) * |r y| := by
    intro y hy
    have h := generatorWeight_ratio hX hind hpr hr hα hy hα0
    rw [hrα, mul_one] at h
    rw [h, mul_comm]
  have hpos : 0 < (generatorWeight η α : ℚ) := by
    have h := (generatorWeight_ne_zero_iff hind hpr hr hα).2 hα0
    exact_mod_cast Nat.pos_of_ne_zero h
  refine ⟨hw, hpos, ?_⟩
  have hsup : η.sup (generatorWeight η) = generatorWeight η α := by
    apply le_antisymm
    · apply Finset.sup_le
      intro y hy
      have h1 := hw y hy
      have h2 := hr1 y hy
      have h3 : (generatorWeight η y : ℚ) ≤ generatorWeight η α := by
        rw [h1]
        nlinarith [abs_nonneg (r y)]
      exact_mod_cast h3
    · exact Finset.le_sup hα
  have e1 : η.filter (fun x => generatorWeight η x = generatorWeight η α) = η.filter (fun j => |r j| = 1) := by
    apply Finset.filter_congr
    intro x hx
    rw [← Nat.cast_inj (R := ℚ), hw x hx]
    constructor
    · intro h
      exact mul_left_cancel₀ hpos.ne' (h.trans (mul_one _).symm)
    · intro h
      rw [h, mul_one]
  have e2 : η.filter (fun x => generatorWeight η x ≠ 0) = η.filter (fun j => r j ≠ 0) :=
    Finset.filter_congr (fun x hx => generatorWeight_ne_zero_iff hind hpr hr hx)
  rw [coneProfile_eq_generatorWeight hind hpr hr, hsup, e1, e2]

theorem profile_exchange_le (hX : MultiplicityExchangeFormula) {η : Finset (Fin (m + 1) → ℤ)} (hind : RatLinearIndependent η) (hpr : ∀ u ∈ η, projInt u ≠ 0)
    {r : (Fin (m + 1) → ℤ) → ℚ} (hr : IsProjectedRelation η r) (hr1 : ∀ j ∈ η, |r j| ≤ 1)
    (h3 : 3 ≤ (η.filter (fun j => r j ≠ 0)).card) (hneg : HasGoodNegativePart η r)
    {v : Fin (m + 1) → ℤ} (hv : v ∉ η) (hprv : projInt v ≠ 0) {e : ℚ} (he : 1 ≤ e)
    (hcen : e • projPrimitive v = ∑ z ∈ η.filter (fun z => r z < 0), projPrimitive z)
    {u : Fin (m + 1) → ℤ} (hu : u ∈ η) (hru : r u ≠ 0) (hindκ : RatLinearIndependent (insert v (η.erase u))) :
    coneInvariant (insert v (η.erase u)) ≤ coneInvariant η ∧
    (coneInvariant (insert v (η.erase u)) = coneInvariant η →
      r u = -1 ∧ (∀ j ∈ η, r j = -1 → j = u) ∧ ∀ j ∈ η.erase u, 0 ≤ exchangeCoeff r e u j) := by
  obtain ⟨α, hα, hrα⟩ := hneg.1
  have hrα' : |r α| = 1 := by rw [hrα]; norm_num
  obtain ⟨hw, hpos, hprof⟩ := coneProfile_eq_of_normalized_relation hX hind hpr hr hr1 hα hrα'
  have hvη' : v ∉ η.erase u := fun h => hv (Finset.mem_of_mem_erase h)
  have hpr' : ∀ x ∈ insert v (η.erase u), projInt x ≠ 0 := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hprv
    · exact hpr x (Finset.mem_of_mem_erase hx)
  have hr' := exchangedRelation_isRelation hr hv he hcen hu hru
  have hrv : exchangedRelation r e u v v = -1 := by simp [exchangedRelation]
  have hw' : ∀ y ∈ insert v (η.erase u), (generatorWeight (insert v (η.erase u)) y : ℚ)
      = |exchangedRelation r e u v y| * generatorWeight (insert v (η.erase u)) v := by
    intro y hy
    have h := generatorWeight_ratio hX hindκ hpr' hr' (Finset.mem_insert_self v _) hy (by rw [hrv]; norm_num)
    rw [hrv] at h
    simpa using h
  have hgv : generatorWeight (insert v (η.erase u)) v = generatorWeight η u := by
    show projectionMultiplicity ((insert v (η.erase u)).erase v) = projectionMultiplicity (η.erase u)
    rw [Finset.erase_insert hvη']
  have hgu : (generatorWeight η u : ℚ) = generatorWeight η α * |r u| := hw u hu
  have hW : ∀ o ∈ Finset.insertNone (η.erase u),
      (generatorWeight (insert v (η.erase u)) (o.elim v id) : ℚ) = (generatorWeight η α : ℚ) * pieceWeight r e u o := by
    intro o ho
    cases o with
    | none =>
      simp only [Option.elim, pieceWeight]
      rw [hgv, hgu]
    | some j =>
      have hj : j ∈ η.erase u := by simpa using ho
      have hjv : j ≠ v := fun h => hvη' (h ▸ hj)
      simp only [Option.elim, id, pieceWeight]
      rw [hw' j (Finset.mem_insert_of_mem hj), hgv, hgu]
      simp only [exchangedRelation, if_neg hjv]
      ring
  obtain ⟨hs1, hs2, hs3⟩ := sup_weight_transfer hvη' (generatorWeight (insert v (η.erase u))) hpos (pieceWeight r e u) hW
  have key := natProfile_cmp_profile hpos hs1 (mul_one (generatorWeight η α : ℚ)).symm
  obtain ⟨hle, heq⟩ := pieceWeight_profile_le η r e hr1 h3 hneg he u hu hru
  rw [coneProfile_eq_generatorWeight hindκ hpr' hr', hprof, hs2, hs3]
  have hE : @Finset.erase _ (fun a b => Classical.propDecidable (a = b)) η u = η.erase u := by
    congr
    exact Subsingleton.elim _ _
  simp only [hE] at hle heq
  exact ⟨(key _ _ _ _).1.2 hle, fun h => heq ((key _ _ _ _).2.1 h)⟩

end Desingularization.WeakFactorization.Fans.ProjectionDesingularization
