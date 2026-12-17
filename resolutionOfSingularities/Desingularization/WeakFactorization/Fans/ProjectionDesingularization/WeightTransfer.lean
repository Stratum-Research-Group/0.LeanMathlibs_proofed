import Desingularization.WeakFactorization.Fans.ProjectionDesingularization.GeneratorWeights
import Desingularization.WeakFactorization.Fans.ProjectionDesingularization.ExchangeCoefficients
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.ProjectionDesingularization
open Desingularization.WeakFactorization

variable {m : ℕ}

noncomputable def profileTail (R K : ℕ) : ℕ ×ₗ ℕ ×ₗ ℕ :=
  let b := if R ≤ 1 then 0 else 1
  let c := if b = 0 then 0 else K
  toLex (b, toLex (c, if c = 0 then 0 else R))

theorem natProfile_eq_toLex_tail (h R K : ℕ) : natProfile h R K = toLex (h, profileTail R K) := rfl
theorem profile_eq_toLex_tail (x : ℚ) (R K : ℕ) : profile x R K = toLex (x, profileTail R K) := rfl

theorem natProfile_cmp_profile {a b : ℕ} {x y H : ℚ} (hH : 0 < H) (ha : (a : ℚ) = H * x) (hb : (b : ℚ) = H * y)
    (R K R' K' : ℕ) :
    (natProfile a R K ≤ natProfile b R' K' ↔ profile x R K ≤ profile y R' K') ∧ (natProfile a R K = natProfile b R' K' ↔ profile x R K = profile y R' K') := by
  have key1 : a < b ↔ x < y := by
    rw [← Nat.cast_lt (α := ℚ), ha, hb]
    exact ⟨fun h => lt_of_mul_lt_mul_left h hH.le, fun h => mul_lt_mul_of_pos_left h hH⟩
  have key2 : a = b ↔ x = y := by
    rw [← Nat.cast_inj (R := ℚ), ha, hb]
    exact mul_right_inj' hH.ne'
  rw [natProfile_eq_toLex_tail, natProfile_eq_toLex_tail, profile_eq_toLex_tail, profile_eq_toLex_tail]
  refine ⟨?_, ?_⟩
  · rw [Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_le_toLex]
    simp only [key1, key2]
  · rw [toLex_inj, toLex_inj, Prod.mk.injEq, Prod.mk.injEq, key2]

noncomputable def exchangedRelation (r : (Fin (m + 1) → ℤ) → ℚ) (e : ℚ) (u v : Fin (m + 1) → ℤ) : (Fin (m + 1) → ℤ) → ℚ :=
  fun x => if x = v then -1 else exchangeCoeff r e u x

theorem projPrimitive_eq_of_relation {η : Finset (Fin (m + 1) → ℤ)} {r : (Fin (m + 1) → ℤ) → ℚ} (hr : IsProjectedRelation η r)
    {u : Fin (m + 1) → ℤ} (hu : u ∈ η) (hru : r u ≠ 0) :
    projPrimitive u = ∑ z ∈ η.erase u, (-r z / r u) • projPrimitive z := by
  have h := hr.2
  rw [← Finset.add_sum_erase η _ hu] at h
  have hu' : projPrimitive u = (r u)⁻¹ • (r u • projPrimitive u) := by
    rw [smul_smul, inv_mul_cancel₀ hru, one_smul]
  rw [hu', eq_neg_of_add_eq_zero_left h, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [smul_smul, ← neg_smul]
  congr 1
  ring

theorem projPrimitive_centre_eq {η : Finset (Fin (m + 1) → ℤ)} {r : (Fin (m + 1) → ℤ) → ℚ} (hr : IsProjectedRelation η r)
    {v : Fin (m + 1) → ℤ} {e : ℚ} (he : 1 ≤ e) (hcen : e • projPrimitive v = ∑ z ∈ η.filter (fun z => r z < 0), projPrimitive z)
    {u : Fin (m + 1) → ℤ} (hu : u ∈ η) (hru : r u ≠ 0) :
    projPrimitive v = ∑ z ∈ η.erase u, exchangeCoeff r e u z • projPrimitive z := by
  have he0 : e ≠ 0 := (lt_of_lt_of_le one_pos he).ne'
  have hP := projPrimitive_eq_of_relation hr hu hru
  have hv : projPrimitive v = e⁻¹ • ∑ z ∈ η.filter (fun z => r z < 0), projPrimitive z := by
    rw [← hcen, smul_smul, inv_mul_cancel₀ he0, one_smul]
  have hite : ∀ z, (if r z < 0 then projPrimitive z else 0) = (if r z < 0 then (1 : ℚ) else 0) • projPrimitive z := by
    intro z
    split_ifs <;> simp
  rw [hv, Finset.sum_filter, ← Finset.add_sum_erase η _ hu]
  by_cases h : r u < 0
  · rw [if_pos h, hP, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hite z, ← add_smul, smul_smul, exchangeCoeff, if_pos h]
    congr 1
    ring
  · rw [if_neg h, zero_add, Finset.smul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hite z, smul_smul, exchangeCoeff, if_neg h]
    congr 1
    ring

theorem exchangedRelation_isRelation {η : Finset (Fin (m + 1) → ℤ)} {r : (Fin (m + 1) → ℤ) → ℚ} (hr : IsProjectedRelation η r)
    {v : Fin (m + 1) → ℤ} (hv : v ∉ η) {e : ℚ} (he : 1 ≤ e)
    (hcen : e • projPrimitive v = ∑ z ∈ η.filter (fun z => r z < 0), projPrimitive z)
    {u : Fin (m + 1) → ℤ} (hu : u ∈ η) (hru : r u ≠ 0) :
    IsProjectedRelation (insert v (η.erase u)) (exchangedRelation r e u v) := by
  refine ⟨⟨v, Finset.mem_insert_self _ _, by simp [exchangedRelation]⟩, ?_⟩
  have hv' : v ∉ η.erase u := fun h => hv (Finset.mem_of_mem_erase h)
  have key := projPrimitive_centre_eq hr he hcen hu hru
  simp only [projPrimitive] at key
  rw [Finset.sum_insert hv']
  have hsum : ∑ x ∈ η.erase u, exchangedRelation r e u v x • toRatVec (primitivePart (projInt x))
      = ∑ x ∈ η.erase u, exchangeCoeff r e u x • toRatVec (primitivePart (projInt x)) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxv : x ≠ v := fun h => hv' (h ▸ hx)
    simp [exchangedRelation, hxv]
  rw [hsum, ← key]
  simp [exchangedRelation]

private theorem elim_mem_insert {t : Finset (Fin (m + 1) → ℤ)} {v : Fin (m + 1) → ℤ}
    {o : Option (Fin (m + 1) → ℤ)} (ho : o ∈ Finset.insertNone t) : o.elim v id ∈ insert v t := by
  rcases o with _ | x
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.some_mem_insertNone.mp ho)

private theorem exists_elim_eq {t : Finset (Fin (m + 1) → ℤ)} {v x : Fin (m + 1) → ℤ}
    (hx : x ∈ insert v t) : ∃ o ∈ Finset.insertNone t, o.elim v id = x := by
  rcases Finset.mem_insert.mp hx with h | h
  · exact ⟨none, Finset.none_mem_insertNone, h.symm⟩
  · exact ⟨some x, Finset.some_mem_insertNone.mpr h, rfl⟩

private theorem elim_injOn {t : Finset (Fin (m + 1) → ℤ)} {v : Fin (m + 1) → ℤ} (hv : v ∉ t)
    {o₁ o₂ : Option (Fin (m + 1) → ℤ)} (h₁ : o₁ ∈ Finset.insertNone t) (h₂ : o₂ ∈ Finset.insertNone t)
    (h : o₁.elim v id = o₂.elim v id) : o₁ = o₂ := by
  rcases o₁ with _ | x <;> rcases o₂ with _ | y
  · rfl
  · change v = y at h
    subst h
    exact absurd (Finset.some_mem_insertNone.mp h₂) hv
  · change x = v at h
    subst h
    exact absurd (Finset.some_mem_insertNone.mp h₁) hv
  · change x = y at h
    exact congrArg some h

private theorem card_filter_transfer {t : Finset (Fin (m + 1) → ℤ)} {v : Fin (m + 1) → ℤ} (hv : v ∉ t)
    (P : (Fin (m + 1) → ℤ) → Prop) [DecidablePred P] (Q : Option (Fin (m + 1) → ℤ) → Prop) [DecidablePred Q]
    (hPQ : ∀ o ∈ Finset.insertNone t, (P (o.elim v id) ↔ Q o)) :
    ((insert v t).filter P).card = ((Finset.insertNone t).filter Q).card := by
  symm
  refine Finset.card_bij (fun o _ => o.elim v id) ?_ ?_ ?_
  · intro o ho
    rw [Finset.mem_filter] at ho ⊢
    exact ⟨elim_mem_insert ho.1, (hPQ o ho.1).2 ho.2⟩
  · intro o₁ h₁ o₂ h₂ h
    exact elim_injOn hv (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 h
  · intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨o, ho, rfl⟩ := exists_elim_eq hx.1
    exact ⟨o, Finset.mem_filter.mpr ⟨ho, (hPQ o ho).1 hx.2⟩, rfl⟩

private theorem weight_transfer_sup {t : Finset (Fin (m + 1) → ℤ)} {v : Fin (m + 1) → ℤ}
    (Wn : (Fin (m + 1) → ℤ) → ℕ) {H : ℚ} (hH : 0 < H) (p : Option (Fin (m + 1) → ℤ) → ℚ)
    (hW : ∀ o ∈ Finset.insertNone t, (Wn (o.elim v id) : ℚ) = H * p o) :
    (((insert v t).sup Wn : ℕ) : ℚ) = H * (Finset.insertNone t).sup' ⟨none, by simp⟩ p := by
  obtain ⟨o₀, ho₀, hp₀⟩ := Finset.exists_mem_eq_sup' (⟨none, by simp⟩ : (Finset.insertNone t).Nonempty) p
  obtain ⟨x₀, hx₀, hS₀⟩ := Finset.exists_mem_eq_sup (insert v t) (Finset.insert_nonempty v t) Wn
  rw [hp₀, hS₀]
  obtain ⟨o₁, ho₁, rfl⟩ := exists_elim_eq hx₀
  apply le_antisymm
  · rw [hW o₁ ho₁]
    have : p o₁ ≤ p o₀ := hp₀ ▸ Finset.le_sup' p ho₁
    exact mul_le_mul_of_nonneg_left this hH.le
  · rw [← hW o₀ ho₀, Nat.cast_le, ← hS₀]
    exact Finset.le_sup (elim_mem_insert ho₀)

theorem sup_weight_transfer {t : Finset (Fin (m + 1) → ℤ)} {v : Fin (m + 1) → ℤ} (hv : v ∉ t) (Wn : (Fin (m + 1) → ℤ) → ℕ)
    {H : ℚ} (hH : 0 < H) (p : Option (Fin (m + 1) → ℤ) → ℚ)
    (hW : ∀ o ∈ Finset.insertNone t, (Wn (o.elim v id) : ℚ) = H * p o) :
    (((insert v t).sup Wn : ℕ) : ℚ) = H * (Finset.insertNone t).sup' ⟨none, by simp⟩ p ∧
    ((insert v t).filter (fun x => Wn x = (insert v t).sup Wn)).card =
      ((Finset.insertNone t).filter (fun o => p o = (Finset.insertNone t).sup' ⟨none, by simp⟩ p)).card ∧
    ((insert v t).filter (fun x => Wn x ≠ 0)).card = ((Finset.insertNone t).filter (fun o => p o ≠ 0)).card := by
  have hS := weight_transfer_sup Wn hH p hW
  refine ⟨hS, ?_, ?_⟩
  · refine card_filter_transfer hv _ _ fun o ho => ?_
    rw [← Nat.cast_inj (R := ℚ), hW o ho, hS]
    exact mul_right_inj' hH.ne'
  · refine card_filter_transfer hv _ _ fun o ho => ?_
    rw [Ne, Ne, ← Nat.cast_eq_zero (R := ℚ), hW o ho, mul_eq_zero, not_or]
    exact ⟨fun h => h.2, fun h => ⟨hH.ne', h⟩⟩

end Desingularization.WeakFactorization.Fans.ProjectionDesingularization
