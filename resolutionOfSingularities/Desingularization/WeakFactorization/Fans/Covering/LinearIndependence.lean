import Desingularization.WeakFactorization.Fans.StarFactorization.ProjectiveOverSelf
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.Covering
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {m : ℕ}

def LinearIndependentGens (s : Finset (Fin m → ℤ)) : Prop :=
  LinearIndependent ℚ (fun v : (s : Set (Fin m → ℤ)) => toRatVec (v : Fin m → ℤ))

theorem mem_cone_iff {s : Finset (Fin m → ℤ)} {x : Fin m → ℚ} :
    x ∈ rationalCone s ↔ ∃ c : (Fin m → ℤ) → ℚ, (∀ v, 0 ≤ c v) ∧ x = ∑ v ∈ s, c v • toRatVec v := by
  exact Iff.rfl

theorem generator_mem_cone {s : Finset (Fin m → ℤ)} {w : Fin m → ℤ} (hw : w ∈ s) : toRatVec w ∈ rationalCone s := by
  rw [mem_cone_iff]
  refine ⟨fun v => if v = w then 1 else 0, fun v => by dsimp only; split_ifs <;> norm_num, ?_⟩
  simp [ite_smul, hw]

theorem sum_generators_mem_cone (s : Finset (Fin m → ℤ)) : ∑ v ∈ s, toRatVec v ∈ rationalCone s := by
  rw [mem_cone_iff]
  exact ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩

theorem sum_smul_sum_comm (s t : Finset (Fin m → ℤ)) (a : (Fin m → ℤ) → ℚ) (e : (Fin m → ℤ) → (Fin m → ℤ) → ℚ) :
    ∑ w ∈ s, a w • ∑ u ∈ t, e w u • toRatVec u = ∑ u ∈ t, (∑ w ∈ s, a w * e w u) • toRatVec u := by
  simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

theorem add_mem_cone {s : Finset (Fin m → ℤ)} {x y : Fin m → ℚ} (hx : x ∈ rationalCone s) (hy : y ∈ rationalCone s) :
    x + y ∈ rationalCone s := by
  obtain ⟨c, hc, rfl⟩ := mem_cone_iff.1 hx
  obtain ⟨d, hd, hxy⟩ := mem_cone_iff.1 hy
  subst hxy
  rw [mem_cone_iff]
  exact ⟨fun v => c v + d v, fun v => add_nonneg (hc v) (hd v), by simp [add_smul, Finset.sum_add_distrib]⟩

theorem smul_mem_cone {s : Finset (Fin m → ℤ)} {x : Fin m → ℚ} {t : ℚ} (ht : 0 ≤ t) (hx : x ∈ rationalCone s) :
    t • x ∈ rationalCone s := by
  obtain ⟨c, hc, rfl⟩ := mem_cone_iff.1 hx
  rw [mem_cone_iff]
  exact ⟨fun v => t * c v, fun v => mul_nonneg ht (hc v), by simp [Finset.smul_sum, smul_smul]⟩

theorem exists_cone_coords {s t : Finset (Fin m → ℤ)} (h : ∀ w ∈ s, toRatVec w ∈ rationalCone t) :
    ∃ e : (Fin m → ℤ) → (Fin m → ℤ) → ℚ, ∀ w ∈ s, (∀ u, 0 ≤ e w u) ∧ toRatVec w = ∑ u ∈ t, e w u • toRatVec u := by
  have h' : ∀ w, ∃ c : (Fin m → ℤ) → ℚ, w ∈ s → (∀ u, 0 ≤ c u) ∧ toRatVec w = ∑ u ∈ t, c u • toRatVec u := by
    intro w
    by_cases hw : w ∈ s
    · obtain ⟨c, hc, hx⟩ := mem_cone_iff.1 (h w hw)
      exact ⟨c, fun _ => ⟨hc, hx⟩⟩
    · exact ⟨0, fun h'' => absurd h'' hw⟩
  choose e he using h'
  exact ⟨e, fun w hw => he w hw⟩

theorem cone_subset_of_generators_mem {s t : Finset (Fin m → ℤ)} (h : ∀ w ∈ s, toRatVec w ∈ rationalCone t) : rationalCone s ⊆ rationalCone t := by
  intro x hx
  obtain ⟨c, hc, rfl⟩ := mem_cone_iff.1 hx
  obtain ⟨e, he⟩ := exists_cone_coords h
  rw [mem_cone_iff]
  refine ⟨fun u => ∑ w ∈ s, c w * e w u,
    fun u => Finset.sum_nonneg fun w hw => mul_nonneg (hc w) ((he w hw).1 u), ?_⟩
  calc ∑ w ∈ s, c w • toRatVec w = ∑ w ∈ s, c w • ∑ u ∈ t, e w u • toRatVec u :=
        Finset.sum_congr rfl fun w hw => by rw [← (he w hw).2]
    _ = _ := sum_smul_sum_comm s t c e

theorem cone_mono {s t : Finset (Fin m → ℤ)} (h : s ⊆ t) : rationalCone s ⊆ rationalCone t := by
  exact cone_subset_of_generators_mem fun w hw => generator_mem_cone (h hw)

theorem coeff_unique_of_independent {s : Finset (Fin m → ℤ)} (hs : LinearIndependentGens s) {c d : (Fin m → ℤ) → ℚ}
    (h : ∑ v ∈ s, c v • toRatVec v = ∑ v ∈ s, d v • toRatVec v) : ∀ v ∈ s, c v = d v := by
  intro v hv
  have hs' : LinearIndependent ℚ (fun v : s => toRatVec (v : Fin m → ℤ)) := hs
  have hsum : ∑ u : s, (c u - d u) • toRatVec (u : Fin m → ℤ) = 0 := by
    rw [Finset.sum_coe_sort s (fun u => (c u - d u) • toRatVec u)]
    simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
  have key := Fintype.linearIndependent_iff.1 hs' (fun u => c u - d u) hsum ⟨v, hv⟩
  exact sub_eq_zero.1 key

theorem sum_extend_by_zero {ρ τ : Finset (Fin m → ℤ)} (h : ρ ⊆ τ) (b : (Fin m → ℤ) → ℚ) :
    ∑ u ∈ ρ, b u • toRatVec u = ∑ u ∈ τ, (if u ∈ ρ then b u else 0) • toRatVec u := by
  simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.inter_eq_right.2 h]

theorem mem_cone_filter_of_mem_face {τ ρ α : Finset (Fin m → ℤ)} (hτ : LinearIndependentGens τ) (hρ : ρ ⊆ τ)
    (hα : ∀ w ∈ α, toRatVec w ∈ rationalCone τ) {y : Fin m → ℚ} (hy : y ∈ rationalCone α) (hyρ : y ∈ rationalCone ρ) :
    y ∈ rationalCone (α.filter (fun w => toRatVec w ∈ rationalCone ρ)) := by
  obtain ⟨a, ha, rfl⟩ := mem_cone_iff.1 hy
  obtain ⟨b, -, hyb⟩ := mem_cone_iff.1 hyρ
  obtain ⟨e, he⟩ := exists_cone_coords hα
  have hyτ : ∑ w ∈ α, a w • toRatVec w = ∑ u ∈ τ, (∑ w ∈ α, a w * e w u) • toRatVec u := by
    calc ∑ w ∈ α, a w • toRatVec w = ∑ w ∈ α, a w • ∑ u ∈ τ, e w u • toRatVec u :=
          Finset.sum_congr rfl fun w hw => by rw [← (he w hw).2]
      _ = _ := sum_smul_sum_comm α τ a e
  have hcoef := coeff_unique_of_independent hτ ((hyτ.symm.trans hyb).trans (sum_extend_by_zero hρ b))
  have hvan : ∀ w ∈ α, a w ≠ 0 → ∀ u ∈ τ, u ∉ ρ → e w u = 0 := by
    intro w hw haw u hu huρ
    have h0 := hcoef u hu
    simp only [huρ, if_false] at h0
    have hnn : ∀ w' ∈ α, 0 ≤ a w' * e w' u := fun w' hw' => mul_nonneg (ha w') ((he w' hw').1 u)
    rcases mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 w hw) with h1 | h1
    · exact absurd h1 haw
    · exact h1
  rw [mem_cone_iff]
  refine ⟨a, ha, ?_⟩
  symm
  apply Finset.sum_filter_of_ne
  intro w hw hne
  have haw : a w ≠ 0 := fun h0 => hne (by rw [h0, zero_smul])
  rw [mem_cone_iff]
  refine ⟨e w, (he w hw).1, ?_⟩
  rw [(he w hw).2]
  symm
  apply Finset.sum_subset hρ
  intro u hu huρ
  rw [hvan w hw haw u hu huρ, zero_smul]

theorem mem_cone_of_forall_pos_add_smul_mem {α : Finset (Fin m → ℤ)} (hα : LinearIndependentGens α) {z w : Fin m → ℚ}
    (h : ∀ ε : ℚ, 0 < ε → ∃ t : ℚ, 0 < t ∧ t < ε ∧ z + t • w ∈ rationalCone α) : z ∈ rationalCone α := by
  obtain ⟨t₁, ht₁, -, hm₁⟩ := h 1 one_pos
  obtain ⟨t₂, ht₂, ht₂₁, hm₂⟩ := h t₁ ht₁
  obtain ⟨p, -, hp⟩ := mem_cone_iff.1 hm₁
  obtain ⟨q, -, hq⟩ := mem_cone_iff.1 hm₂
  have hD : t₁ - t₂ ≠ 0 := by linarith
  have hDw : (t₁ - t₂) • w = ∑ v ∈ α, (p v - q v) • toRatVec v := by
    calc (t₁ - t₂) • w = (z + t₁ • w) - (z + t₂ • w) := by rw [sub_smul]; abel
      _ = ∑ v ∈ α, p v • toRatVec v - ∑ v ∈ α, q v • toRatVec v := by rw [hp, hq]
      _ = _ := by simp only [sub_smul, Finset.sum_sub_distrib]
  obtain ⟨dd, hw⟩ : ∃ dd : (Fin m → ℤ) → ℚ, w = ∑ v ∈ α, dd v • toRatVec v := by
    refine ⟨fun v => (t₁ - t₂)⁻¹ * (p v - q v), ?_⟩
    calc w = (t₁ - t₂)⁻¹ • ((t₁ - t₂) • w) := by rw [smul_smul, inv_mul_cancel₀ hD, one_smul]
      _ = _ := by rw [hDw, Finset.smul_sum]; simp only [smul_smul]
  obtain ⟨c, hz⟩ : ∃ c : (Fin m → ℤ) → ℚ, z = ∑ v ∈ α, c v • toRatVec v := by
    refine ⟨fun v => p v - t₁ * dd v, ?_⟩
    calc z = (z + t₁ • w) - t₁ • w := by abel
      _ = _ := by
        rw [hp, hw]
        simp only [Finset.smul_sum, smul_smul, sub_smul, Finset.sum_sub_distrib]
  have hpos : ∀ v ∈ α, 0 ≤ c v := by
    intro v hv
    by_contra hneg
    rw [not_le] at hneg
    have hA : (0 : ℚ) < |dd v| + 1 := by positivity
    have hε : 0 < -c v / (|dd v| + 1) := div_pos (by linarith) hA
    obtain ⟨t, ht, htε, hmt⟩ := h _ hε
    obtain ⟨r, hr, hrt⟩ := mem_cone_iff.1 hmt
    have hexp : z + t • w = ∑ u ∈ α, (c u + t * dd u) • toRatVec u := by
      rw [hz, hw]
      simp only [Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib]
    have hrv := coeff_unique_of_independent hα (hrt.symm.trans hexp) v hv
    have h1 : t * (|dd v| + 1) < -c v := (lt_div_iff₀ hA).1 htε
    have h2 : t * dd v ≤ t * |dd v| := mul_le_mul_of_nonneg_left (le_abs_self _) ht.le
    have h3 : 0 ≤ r v := hr v
    nlinarith
  rw [mem_cone_iff]
  refine ⟨fun v => max (c v) 0, fun v => le_max_right _ _, ?_⟩
  rw [hz]
  exact Finset.sum_congr rfl fun v hv => by dsimp only; rw [max_eq_left (hpos v hv)]

theorem subset_of_sum_mem_cone {γ β : Finset (Fin m → ℤ)} (hγ : LinearIndependentGens γ) (hβ : β ⊆ γ)
    (h : ∑ v ∈ γ, toRatVec v ∈ rationalCone β) : γ ⊆ β := by
  intro v hv
  obtain ⟨b, -, hb⟩ := mem_cone_iff.1 h
  have h1 : ∑ u ∈ γ, (fun _ => (1 : ℚ)) u • toRatVec u =
      ∑ u ∈ γ, (if u ∈ β then b u else 0) • toRatVec u := by
    rw [← sum_extend_by_zero hβ b, ← hb]
    simp
  have h2 := coeff_unique_of_independent hγ h1 v hv
  by_contra hvβ
  simp [hvβ] at h2

theorem card_le_of_mem_span {σ γ : Finset (Fin m → ℤ)} (hσ : LinearIndependentGens σ)
    (h : ∀ v ∈ σ, ∃ c : (Fin m → ℤ) → ℚ, toRatVec v = ∑ u ∈ γ, c u • toRatVec u) : σ.card ≤ γ.card := by
  let W : Submodule ℚ (Fin m → ℚ) :=
    Submodule.span ℚ ((γ.image toRatVec : Finset (Fin m → ℚ)) : Set (Fin m → ℚ))
  have hmem : ∀ v ∈ σ, toRatVec v ∈ W := by
    intro v hv
    obtain ⟨c, hc⟩ := h v hv
    rw [hc]
    exact Submodule.sum_mem _ fun u hu => Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hu)))
  have hσ' : LinearIndependent ℚ (fun v : σ => toRatVec (v : Fin m → ℤ)) := hσ
  have hσ'' : LinearIndependent ℚ (fun v : σ => (⟨toRatVec (v : Fin m → ℤ), hmem v v.2⟩ : W)) :=
    LinearIndependent.of_comp W.subtype hσ'
  have h1 := hσ''.fintype_card_le_finrank
  rw [Fintype.card_coe] at h1
  exact h1.trans ((finrank_span_finset_le_card _).trans Finset.card_image_le)

theorem card_le_of_independent_of_cone_subset {σ σ₀ : Finset (Fin m → ℤ)} (hσ : LinearIndependentGens σ) (h : rationalCone σ ⊆ rationalCone σ₀) :
    σ.card ≤ σ₀.card := by
  refine card_le_of_mem_span hσ fun v hv => ?_
  obtain ⟨c, -, hc⟩ := mem_cone_iff.1 (h (generator_mem_cone hv))
  exact ⟨c, hc⟩

end Desingularization.WeakFactorization.Fans.Covering
