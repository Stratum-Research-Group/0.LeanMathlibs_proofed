import Desingularization.WeakFactorization.Fans.StarProjectivity.ConesOverStar
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.StarProjectivity
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {d : ℕ}

noncomputable def tentFunctionOnCone (T : SimplicialFan d) (v : Fin d → ℤ) (β : Finset (Fin d → ℤ)) : (Fin d → ℚ) →ₗ[ℚ] ℚ :=
  if h : β ∈ T.cones then Classical.choose (SimplicialFan.hasDual T h (fun w => if w = v then 1 else 0)) else 0

lemma tentFunctionOnCone_generator (T : SimplicialFan d) (v : Fin d → ℤ) {β} (hβ : β ∈ T.cones) :
    ∀ w ∈ β, tentFunctionOnCone T v β (toRatVec w) = if w = v then 1 else 0 := by
  intro w hw
  have hspec := Classical.choose_spec (SimplicialFan.hasDual T hβ (fun w => if w = v then 1 else 0))
  unfold tentFunctionOnCone
  rw [dif_pos hβ]
  exact hspec w hw

noncomputable def tentFunction (T : SimplicialFan d) (v : Fin d → ℤ) (x : Fin d → ℚ) : ℚ :=
  if h : ∃ β ∈ T.cones, x ∈ rationalCone β then tentFunctionOnCone T v (Classical.choose h) x else 0

lemma linearMap_eq_on_cone {s : Finset (Fin d → ℤ)} {ℓ ℓ' : (Fin d → ℚ) →ₗ[ℚ] ℚ}
    (h : ∀ w ∈ s, ℓ (toRatVec w) = ℓ' (toRatVec w)) {x} (hx : x ∈ rationalCone s) : ℓ x = ℓ' x := by
  obtain ⟨c, -, rfl⟩ := StarProjectivity.mem_cone_iff.mp hx
  rw [StarProjectivity.linearMap_sum_smul, StarProjectivity.linearMap_sum_smul]
  exact Finset.sum_congr rfl fun w hw => by rw [h w hw]

lemma tentFunction_eq_on_cone (T : SimplicialFan d) (v : Fin d → ℤ) {β} (hβ : β ∈ T.cones) {x} (hx : x ∈ rationalCone β) :
    tentFunction T v x = tentFunctionOnCone T v β x := by
  have hex : ∃ β ∈ T.cones, x ∈ rationalCone β := ⟨β, hβ, hx⟩
  unfold tentFunction
  rw [dif_pos hex]
  obtain ⟨hβ', hx'⟩ := Classical.choose_spec hex
  have hint : x ∈ rationalCone (Classical.choose hex ∩ β) := by
    rw [← T.cone_inter _ hβ' _ hβ]
    exact ⟨hx', hx⟩
  refine linearMap_eq_on_cone (fun w hw => ?_) hint
  rw [tentFunctionOnCone_generator T v hβ' w (Finset.mem_inter.mp hw).1,
    tentFunctionOnCone_generator T v hβ w (Finset.mem_inter.mp hw).2]

lemma tentFunction_generator (T : SimplicialFan d) (v : Fin d → ℤ) {β} (hβ : β ∈ T.cones) {w} (hw : w ∈ β) :
    tentFunction T v (toRatVec w) = if w = v then 1 else 0 := by
  rw [tentFunction_eq_on_cone T v hβ (StarProjectivity.cast_mem_cone hw)]
  exact tentFunctionOnCone_generator T v hβ w hw

variable {S S' : SimplicialFan d} {τ : Finset (Fin d → ℤ)} {v : Fin d → ℤ}

lemma tentFunctionOnCone_pos (h : IsStarSubdivision S' S τ v) {κ} (hκ : κ ∈ S.cones) (hτκ : τ ⊆ κ) {u} (hu : u ∈ τ) :
    0 < tentFunctionOnCone S' v (insert v (κ.erase u)) (toRatVec u) := by
  have hmem : insert v (κ.erase u) ∈ S'.cones := StarProjectivity.insert_erase_mem_star h hκ hτκ hu
  have hvnot : v ∉ κ.erase u := StarProjectivity.centre_not_mem_erase h hκ hτκ hu
  have hgen := tentFunctionOnCone_generator S' v hmem
  have hℓv : tentFunctionOnCone S' v (insert v (κ.erase u)) (toRatVec v) = 1 := by
    rw [hgen v (Finset.mem_insert_self _ _), if_pos rfl]
  have hℓw : ∀ t ∈ τ, t ≠ u → tentFunctionOnCone S' v (insert v (κ.erase u)) (toRatVec t) = 0 := by
    intro t ht htu
    have htk : t ∈ κ.erase u := Finset.mem_erase.mpr ⟨htu, hτκ ht⟩
    rw [hgen t (Finset.mem_insert_of_mem htk), if_neg (by rintro rfl; exact hvnot htk)]
  obtain ⟨c, hcpos, hcv⟩ := h.2.2.2.1
  have key : tentFunctionOnCone S' v (insert v (κ.erase u)) (toRatVec v)
      = c u * tentFunctionOnCone S' v (insert v (κ.erase u)) (toRatVec u) := by
    rw [hcv, StarProjectivity.linearMap_sum_smul, Finset.sum_eq_single u]
    · intro t ht htu
      rw [hℓw t ht htu, mul_zero]
    · intro h'
      exact absurd hu h'
  have hcu := hcpos u hu
  by_contra hneg
  rw [not_lt] at hneg
  have hnp : c u * tentFunctionOnCone S' v (insert v (κ.erase u)) (toRatVec u) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hcu.le hneg
  linarith

variable {m : ℕ}

lemma concave_of_generators (Δ₀ : RegularFan m) (T : SimplicialFan (m + 1))
    (hl : ∀ σ ∈ T.cones, ∃ σ₀ ∈ Δ₀.cones, projRat '' rationalCone σ ⊆ rationalCone σ₀)
    {σ₀} (h₀ : σ₀ ∈ Δ₀.cones) {σ'} (hσ' : σ' ∈ T.cones) (G : (Fin (m + 1) → ℚ) → ℚ)
    (hlin : ∀ β ∈ T.cones, ∃ Λ : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ, ∀ x ∈ rationalCone β, G x = Λ x)
    (hneg : ∀ β ∈ T.cones, LiesOver σ₀ β → ∀ w ∈ β, G (toRatVec w) ≤ 0 ∧ (G (toRatVec w) = 0 → w ∈ σ'))
    (hzero : ∀ w ∈ σ', G (toRatVec w) = 0) :
    ∀ x ∈ T.support, projRat x ∈ rationalCone σ₀ → G x ≤ 0 ∧ (G x = 0 ↔ x ∈ rationalCone σ') := by
  intro x hxT hxp
  simp only [SimplicialFan.support, Set.mem_iUnion] at hxT
  obtain ⟨β, hβ, hxβ⟩ := hxT
  obtain ⟨γ, hγβ, hxγ, hγ⟩ := StarProjectivity.exists_face_liesOver_of_mem_cone Δ₀ T hl h₀ hβ hxβ hxp
  have hγT : γ ∈ T.cones := T.subset_mem β hβ γ hγβ
  obtain ⟨Λ, hΛ⟩ := hlin γ hγT
  obtain ⟨c, hc0, hcx⟩ := StarProjectivity.mem_cone_iff.mp hxγ
  have hGx : G x = ∑ w ∈ γ, c w * G (toRatVec w) := by
    rw [hΛ x hxγ, hcx, StarProjectivity.linearMap_sum_smul]
    exact Finset.sum_congr rfl fun w hw => by rw [hΛ _ (StarProjectivity.cast_mem_cone hw)]
  have hterm : ∀ w ∈ γ, c w * G (toRatVec w) ≤ 0 := fun w hw =>
    mul_nonpos_of_nonneg_of_nonpos (hc0 w) (hneg γ hγT hγ w hw).1
  have hle : G x ≤ 0 := by
    rw [hGx]
    exact Finset.sum_nonpos hterm
  refine ⟨hle, ⟨fun h0 => ?_, fun hxσ => ?_⟩⟩
  · have hsum : ∑ w ∈ γ, c w * G (toRatVec w) = 0 := by
      rw [← hGx]
      exact h0
    have hz : ∀ w ∈ γ, c w * G (toRatVec w) = 0 := (Finset.sum_eq_zero_iff_of_nonpos hterm).mp hsum
    rw [hcx]
    apply StarProjectivity.sum_mem_cone_of_coeff_eq_zero_off c hc0
    intro w hw hwσ
    rcases mul_eq_zero.mp (hz w hw) with h1 | h1
    · exact h1
    · exact absurd ((hneg γ hγT hγ w hw).2 h1) hwσ
  · obtain ⟨Λ', hΛ'⟩ := hlin σ' hσ'
    obtain ⟨c', -, hcx'⟩ := StarProjectivity.mem_cone_iff.mp hxσ
    rw [hΛ' x hxσ, hcx', StarProjectivity.linearMap_sum_smul]
    refine Finset.sum_eq_zero fun w hw => ?_
    rw [← hΛ' _ (StarProjectivity.cast_mem_cone hw), hzero w hw, mul_zero]

end Desingularization.WeakFactorization.Fans.StarProjectivity
