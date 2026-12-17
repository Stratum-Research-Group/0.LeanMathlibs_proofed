import Desingularization.WeakFactorization.Fans.Cobordism.UpperHeight
import Desingularization.WeakFactorization.Fans.Cobordism.AdmissibleCones
import Desingularization.WeakFactorization.Fans.Covering.FullCones
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.Cobordism
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {m : ℕ}

theorem lexAbove_mem_cones {Δ : RegularFan m} {σ₀ : Finset (Fin m → ℤ)} (h0 : σ₀ ∈ Δ.cones) (p : Fin m → ℤ) :
    lexAbove σ₀ p ∈ Δ.cones := by
  exact Δ.face_mem σ₀ h0 _ (Finset.filter_subset _ _)

theorem mem_of_mem_of_toRatVec_mem_cone {Δ : RegularFan m} {W Q : Finset (Fin m → ℤ)} (hW : W ∈ Δ.cones) (hQ : Q ∈ Δ.cones)
    {w : Fin m → ℤ} (hw : w ∈ W) (hq : toRatVec w ∈ rationalCone Q) : w ∈ Q := by
  have hwW : toRatVec w ∈ rationalCone W := Cobordism.toRatVec_mem_cone hw
  have hWQ : toRatVec w ∈ rationalCone (W ∩ Q) := by
    rw [← Δ.cone_inter W hW Q hQ]
    exact ⟨hwW, hq⟩
  obtain ⟨c, -, hcx⟩ := Cobordism.mem_cone_iff.mp hWQ
  rw [Cobordism.sum_smul_toRatVec_eq_sum_ite Finset.inter_subset_left c] at hcx
  have hw1 : toRatVec w = ∑ v ∈ W, (if v = w then (1 : ℚ) else 0) • toRatVec v := by
    rw [Finset.sum_eq_single w]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hn
      exact absurd hw hn
  have key := Cobordism.coeffs_eq_of_linearIndependent (Cobordism.linearIndependent_of_mem_cones hW)
    (hw1.symm.trans hcx) w hw
  rw [if_pos rfl] at key
  by_cases hm : w ∈ W ∩ Q
  · exact (Finset.mem_inter.mp hm).2
  · rw [if_neg hm] at key
    exact absurd key one_ne_zero

theorem lowerVertex_ne_upperVertex {Δ₀ Δ' : RegularFan m} {ψ : (Fin m → ℚ) → ℚ} (h : CobordismHypotheses Δ₀ Δ' ψ) {w : Fin m → ℤ}
    (hw : w ∈ rays Δ') (v : Fin m → ℤ) : lowerVertex v ≠ upperVertex Δ₀ Δ' ψ w := by
  intro heq
  have h1 := congrFun heq (Fin.last m)
  rw [lowerVertex_last, upperVertex_last] at h1
  have hpos := (upperHeightIntegralOnRays Δ₀ Δ' ψ h w hw).2
  omega

theorem maximalConesOver_eq {Δ₀ Δ' : RegularFan m} {ψ : (Fin m → ℚ) → ℚ} (h : CobordismHypotheses Δ₀ Δ' ψ)
    {σ₀ : Finset (Fin m → ℤ)} (h0 : σ₀ ∈ Δ₀.cones) {C : Finset (Fin (m + 1) → ℤ)}
    (hC : C ∈ maximalConesOver Δ₀ Δ' ψ σ₀) :
    ∃ p ∈ σ₀, ∃ Q ∈ Δ'.cones, rationalCone Q ⊆ rationalCone (lexAbove σ₀ p) ∧ Q.card = (lexAbove σ₀ p).card ∧
      C = (σ₀.filter (fun v => toLex v ≤ toLex p)).image lowerVertex ∪ Q.image (upperVertex Δ₀ Δ' ψ) := by
  rw [maximalConesOver, Finset.mem_filter] at hC
  obtain ⟨hCc, hCproj, hCcard⟩ := hC
  obtain ⟨P, Q, hadm, rfl⟩ := conesOverAreAdmissible Δ₀ Δ' ψ h C hCc σ₀ h0 hCproj
  obtain ⟨-, hPσ, hQ, hQσ, hQlex⟩ := hadm
  have hQrays : ∀ w ∈ Q, w ∈ rays Δ' := fun w hw => mem_rays_iff.mpr ⟨Q, hQ, hw⟩
  have hdisj : Disjoint (P.image lowerVertex) (Q.image (upperVertex Δ₀ Δ' ψ)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨w, hw, hw'⟩ := Finset.mem_image.mp hx2
    exact lowerVertex_ne_upperVertex h (hQrays w hw) a hw'.symm
  have hcardC : (P.image lowerVertex ∪ Q.image (upperVertex Δ₀ Δ' ψ)).card = P.card + Q.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ lowerVertex_injective,
      Finset.card_image_of_injective _ (upperVertex_injective Δ₀ Δ' ψ)]
  rw [hcardC] at hCcard
  have hQle0 : Q.card ≤ σ₀.card := Covering.card_le_of_cone_subset hQ hQσ
  have hPne : P.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    rw [Finset.card_empty] at hCcard
    omega
  obtain ⟨p, hpP, hpmax⟩ := Finset.exists_max_image P (fun v => toLex v) hPne
  have hpσ : p ∈ σ₀ := hPσ hpP
  have hPL : P ⊆ σ₀.filter (fun v => toLex v ≤ toLex p) :=
    fun v hv => Finset.mem_filter.mpr ⟨hPσ hv, hpmax v hv⟩
  have hQU : Q.card ≤ (lexAbove σ₀ p).card := Covering.card_le_of_cone_subset hQ (hQlex p hpP)
  have hunion : σ₀.filter (fun v => toLex v ≤ toLex p) ∪ lexAbove σ₀ p = σ₀ := by
    ext v
    simp only [lexAbove, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hv, -⟩ | ⟨hv, -⟩) <;> exact hv
    · intro hv
      rcases le_total (toLex v) (toLex p) with hvp | hvp
      · exact Or.inl ⟨hv, hvp⟩
      · exact Or.inr ⟨hv, hvp⟩
  have hinter : σ₀.filter (fun v => toLex v ≤ toLex p) ∩ lexAbove σ₀ p = {p} := by
    ext v
    simp only [lexAbove, Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨-, hvp⟩, -, hpv⟩
      exact toLex.injective (le_antisymm hvp hpv)
    · rintro rfl
      exact ⟨⟨hpσ, le_rfl⟩, hpσ, le_rfl⟩
  have hLU := Finset.card_union_add_card_inter (σ₀.filter (fun v => toLex v ≤ toLex p)) (lexAbove σ₀ p)
  rw [hunion, hinter, Finset.card_singleton] at hLU
  have hPle := Finset.card_le_card hPL
  have hPeq : P = σ₀.filter (fun v => toLex v ≤ toLex p) := Finset.eq_of_subset_of_card_le hPL (by omega)
  refine ⟨p, hpσ, Q, hQ, hQlex p hpP, by omega, ?_⟩
  rw [hPeq]

end Desingularization.WeakFactorization.Fans.Cobordism
