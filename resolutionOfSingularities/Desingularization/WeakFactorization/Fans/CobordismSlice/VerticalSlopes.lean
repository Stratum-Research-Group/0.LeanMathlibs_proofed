import Desingularization.WeakFactorization.Fans.CobordismSlice.PrimitiveImage
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.CobordismSlice
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {m : ℕ}

theorem mem_support {S : SimplicialFan (m + 1)} {x : Fin (m + 1) → ℚ} :
    x ∈ S.support ↔ ∃ σ ∈ S.cones, x ∈ rationalCone σ := by
  simp only [SimplicialFan.support, Set.mem_iUnion, exists_prop]

theorem eq_zero_of_projection_eq_zero {S : SimplicialFan (m + 1)} {Δ Δ' : RegularFan m} (hc : IsToricCobordism S Δ Δ') {x : Fin (m + 1) → ℚ}
    (hx : x ∈ S.support) (h0 : projRat x = 0) : x = 0 := by
  obtain ⟨σ, hσ, hxσ⟩ := mem_support.mp hx
  have h0mem : (0 : Fin (m + 1) → ℚ) ∈ rationalCone σ :=
    ⟨fun _ => 0, fun _ => le_refl 0, by simp⟩
  have hp : projRat x = -projRat (0 : Fin (m + 1) → ℚ) := by
    rw [h0]; funext i; simp [projRat]
  exact (hc.eq_zero_of_projRat_eq_neg σ hσ x hxσ 0 h0mem hp).1

theorem vertical_mem_span {S : SimplicialFan (m + 1)} {σ : Finset (Fin (m + 1) → ℤ)} (hσ : σ ∈ S.cones) (hn : ¬ ProjectionIndependent σ) :
    ∃ e : (Fin (m + 1) → ℤ) → ℚ, vertical = ∑ v ∈ σ, e v • toRatVec v := by
  unfold ProjectionIndependent at hn
  rw [Fintype.not_linearIndependent_iff] at hn
  obtain ⟨g, hg, i₀, hi₀⟩ := hn
  have hli := S.linearIndependent σ hσ
  rw [Fintype.linearIndependent_iff] at hli
  set w : Fin (m + 1) → ℚ := ∑ i : (σ : Set (Fin (m + 1) → ℤ)), g i • toRatVec (i : Fin (m + 1) → ℤ) with hw
  have hproj : ∀ j : Fin m, w j.castSucc = 0 := by
    intro j
    have := congrFun hg j
    simpa [hw, Finset.sum_apply, projRat] using this
  have hw0 : w ≠ 0 := by
    intro h
    exact hi₀ (hli g h i₀)
  set t := w (Fin.last m) with htdef
  have ht : t ≠ 0 := by
    intro h
    apply hw0
    funext j
    rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
    · exact hproj k
    · exact h
  have hwv : w = t • vertical := by
    funext j
    rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
    · simp [vertical, hproj k, Fin.castSucc_ne_last]
    · simp [vertical, htdef]
  refine ⟨fun v => if h : v ∈ σ then g ⟨v, h⟩ / t else 0, ?_⟩
  have hsum : ∑ v ∈ σ, (if h : v ∈ σ then g ⟨v, h⟩ / t else 0) • toRatVec v
      = t⁻¹ • w := by
    rw [hw, Finset.smul_sum, ← Finset.sum_coe_sort σ]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [dif_pos i.2, smul_smul, div_eq_inv_mul]
    rfl
  rw [hsum, hwv, smul_smul, inv_mul_cancel₀ ht, one_smul]

theorem exists_circuit_subset {S : SimplicialFan (m + 1)} :
    ∀ n, ∀ σ : Finset (Fin (m + 1) → ℤ), σ.card = n → σ ∈ S.cones → ¬ ProjectionIndependent σ →
      ∃ κ ⊆ σ, IsFanCircuit S κ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro σ hcard hσ hn
    by_cases hmin : ∀ τ ⊂ σ, ProjectionIndependent τ
    · exact ⟨σ, subset_rfl, hσ, hn, hmin⟩
    · push Not at hmin
      obtain ⟨τ, hτσ, hτ⟩ := hmin
      have hτc : τ ∈ S.cones := S.subset_mem σ hσ τ hτσ.subset
      obtain ⟨κ, hκτ, hκ⟩ := ih τ.card (hcard ▸ Finset.card_lt_card hτσ) τ rfl hτc hτ
      exact ⟨κ, hκτ.trans hτσ.subset, hκ⟩

private theorem rationalCone_mono {κ σ : Finset (Fin (m + 1) → ℤ)} (h : κ ⊆ σ) :
    rationalCone κ ⊆ rationalCone σ := by
  rintro x ⟨c, hc, rfl⟩
  refine ⟨fun v => if v ∈ κ then c v else 0, ?_, ?_⟩
  · intro v
    dsimp only
    split_ifs
    · exact hc v
    · exact le_refl 0
  · symm
    rw [← Finset.sum_subset h]
    · refine Finset.sum_congr rfl ?_
      intro v hv
      dsimp only
      rw [if_pos hv]
    · intro v _ hv
      dsimp only
      rw [if_neg hv, zero_smul]

theorem vertical_slope_ne {S : SimplicialFan (m + 1)} {F : (Fin (m + 1) → ℚ) → ℚ} {a : ℚ} (hw : ¬ IsWallValue S F a)
    {σ : Finset (Fin (m + 1) → ℤ)} (hσ : σ ∈ S.cones) (hn : ¬ ProjectionIndependent σ)
    {ℓ : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ} (hl : LinearOnCone F σ ℓ) : ℓ vertical ≠ a := by
  intro ha
  obtain ⟨κ, hκσ, hκ⟩ := exists_circuit_subset σ.card σ rfl hσ hn
  exact hw ⟨κ, ℓ, hκ, fun x hx => hl x (rationalCone_mono hκσ hx), ha⟩

end Desingularization.WeakFactorization.Fans.CobordismSlice
