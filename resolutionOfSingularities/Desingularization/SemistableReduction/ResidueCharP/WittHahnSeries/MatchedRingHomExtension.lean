import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.MatchedApproximation

open scoped NNReal
open Polynomial

namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries
namespace MatchedPairs

variable {F N : Type*} [Field F] [NormedField N]
variable {v : Valuation F ℝ≥0} {M : F → N → Prop}

theorem fstHom_surjective_of_maximal [IsUltrametricDist N] [IsAlgClosed F] [IsAlgClosed N] (hsph : SphericallyCompleteOpen N) (h : IsValuationMatching v M)
    (𝒢 : Subring (F × N)) (hG : ∀ q ∈ 𝒢, M q.1 q.2)
    (hmax : ∀ 𝒢' : Subring (F × N), (∀ q ∈ 𝒢', M q.1 q.2) → 𝒢 ≤ 𝒢' → 𝒢' ≤ 𝒢) : Function.Surjective (fstHom 𝒢) := by
  classical
  have hinv : ∀ c ∈ 𝒢, c.1 ≠ 0 → (c.1⁻¹, c.2⁻¹) ∈ 𝒢 := fun c hc h1 =>
    hmax (fractionSubring 𝒢) (matched_of_mem_fractionSubring h 𝒢 hG) (le_fractionSubring 𝒢) (inv_mem_fractionSubring h 𝒢 hG c hc h1)
  have hmonic : ∀ p : 𝒢[X], p ≠ 0 → ∃ u : 𝒢, (p * Polynomial.C u).Monic := by
    intro p hp
    have hl : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hp
    have hl1 : (p.leadingCoeff : F × N).1 ≠ 0 := fun h0 => hl (fstHom_injective h 𝒢 hG (by rw [map_zero]; exact h0))
    have hl2 : (p.leadingCoeff : F × N).2 ≠ 0 := by
      intro h0
      have := hG _ p.leadingCoeff.2
      rw [h0] at this
      exact hl1 (h.fst_eq_zero_of_snd_eq_zero this)
    refine ⟨⟨_, hinv _ p.leadingCoeff.2 hl1⟩, monic_mul_C_of_leadingCoeff_mul_eq_one ?_⟩
    exact Subtype.ext (Prod.ext (mul_inv_cancel₀ hl1) (mul_inv_cancel₀ hl2))
  have hadj : ∀ (b : F) (y : N), (∀ c, fstHom 𝒢 c ≠ b) → (∀ p : 𝒢[X], M (p.eval₂ (fstHom 𝒢) b) (p.eval₂ (sndHom 𝒢) y)) → False := by
    intro b y hb hp
    have h1 : (b, y) ∈ 𝒢 := hmax (adjoinPair 𝒢 b y) (by
      rintro _ ⟨p, rfl⟩
      rw [fst_eval₂RingHom, snd_eval₂RingHom]
      exact hp p) (le_adjoinPair 𝒢 b y) (mem_adjoinPair 𝒢 b y)
    exact hb ⟨_, h1⟩ rfl
  by_contra hns
  have hns' : ∃ b, ∀ c, fstHom 𝒢 c ≠ b := by
    simpa [Function.Surjective] using hns
  obtain ⟨b, hb⟩ := hns'
  let P : ℕ → Prop := fun n => ∃ p : 𝒢[X], p.Monic ∧ p.natDegree = n ∧ ∃ β, (∀ c, fstHom 𝒢 c ≠ β) ∧ p.eval₂ (fstHom 𝒢) β = 0
  have hP : ∀ p : 𝒢[X], p ≠ 0 → ∀ β, p.eval₂ (fstHom 𝒢) β = 0 → (¬ ∃ c, fstHom 𝒢 c = β) → ∃ m, m ≤ p.natDegree ∧ P m := by
    intro p hp β hβ hc
    obtain ⟨u, hu⟩ := hmonic p hp
    exact ⟨_, natDegree_mul_C_le p u, _, hu, rfl, β, fun c hc' => hc ⟨c, hc'⟩, by rw [eval₂_mul, hβ, zero_mul]⟩
  by_cases hex : ∃ n, P n
  · obtain ⟨p₀, hp₀, hdeg, b₀, hb₀, h0⟩ := Nat.find_spec hex
    obtain ⟨y, hy0, hy⟩ := exists_root_matched_sub_forall h 𝒢 hG b₀ hb₀ p₀ hp₀ h0
    have hne1 : p₀ ≠ 1 := by
      rintro rfl
      simp at h0
    refine hadj b₀ y hb₀ fun p => ?_
    have e := modByMonic_add_div p p₀
    have e1 : p.eval₂ (fstHom 𝒢) b₀ = (p %ₘ p₀).eval₂ (fstHom 𝒢) b₀ := by
      conv_lhs => rw [← e, eval₂_add, eval₂_mul, h0, zero_mul, add_zero]
    have e2 : p.eval₂ (sndHom 𝒢) y = (p %ₘ p₀).eval₂ (sndHom 𝒢) y := by
      conv_lhs => rw [← e, eval₂_add, eval₂_mul, hy0, zero_mul, add_zero]
    rw [e1, e2]
    refine matched_eval₂_of_roots_mem h 𝒢 hG b₀ y hy (Nat.find hex) ?_ _ _ rfl (hdeg ▸ natDegree_modByMonic_lt p hp₀ hne1)
    intro q hq hlt β hβ
    by_contra hc
    obtain ⟨m, hm, hPm⟩ := hP q hq β hβ hc
    exact Nat.find_min hex (lt_of_le_of_lt hm hlt) hPm
  · obtain ⟨y, hy⟩ := exists_matched_sub_forall hsph h 𝒢 hG b hb
    refine hadj b y hb fun p => ?_
    refine matched_eval₂_of_roots_mem h 𝒢 hG b y hy (p.natDegree + 1) ?_ _ p rfl (Nat.lt_succ_self _)
    intro q hq _ β hβ
    by_contra hc
    obtain ⟨m, -, hPm⟩ := hP q hq β hβ hc
    exact hex ⟨m, hPm⟩

theorem exists_ringHom_matched_extending [IsUltrametricDist N] [IsAlgClosed F] [IsAlgClosed N] (hsph : SphericallyCompleteOpen N) (h : IsValuationMatching v M)
    (𝒢₀ : Subring (F × N)) (hG₀ : ∀ q ∈ 𝒢₀, M q.1 q.2) :
    ∃ j : F →+* N, (∀ x, M x (j x)) ∧ ∀ q ∈ 𝒢₀, j q.1 = q.2 := by
  obtain ⟨𝒢, hle, hmx⟩ := zorn_le_nonempty₀ {𝒢 : Subring (F × N) | ∀ q ∈ 𝒢, M q.1 q.2} (by
    intro c hc hch y hy
    refine ⟨sSup c, ?_, fun z hz => le_sSup hz⟩
    intro q hq
    obtain ⟨s, hs, hqs⟩ := (Subring.mem_sSup_of_directedOn ⟨y, hy⟩ hch.directedOn).1 hq
    exact hc hs q hqs) 𝒢₀ hG₀
  have hG : ∀ q ∈ 𝒢, M q.1 q.2 := hmx.prop
  have hsurj := fstHom_surjective_of_maximal hsph h 𝒢 hG fun 𝒢' h1 h2 => hmx.le_of_ge h1 h2
  let E : 𝒢 ≃+* F := RingEquiv.ofBijective (fstHom 𝒢) ⟨fstHom_injective h 𝒢 hG, hsurj⟩
  refine ⟨(sndHom 𝒢).comp (E.symm : F →+* 𝒢), fun x => ?_, fun q hq => ?_⟩
  · have h1 := hG _ (E.symm x).2
    have h2 : ((E.symm x : 𝒢) : F × N).1 = x := E.apply_symm_apply x
    rw [h2] at h1
    exact h1
  · have h1 : E.symm q.1 = ⟨q, hle hq⟩ := by
      rw [RingEquiv.symm_apply_eq]; rfl
    change sndHom 𝒢 (E.symm q.1) = q.2
    rw [h1]; rfl

end MatchedPairs
end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
