import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.MatchedRoots

open scoped NNReal
open Polynomial

namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries
namespace MatchedPairs


variable {F N : Type*} [Field F] [NormedField N]
variable {v : Valuation F ℝ≥0} {M : F → N → Prop}

def fstHom (𝒢 : Subring (F × N)) : 𝒢 →+* F := (RingHom.fst F N).comp 𝒢.subtype
def sndHom (𝒢 : Subring (F × N)) : 𝒢 →+* N := (RingHom.snd F N).comp 𝒢.subtype

theorem fstHom_injective (h : IsValuationMatching v M) (𝒢 : Subring (F × N)) (hG : ∀ q ∈ 𝒢, M q.1 q.2) : Function.Injective (fstHom 𝒢) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have h1 : (c : F × N).1 = 0 := hc
  have h2 := hG c c.2
  rw [h1] at h2
  exact Subtype.ext (Prod.ext h1 (h.snd_eq_zero_of_fst_eq_zero h2))

theorem matched_sub_of_valuation_le (h : IsValuationMatching v M) (𝒢 : Subring (F × N)) (hG : ∀ q ∈ 𝒢, M q.1 q.2) (b : F) (y : N) (c d : 𝒢)
    (hle : v (b - fstHom 𝒢 c) ≤ v (b - fstHom 𝒢 d)) (hg : M (b - fstHom 𝒢 c) (y - sndHom 𝒢 c)) : M (b - fstHom 𝒢 d) (y - sndHom 𝒢 d) := by
  have h1 := h.agreeAtLevel_of_le hg hle
  have h2 : M (fstHom 𝒢 (c - d)) (sndHom 𝒢 (c - d)) := hG _ (c - d).2
  have h3 : v (fstHom 𝒢 (c - d)) ≤ v (b - fstHom 𝒢 d) := by
    have e : fstHom 𝒢 (c - d) = (b - fstHom 𝒢 d) - (b - fstHom 𝒢 c) := by rw [map_sub]; ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le le_rfl hle)
  have h4 := h.add _ _ _ _ _ h1 (h.agreeAtLevel_of_le h2 h3)
  have e1 : b - fstHom 𝒢 c + fstHom 𝒢 (c - d) = b - fstHom 𝒢 d := by rw [map_sub]; ring
  have e2 : y - sndHom 𝒢 c + sndHom 𝒢 (c - d) = y - sndHom 𝒢 d := by rw [map_sub]; ring
  rw [e1, e2] at h4
  exact h4.matched_of_valuation_eq rfl

theorem matched_eval₂_of_roots_mem [IsAlgClosed F] (h : IsValuationMatching v M) (𝒢 : Subring (F × N)) (hG : ∀ q ∈ 𝒢, M q.1 q.2) (b : F) (y : N)
    (hgood : ∀ c : 𝒢, M (b - fstHom 𝒢 c) (y - sndHom 𝒢 c)) (n : ℕ)
    (hn : ∀ p : 𝒢[X], p ≠ 0 → p.natDegree < n → ∀ β, p.eval₂ (fstHom 𝒢) β = 0 → ∃ c, fstHom 𝒢 c = β) :
    ∀ (k : ℕ) (p : 𝒢[X]), p.natDegree = k → k < n → M (p.eval₂ (fstHom 𝒢) b) (p.eval₂ (sndHom 𝒢) y) := by
  intro k
  induction k with
  | zero =>
    intro p hp _
    rw [eq_C_of_natDegree_eq_zero hp, eval₂_C, eval₂_C]
    exact hG _ (p.coeff 0).2
  | succ k ih =>
    intro p hp hk
    have hp0 : p ≠ 0 := by
      rintro rfl
      simp at hp
    have hdeg : p.degree ≠ 0 := by
      rw [degree_eq_natDegree hp0, hp]
      exact_mod_cast Nat.succ_ne_zero k
    obtain ⟨β, hβ⟩ := IsAlgClosed.exists_eval₂_eq_zero_of_injective (fstHom 𝒢) (fstHom_injective h 𝒢 hG) p hdeg
    obtain ⟨c, rfl⟩ := hn p hp0 (hp ▸ hk) β hβ
    have hroot : p.IsRoot c := by
      apply fstHom_injective h 𝒢 hG
      rw [map_zero, ← hβ, eval₂_at_apply]
    have hfac := mul_divByMonic_eq_iff_isRoot.2 hroot
    have hq : (p /ₘ (X - Polynomial.C c)).natDegree = k := by
      rw [natDegree_divByMonic _ (monic_X_sub_C c), hp, natDegree_X_sub_C]; rfl
    have := ih _ hq (Nat.lt_of_succ_lt hk)
    rw [← hfac, eval₂_mul, eval₂_mul, eval₂_sub, eval₂_sub, eval₂_X, eval₂_X, eval₂_C, eval₂_C]
    exact h.mul _ _ _ _ (hgood c) this

noncomputable def adjoinPair (𝒢 : Subring (F × N)) (b : F) (y : N) : Subring (F × N) := (eval₂RingHom 𝒢.subtype (b, y)).range

theorem le_adjoinPair (𝒢 : Subring (F × N)) (b : F) (y : N) : 𝒢 ≤ adjoinPair 𝒢 b y := fun q hq =>
  ⟨Polynomial.C ⟨q, hq⟩, by simp⟩

theorem mem_adjoinPair (𝒢 : Subring (F × N)) (b : F) (y : N) : (b, y) ∈ adjoinPair 𝒢 b y := ⟨X, by simp⟩

theorem fst_eval₂RingHom (𝒢 : Subring (F × N)) (b : F) (y : N) (p : 𝒢[X]) :
    (eval₂RingHom 𝒢.subtype (b, y) p).1 = p.eval₂ (fstHom 𝒢) b := by
  have := hom_eval₂ p 𝒢.subtype (RingHom.fst F N) (b, y)
  simpa [fstHom] using this

theorem snd_eval₂RingHom (𝒢 : Subring (F × N)) (b : F) (y : N) (p : 𝒢[X]) :
    (eval₂RingHom 𝒢.subtype (b, y) p).2 = p.eval₂ (sndHom 𝒢) y := by
  have := hom_eval₂ p 𝒢.subtype (RingHom.snd F N) (b, y)
  simpa [sndHom] using this

def fractionSubring (𝒢 : Subring (F × N)) : Subring (F × N) where
  carrier := {q | ∃ a ∈ 𝒢, ∃ c ∈ 𝒢, c.1 ≠ 0 ∧ c.2 ≠ 0 ∧ q * c = a}
  mul_mem' := by
    rintro q q' ⟨a, ha, c, hc, h1, h2, e⟩ ⟨a', ha', c', hc', h1', h2', e'⟩
    exact ⟨a * a', 𝒢.mul_mem ha ha', c * c', 𝒢.mul_mem hc hc', mul_ne_zero h1 h1', mul_ne_zero h2 h2', by rw [← e, ← e']; ring⟩
  one_mem' := ⟨1, 𝒢.one_mem, 1, 𝒢.one_mem, one_ne_zero, one_ne_zero, by simp⟩
  add_mem' := by
    rintro q q' ⟨a, ha, c, hc, h1, h2, e⟩ ⟨a', ha', c', hc', h1', h2', e'⟩
    exact ⟨a * c' + a' * c, 𝒢.add_mem (𝒢.mul_mem ha hc') (𝒢.mul_mem ha' hc), c * c', 𝒢.mul_mem hc hc', mul_ne_zero h1 h1',
      mul_ne_zero h2 h2', by rw [← e, ← e']; ring⟩
  zero_mem' := ⟨0, 𝒢.zero_mem, 1, 𝒢.one_mem, one_ne_zero, one_ne_zero, by simp⟩
  neg_mem' := by
    rintro q ⟨a, ha, c, hc, h1, h2, e⟩
    exact ⟨-a, 𝒢.neg_mem ha, c, hc, h1, h2, by rw [← e]; ring⟩

theorem le_fractionSubring (𝒢 : Subring (F × N)) : 𝒢 ≤ fractionSubring 𝒢 := fun q hq => ⟨q, hq, 1, 𝒢.one_mem, one_ne_zero, one_ne_zero, by simp⟩

theorem matched_of_mem_fractionSubring (h : IsValuationMatching v M) (𝒢 : Subring (F × N)) (hG : ∀ q ∈ 𝒢, M q.1 q.2) : ∀ q ∈ fractionSubring 𝒢, M q.1 q.2 := by
  rintro q ⟨a, ha, c, hc, h1, h2, e⟩
  have e1 : q.1 = a.1 * c.1⁻¹ := by rw [← e]; simp [h1]
  have e2 : q.2 = a.2 * c.2⁻¹ := by rw [← e]; simp [h2]
  rw [e1, e2]
  exact h.mul _ _ _ _ (hG a ha) (h.inv (hG c hc))

theorem inv_mem_fractionSubring (h : IsValuationMatching v M) (𝒢 : Subring (F × N)) (hG : ∀ q ∈ 𝒢, M q.1 q.2) (c : F × N) (hc : c ∈ 𝒢) (h1 : c.1 ≠ 0) :
    (c.1⁻¹, c.2⁻¹) ∈ fractionSubring 𝒢 := by
  have h2 : c.2 ≠ 0 := by
    intro h0
    have := hG c hc
    rw [h0] at this
    exact h1 (h.fst_eq_zero_of_snd_eq_zero this)
  exact ⟨1, 𝒢.one_mem, c, hc, h1, h2, Prod.ext (by simp [h1]) (by simp [h2])⟩

end MatchedPairs
end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
