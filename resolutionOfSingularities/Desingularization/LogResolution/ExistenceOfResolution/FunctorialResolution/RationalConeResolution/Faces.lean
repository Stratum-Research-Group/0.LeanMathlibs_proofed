import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.PositiveSpans
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.PrimitiveRescaling
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.PrimitiveVectors
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.Faces
section

open scoped Classical

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.mem_of_mem_face {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} {R R' : Finset (ℕ → ℚ)} (hR : ∀ s ∈ R, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsPrimitive c s) (hR0 : ∀ s ∈ R, s ≠ 0)
    (hR' : ∀ x ∈ R', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsPrimitive c x) (hli' : LinearIndependent ℚ (fun x : R' => (x : ℕ → ℚ))) {r : ℕ → ℚ}
    (hr : r ∈ R') (hr0 : r ≠ 0) {cf : (ℕ → ℚ) → ℚ} (hcf : ∀ s ∈ R, 0 ≤ cf s) (hsum : r = ∑ s ∈ R, cf s • s)
    (hs : ∀ s ∈ R, 0 < cf s → s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan R') : r ∈ R := by
  have hex : ∀ s, ∃ d : (ℕ → ℚ) → ℚ, s ∈ R → 0 < cf s → (∀ x ∈ R', 0 ≤ d x) ∧ s = ∑ x ∈ R', d x • x := by
    intro s
    by_cases h : s ∈ R ∧ 0 < cf s
    · obtain ⟨d, hd, he⟩ := hs s h.1 h.2
      exact ⟨d, fun _ _ => ⟨hd, he⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose d hd using hex
  have hterm : ∀ s ∈ R, cf s • s = ∑ x ∈ R', (cf s * d s x) • x := by
    intro s hs
    rcases (hcf s hs).lt_or_eq with hpos | h0
    · have e := congrArg (fun y => cf s • y) (hd s hs hpos).2
      simp only [Finset.smul_sum, smul_smul] at e
      exact e
    · rw [← h0]
      simp
  have hnn : ∀ s ∈ R, ∀ x ∈ R', 0 ≤ cf s * d s x := by
    intro s hs x hx
    rcases (hcf s hs).lt_or_eq with hpos | h0
    · exact mul_nonneg hpos.le ((hd s hs hpos).1 x hx)
    · rw [← h0, zero_mul]
  have hRHS : ∑ x ∈ R', (fun x => if x = r then (1 : ℚ) else 0) x • x = r := by
    rw [Finset.sum_eq_single r (fun b _ hb => by simp [hb]) (fun h => absurd hr h)]
    simp
  have hLHS : ∑ x ∈ R', (∑ s ∈ R, cf s * d s x) • x = r := by
    conv_rhs => rw [hsum]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    exact Finset.sum_congr rfl (fun x _ => Finset.sum_smul)
  have hcu := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.coeff_eq_of_linearIndependent hli' (hLHS.trans hRHS.symm)
  have hzero : ∀ x ∈ R', x ≠ r → ∀ s ∈ R, cf s * d s x = 0 := by
    intro x hx hxr s hs
    have h1 := hcu x hx
    simp only [if_neg hxr] at h1
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun s hs => hnn s hs x hx)).mp h1 s hs
  obtain ⟨s0, hs0, hpos⟩ : ∃ s ∈ R, 0 < cf s := by
    by_contra h
    push Not at h
    apply hr0
    rw [hsum]
    exact Finset.sum_eq_zero (fun s hs => by rw [le_antisymm (h s hs) (hcf s hs), zero_smul])
  have hs0eq : s0 = d s0 r • r := by
    conv_lhs => rw [(hd s0 hs0 hpos).2]
    refine Finset.sum_eq_single r (fun x hx hxr => ?_) (fun h => absurd hr h)
    rcases mul_eq_zero.mp (hzero x hx hxr s0 hs0) with h | h
    · exact absurd h hpos.ne'
    · rw [h, zero_smul]
  have hδ : 0 < d s0 r := by
    rcases ((hd s0 hs0 hpos).1 r hr).lt_or_eq with h | h
    · exact h
    · exfalso
      apply hR0 s0 hs0
      rw [hs0eq, ← h, zero_smul]
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.isPrimitive_eq_of_pos_smul (hR' r hr) (hR s0 hs0) hδ hs0eq]
  exact hs0

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.Faces
