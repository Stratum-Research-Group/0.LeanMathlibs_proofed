import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.GoodSubdivision.GoodSubdivisions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsStarStep.StarSteps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.LatticePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.StarCells
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.StarSubdivisionCover
section

open scoped Classical

section

variable {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} {g0 : (ℕ → ℚ) → ℚ} {P : Finset ((ℕ → ℚ) × Finset (ℕ → ℚ))} {τ : Finset (ℕ → ℚ)}
  {a : (ℕ → ℚ) → ℚ} {ε : ℚ} {m : (ℕ → ℚ) × Finset (ℕ → ℚ) → (ℕ → ℚ) → (ℕ → ℚ)}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsStarStep.ray_le_starSubdivision (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsStarStep c g0 P τ a ε m) :
    ∀ p ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.starSubdivision P τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a) ε m, ∀ q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.starSubdivision P τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a) ε m, ∀ r ∈ q.2,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support q.1 r ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support p.1 r ∧ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support q.1 r = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support p.1 r → r ∈ p.2) := by
  intro p' hp' q' hq' r hr
  obtain ⟨p, hp, (⟨hτp, hpe⟩ | ⟨hτp, v, hv, hpe⟩)⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.mem_starSubdivision.mp hp' <;>
  obtain ⟨q, hq, (⟨hτq, hqe⟩ | ⟨hτq, u, hu, hqe⟩)⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.mem_starSubdivision.mp hq' <;> rw [hpe] <;> rw [hqe] at hr ⊢
  · exact S.isCompatibleResolution.ray_compat p hp q hq r hr
  · rcases Finset.mem_insert.mp hr with rfl | hr'
    · rw [S.linearForm_moved_weightedSum hq hτq hu]
      have := S.step_small_at_center p hp hτp q hq hτq
      exact ⟨by linarith, fun h => by linarith⟩
    · rw [S.linearForm_moved_erase hq hτq hu hr']
      exact S.isCompatibleResolution.ray_compat p hp q hq r (Finset.mem_of_mem_erase hr')
  · exact S.moved_ray_le hp hτp hv hq hr
  · rcases Finset.mem_insert.mp hr with rfl | hr'
    · rw [S.linearForm_moved_weightedSum hq hτq hu, S.linearForm_moved_weightedSum hp hτp hv]
      have : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support q.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support p.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a) :=
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.linearForm_le_of_mem_positiveSpan (fun r hr => (S.isCompatibleResolution.ray_compat p hp q hq r hr).1) (S.weightedSum_mem_positiveSpan_cell hτq)
      exact ⟨by linarith, fun _ => Finset.mem_insert_self _ _⟩
    · rw [S.linearForm_moved_erase hq hτq hu hr']
      exact S.moved_ray_le hp hτp hv hq (Finset.mem_of_mem_erase hr')

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.exists_mem_positiveSpan_starCell {R τ : Finset (ℕ → ℚ)} (hτ : τ ⊆ R) {a : (ℕ → ℚ) → ℚ} (ha : ∀ x ∈ τ, 0 < a x)
    (hne : τ.Nonempty) (hwR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a ∉ R) {t : ℕ → ℚ} (ht : t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan R) :
    ∃ v ∈ τ, t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.starCell R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a) v) := by
  obtain ⟨c0, hc0, rfl⟩ := ht
  obtain ⟨v, hv, hmin⟩ := τ.exists_min_image (fun x => c0 x / a x) hne
  set μ := c0 v / a v with hμ
  have hμ0 : 0 ≤ μ := div_nonneg (hc0 v (hτ hv)) (ha v hv).le
  refine ⟨v, hv, fun x => if x = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a then μ else c0 x - μ * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightsOn τ a x, ?_, ?_⟩
  · intro x hx
    dsimp only
    split_ifs with hxw
    · exact hμ0
    · rcases Finset.mem_insert.mp hx with h | hx'
      · exact absurd h hxw
      have hxR := Finset.mem_of_mem_erase hx'
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightsOn
      split_ifs with hxt
      · have h1 : μ ≤ c0 x / a x := hmin x hxt
        have h2 : μ * a x ≤ c0 x := by
          have := mul_le_mul_of_nonneg_right h1 (ha x hxt).le
          rwa [div_mul_cancel₀ _ (ha x hxt).ne'] at this
        linarith
      · rw [mul_zero, sub_zero]; exact hc0 x hxR
  · have hwE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a ∉ R.erase v := fun h => hwR (Finset.mem_of_mem_erase h)
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.starCell
    rw [Finset.sum_insert hwE]
    dsimp only
    rw [if_pos rfl]
    have e1 : ∑ x ∈ R.erase v, (if x = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a then μ else c0 x - μ * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightsOn τ a x) • x =
        ∑ x ∈ R.erase v, (c0 x - μ * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightsOn τ a x) • x :=
      Finset.sum_congr rfl (fun x hx => by
        have hxw : x ≠ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a := fun h => hwE (h ▸ hx)
        rw [if_neg hxw])
    have e2 : ∑ x ∈ R.erase v, (c0 x - μ * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightsOn τ a x) • x = ∑ x ∈ R, (c0 x - μ * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightsOn τ a x) • x := by
      apply Finset.sum_erase
      have : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightsOn τ a v = a v := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightsOn, hv]
      rw [this, hμ, div_mul_cancel₀ _ (ha v hv).ne', sub_self, zero_smul]
    have e3 : ∑ x ∈ R, (c0 x - μ * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightsOn τ a x) • x = ∑ x ∈ R, c0 x • x - μ • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a := by
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.sum_weightsOn_smul a hτ, Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun x _ => by rw [sub_smul, mul_smul])
    rw [e1, e2, e3]
    abel

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.mem_positiveSpan_erase_of_coord_eq_zero {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} {R : Finset (ℕ → ℚ)} (hR : ∀ x ∈ R, x ∈ c.positiveOrthant) {w v : ℕ → ℚ} (hwR : w ∉ R)
    {t : ℕ → ℚ} (ht : t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.starCell R w v)) {j : ℕ} (htj : t j = 0) (hwj : 0 < w j) : t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan (R.erase v) := by
  obtain ⟨b, hb, rfl⟩ := ht
  have hwE : w ∉ R.erase v := fun h => hwR (Finset.mem_of_mem_erase h)
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.starCell at hb htj ⊢
  rw [Finset.sum_insert hwE] at htj ⊢
  have hnn : 0 ≤ (∑ x ∈ R.erase v, b x • x) j := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg (fun x hx => mul_nonneg (hb x (Finset.mem_insert_of_mem hx))
      ((hR x (Finset.mem_of_mem_erase hx)).2 j))
  have hbw : 0 ≤ b w := hb w (Finset.mem_insert_self _ _)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at htj
  have h0 : b w * w j = 0 := by nlinarith [mul_nonneg hbw hwj.le]
  have hb0 : b w = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact h
    · exact absurd h hwj.ne'
  rw [hb0, zero_smul, zero_add]
  exact ⟨b, fun x hx => hb x (Finset.mem_insert_of_mem hx), rfl⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.StarSubdivisionCover
