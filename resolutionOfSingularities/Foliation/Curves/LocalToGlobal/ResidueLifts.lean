import Foliation.Curves.LocalToGlobal.SettingAlgebraicStage
import Foliation.Curves.Local.Derivations.TowerSnoc
import Foliation.Curves.Local.BoundedCase.GoodChartStatements

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.BoundedCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem exists_lift_div_of_ne_zero (S : StrictHenselianSetting k Ω E) (hpT : S.centrePrime.IsPrime)
    (hO : (S.localRing : Set E) = {z | ∃ a b : S.affineRing, b ∉ S.centrePrime ∧ z = (a : E) / (b : E)})
    (hsurj : ∀ a ∈ S.residueField, ∃ h ∈ S.localRing, S.residueMap h = a)
    (hzero : ∀ h ∈ S.localRing, S.residueMap h = 0 ↔ (h = 0 ∨ h⁻¹ ∉ S.localRing)) {x : Ω} (hx : x ∈ S.residueField) (hx0 : x ≠ 0) :
    ∃ a b : S.affineRing, a ∉ S.centrePrime ∧ b ∉ S.centrePrime ∧ S.residueMap ((a : E) / (b : E)) = x := by
  obtain ⟨h, hh, rfl⟩ := hsurj x hx
  have hh' : h ∈ (S.localRing : Set E) := hh
  rw [hO] at hh'
  obtain ⟨a, b, hb, rfl⟩ := hh'
  refine ⟨a, b, ?_, hb, rfl⟩
  intro ha
  have hnz := (not_congr (hzero _ hh)).mp hx0
  push_neg at hnz
  obtain ⟨hne, hinv⟩ := hnz
  have hinv' : ((a : E) / (b : E))⁻¹ ∈ (S.localRing : Set E) := hinv
  rw [hO] at hinv'
  obtain ⟨c, d, hd, he⟩ := hinv'
  have hb0 : (b : E) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact S.centrePrime.zero_mem)
  have hd0 : (d : E) ≠ 0 := fun h0 => hd (by rw [show d = 0 from Subtype.ext h0]; exact S.centrePrime.zero_mem)
  have ha0 : (a : E) ≠ 0 := fun h0 => hne (by rw [h0, zero_div])
  have hbd : b * d = a * c := by
    apply Subtype.ext
    rw [inv_div, div_eq_div_iff ha0 hd0] at he
    simp only [MulMemClass.coe_mul]
    linear_combination he
  have : b * d ∈ S.centrePrime := hbd ▸ S.centrePrime.mul_mem_right c ha
  rcases hpT.mem_or_mem this with h1 | h1
  · exact hb h1
  · exact hd h1

theorem yy_mem_ne_zero {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω} {n : ℕ} {z : Fin n → Ω} {T' : BlockTower Ω}
    (hT : IsMaxThickTowerWithDenseBlock K F T z T') (p : T'.Index) : T'.elemAt p ∈ K ∧ T'.elemAt p ≠ 0 := by
  obtain ⟨-, hTK, hzK, h0, hpos, hTw, -⟩ := hT
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · have e := h0 hn
      subst e
      exact hTK p
    · have e := hpos hn
      subst e
      rcases BlockTower.snoc_idx_cases T z p with ⟨p', rfl⟩ | ⟨t, rfl⟩
      · rw [BlockTower.yy_castSuccIdx]; exact hTK p'
      · rw [BlockTower.yy_lastIdx]; exact hzK t
  · obtain ⟨j, t⟩ := p
    exact (hTw j).2.2.1.ne_zero t

end Foliation.Curves.LocalToGlobal
