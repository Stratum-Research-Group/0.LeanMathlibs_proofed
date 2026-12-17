import Mathlib
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.IndexDecrease

namespace Desingularization.SemistableReduction.RationalConeComplexes

open AddSubgroup

theorem relIndex_eq_relIndex_map {G : Type*} [AddCommGroup G] (φ : G →+ ℚ) (X Y : AddSubgroup G)
    (hXY : X ≤ Y) (hk : ∀ y ∈ Y, φ y = 0 → y ∈ X) :
    X.relIndex Y = (X.map φ).relIndex (Y.map φ) := by
  rw [← relIndex_comap, ← inf_relIndex_right (comap φ (map φ X)) Y, ← inf_relIndex_right X Y]
  congr 1
  ext y
  simp only [mem_inf, mem_comap, mem_map]
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨⟨y, hx, rfl⟩, hy⟩
  · rintro ⟨⟨x, hx, hxy⟩, hy⟩
    refine ⟨?_, hy⟩
    have h1 : y - x ∈ X := hk _ (Y.sub_mem hy (hXY hx)) (by rw [map_sub, hxy, sub_self])
    simpa using X.add_mem h1 hx

theorem relIndex_zmultiples_intCast (k : ℤ) :
    (zmultiples (k : ℚ)).relIndex (zmultiples (1 : ℚ)) = k.natAbs := by
  have h1 : (⊤ : AddSubgroup ℤ).map (Int.castAddHom ℚ) = zmultiples (1 : ℚ) := by
    ext q
    simp only [mem_map, mem_top, true_and, mem_zmultiples_iff, Int.coe_castAddHom, zsmul_eq_mul, mul_one]
  have h2 : (zmultiples (k : ℚ)).comap (Int.castAddHom ℚ) = zmultiples k := by
    ext j
    simp only [mem_comap, mem_zmultiples_iff, Int.coe_castAddHom, zsmul_eq_mul, smul_eq_mul]
    constructor
    · rintro ⟨m, hm⟩; exact ⟨m, by exact_mod_cast hm⟩
    · rintro ⟨m, hm⟩; exact ⟨m, by exact_mod_cast hm⟩
  rw [← h1, ← relIndex_comap, h2, relIndex_top_right, Int.index_zmultiples]

theorem exists_int_eq_and_sub_zsmul_mem_of_mem_closure {r : ℕ} (S : Set (RatVec r)) (E : AddSubgroup (RatVec r)) (c : RatVec r) (φ : RatVec r →ₗ[ℚ] ℚ)
    (hc : φ c = 1) (hE : ∀ e ∈ E, φ e = 0) (hS : ∀ a ∈ S, a = c ∨ a ∈ E) :
    ∀ x ∈ AddSubgroup.closure S, ∃ k : ℤ, φ x = k ∧ x - k • c ∈ E := by
  intro x hx
  induction hx using AddSubgroup.closure_induction with
  | mem a ha =>
    rcases hS a ha with h | h
    · subst h
      exact ⟨1, by simp [hc], by simp⟩
    · exact ⟨0, by simp [hE a h], by simpa using h⟩
  | zero => exact ⟨0, by simp, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨k, hk, hkE⟩ := ihx
    obtain ⟨l, hl, hlE⟩ := ihy
    refine ⟨k + l, by simp [hk, hl], ?_⟩
    have h := E.add_mem hkE hlE
    convert h using 1
    rw [add_zsmul]; abel
  | neg x _ ih =>
    obtain ⟨k, hk, hkE⟩ := ih
    refine ⟨-k, by simp [hk], ?_⟩
    have h := E.neg_mem hkE
    convert h using 1
    rw [neg_zsmul]; abel

theorem eq_zero_of_mem_closure_of_forall_eq_zero {r : ℕ} (S : Set (RatVec r)) (φ : RatVec r →ₗ[ℚ] ℚ) (h : ∀ a ∈ S, φ a = 0) :
    ∀ x ∈ AddSubgroup.closure S, φ x = 0 := by
  intro x hx
  induction hx using AddSubgroup.closure_induction with
  | mem a ha => exact h a ha
  | zero => simp
  | add x y _ _ ihx ihy => simp [ihx, ihy]
  | neg x _ ih => simp [ih]

theorem exists_dualForm_of_isLinearIndep {r : ℕ} (ρ : Finset (RatVec r)) (hρ : IsLinearIndep ρ) (b : RatVec r) (hb : b ∈ ρ) :
    ∃ f : RatVec r →ₗ[ℚ] ℚ, f b = 1 ∧ ∀ a ∈ ρ, a ≠ b → f a = 0 := by
  classical
  have hρ' : LinearIndepOn ℚ id (ρ : Set (RatVec r)) := hρ
  let B := Module.Basis.extend hρ'
  have hs := hρ'.subset_extend (Set.subset_univ _)
  have hB : ∀ a (ha : a ∈ ρ), B ⟨a, hs ha⟩ = a := by
    intro a ha; simp [B, Module.Basis.coe_extend]
  refine ⟨B.coord ⟨b, hs hb⟩, ?_, ?_⟩
  · have e : B.coord ⟨b, hs hb⟩ (B ⟨b, hs hb⟩) = 1 := by
      rw [Module.Basis.coord_apply, Module.Basis.repr_self]; simp
    rwa [hB b hb] at e
  · intro a ha hab
    have e : B.coord ⟨b, hs hb⟩ (B ⟨a, hs ha⟩) = 0 := by
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      simp [hab]
    rwa [hB a ha] at e

end Desingularization.SemistableReduction.RationalConeComplexes
