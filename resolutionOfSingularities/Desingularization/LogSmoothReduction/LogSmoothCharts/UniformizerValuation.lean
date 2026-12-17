import Mathlib

open scoped NNReal

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.ToricMonomials

universe u

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0}

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.val_eq_one_of_isUnit {x : vk.integer} (hx : IsUnit x) : vk (x : k) = 1 :=
  (Valuation.integer.integers vk).one_of_isUnit hx

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.isUnit_of_val_eq_one {x : vk.integer} (hx : vk (x : k) = 1) : IsUnit x := by
  have h0 : (x : k) ≠ 0 := by intro h; rw [h, map_zero] at hx; exact zero_ne_one hx
  exact (Valuation.integer.integers vk).isUnit_of_one (Ne.isUnit h0) hx

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.val_lt_one_of_not_isUnit {x : vk.integer} (hx : ¬ IsUnit x) : vk (x : k) < 1 :=
  lt_of_le_of_ne x.2 fun h => hx (Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.isUnit_of_val_eq_one h)

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.mem_integer_of_val_eq_one {u : k} (hu : vk u = 1) : u ∈ vk.integer := hu.le

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.inv_mem_integer_of_val_eq_one {u : k} (hu : vk u = 1) : u⁻¹ ∈ vk.integer := by
  show vk u⁻¹ ≤ 1
  rw [map_inv₀, hu, inv_one]

variable {O' : Type u} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] (κ' : O' ≃+* vk.integer)

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.map_uniformizer_ne_zero {ϖ : O'} (hϖ : Irreducible ϖ) : ((κ' ϖ : vk.integer) : k) ≠ 0 := by
  intro h
  exact hϖ.ne_zero (κ'.injective (by rw [map_zero]; exact Subtype.ext h))

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.valuation_map_uniformizer_lt_one {ϖ : O'} (hϖ : Irreducible ϖ) : vk ((κ' ϖ : vk.integer) : k) < 1 :=
  Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.val_lt_one_of_not_isUnit fun h => hϖ.not_isUnit ((isUnit_map_iff κ' ϖ).1 h)

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.valuation_map_uniformizer_pos {ϖ : O'} (hϖ : Irreducible ϖ) : 0 < vk ((κ' ϖ : vk.integer) : k) := by
  rw [pos_iff_ne_zero, ne_eq, map_eq_zero]; exact Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.map_uniformizer_ne_zero κ' hϖ

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.exists_unit_zpow {ϖ : O'} (hϖ : Irreducible ϖ) {c : k} (hc : c ≠ 0) :
    ∃ (u : k) (v : ℤ), vk u = 1 ∧ c = u * ((κ' ϖ : vk.integer) : k) ^ v := by
  have key : ∀ c : k, c ≠ 0 → vk c ≤ 1 → ∃ (u : k) (m : ℕ), vk u = 1 ∧ c = u * ((κ' ϖ : vk.integer) : k) ^ m := by
    intro c hc hc1
    have hc' : κ'.symm ⟨c, hc1⟩ ≠ 0 := by
      intro h
      apply hc
      have := congrArg κ' h
      rw [RingEquiv.apply_symm_apply, map_zero] at this
      exact congrArg Subtype.val this
    obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc' hϖ
    refine ⟨((κ' u : vk.integer) : k), m, Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.val_eq_one_of_isUnit ((isUnit_map_iff κ' _).2 u.isUnit), ?_⟩
    have := congrArg (fun x => ((κ' x : vk.integer) : k)) hu
    simp only [RingEquiv.apply_symm_apply, map_mul, map_pow] at this
    exact this
  by_cases h1 : vk c ≤ 1
  · obtain ⟨u, m, hu, rfl⟩ := key c hc h1
    exact ⟨u, m, hu, by rw [zpow_natCast]⟩
  · have hc2 : vk c⁻¹ ≤ 1 := by
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 h1))
    obtain ⟨u, m, hu, hcu⟩ := key c⁻¹ (inv_ne_zero hc) hc2
    have hu0 : u ≠ 0 := by rintro rfl; rw [map_zero] at hu; exact zero_ne_one hu
    refine ⟨u⁻¹, -(m : ℤ), by rw [map_inv₀, hu, inv_one], ?_⟩
    rw [zpow_neg, zpow_natCast, ← mul_inv, ← hcu, inv_inv]

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.zpow_valuation_map_uniformizer_le_one_iff {ϖ : O'} (hϖ : Irreducible ϖ) (z : ℤ) :
    vk ((κ' ϖ : vk.integer) : k) ^ z ≤ 1 ↔ 0 ≤ z :=
  zpow_le_one_iff_right_of_lt_one₀ (Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.valuation_map_uniformizer_pos κ' hϖ) (Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.valuation_map_uniformizer_lt_one κ' hϖ)

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.exists_unit_mul_eq_of_irreducible {ϖ ϖ₁ : O'} (hϖ : Irreducible ϖ) (hϖ₁ : Irreducible ϖ₁) :
    ∃ u : k, vk u = 1 ∧ ((κ' ϖ₁ : vk.integer) : k) = u * ((κ' ϖ : vk.integer) : k) := by
  obtain ⟨v, hv⟩ := IsDiscreteValuationRing.associated_of_irreducible O' hϖ hϖ₁
  refine ⟨((κ' v : vk.integer) : k), Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.val_eq_one_of_isUnit ((isUnit_map_iff κ' _).2 v.isUnit), ?_⟩
  rw [← hv, map_mul, Subring.coe_mul, mul_comm]

end

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.ToricMonomials
