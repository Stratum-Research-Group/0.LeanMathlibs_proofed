import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.LogBlowupsAndGaussPoints
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.StratumIdeal
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.TriangulationIdeal
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem mem_nonunitsIn_localizationAt_iff (A : Subalgebra g.vE.integer K) (q : Ideal A) (hq : q.IsPrime) (x : K) :
    x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A q) ↔ ∃ a s : A, a ∈ q ∧ s ∉ q ∧ x = (a : K) / (s : K) := by
  have hA : ∀ a : A, (a : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A q := fun a => Algebra.subset_adjoin (Or.inl a.2)
  have hI : ∀ s : A, s ∉ q → (s : K)⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A q :=
    fun s hs => Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩)
  have hs0 : ∀ s : A, s ∉ q → (s : K) ≠ 0 := fun s hs h => hs (by
    have : s = 0 := Subtype.ext h
    rw [this]; exact q.zero_mem)
  constructor
  · rintro ⟨hx, hn⟩
    obtain ⟨a, s, hs, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_div_of_mem_integer_localizationAt A q hq hx
    refine ⟨a, s, ?_, hs, rfl⟩
    by_contra ha
    refine hn ⟨hx, div_ne_zero (hs0 a ha) (hs0 s hs), ?_⟩
    rw [inv_div, div_eq_mul_inv]
    exact (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A q).mul_mem (hA s) (hI a ha)
  · rintro ⟨a, s, ha, hs, rfl⟩
    refine ⟨by rw [div_eq_mul_inv]; exact (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A q).mul_mem (hA a) (hI s hs), ?_⟩
    rintro ⟨-, h0, hi⟩
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.not_isUnitIn_integer_localizationAt_of_mem A q hq a ha ⟨hA a, fun h => h0 (by rw [h, zero_div]), ?_⟩
    have : (a : K)⁻¹ = ((a : K) / (s : K))⁻¹ * (s : K)⁻¹ := by
      rw [inv_div, div_eq_mul_inv, mul_assoc, mul_comm (a : K)⁻¹, ← mul_assoc,
        mul_inv_cancel₀ (hs0 s hs), one_mul]
    rw [this]
    exact (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A q).mul_mem hi (hI s hs)

theorem exists_submodule_eq_nonunitsIn_of_mem_spec {A R : Subalgebra g.vE.integer K} (h : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) :
    ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  obtain ⟨q, hq, rfl⟩ := h
  have hs0 : ∀ s : A, s ∉ q → (s : K) ≠ 0 := fun s hs h => hs (by
    have : s = 0 := Subtype.ext h
    rw [this]; exact q.zero_mem)
  refine ⟨{ carrier := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A q), zero_mem' := ?_, add_mem' := ?_,
              smul_mem' := ?_ }, rfl⟩
  · intro x y hx hy
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_nonunitsIn_localizationAt_iff A q hq] at hx hy ⊢
    obtain ⟨a, s, ha, hs, rfl⟩ := hx
    obtain ⟨b, t, hb, ht, rfl⟩ := hy
    refine ⟨a * t + b * s, s * t, q.add_mem (q.mul_mem_right _ ha) (q.mul_mem_right _ hb),
      fun h => (hq.mem_or_mem h).elim hs ht, ?_⟩
    push_cast
    field_simp [hs0 s hs, hs0 t ht]
  · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_nonunitsIn_localizationAt_iff A q hq]
    exact ⟨0, 1, q.zero_mem, hq.ne_top ∘ (Ideal.eq_top_iff_one q).2, by simp⟩
  · intro r x hx
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_nonunitsIn_localizationAt_iff A q hq] at hx ⊢
    obtain ⟨a, s, ha, hs, rfl⟩ := hx
    obtain ⟨c, u, hu, hr⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_div_of_mem_integer_localizationAt A q hq r.2
    refine ⟨c * a, u * s, q.mul_mem_left _ ha, fun h => (hq.mem_or_mem h).elim hu hs, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul, hr]
    push_cast
    field_simp [hs0 s hs, hs0 u hu]

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
