import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.DiscreteBaseNoetherian
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {K : Type u} [Field K] [Algebra k K]

theorem submodule_fg_of_le_of_isNoetherianRing {R : Subalgebra vk.integer K} (hN : IsNoetherianRing R) (N : Submodule R K) (h : ∀ x ∈ N, x ∈ R) : N.FG := by
  have hle : N ≤ LinearMap.range (Algebra.linearMap R K) := fun x hx => ⟨⟨x, h x hx⟩, rfl⟩
  rw [← Submodule.map_comap_eq_self hle]
  exact (IsNoetherian.noetherian _).map _

theorem exists_finset_subset_span_eq {R : Subalgebra vk.integer K} (hN : IsNoetherianRing R) (S : Set K) (hS : S ⊆ R) :
    ∃ T : Finset K, (T : Set K) ⊆ S ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (T : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S := by
  have hle : Submodule.span R S ≤ LinearMap.range (Algebra.linearMap R K) :=
    Submodule.span_le.2 fun x hx => ⟨⟨x, hS hx⟩, rfl⟩
  have hfg := submodule_fg_of_le_of_isNoetherianRing hN (Submodule.span R S) (fun x hx => by obtain ⟨y, rfl⟩ := hle hx; exact y.2)
  obtain ⟨T, hT, h⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).1 hfg
  exact ⟨T, hT, by unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span; rw [h]⟩

theorem exists_finite_eq_span_of_isNoetherianRing {R : Subalgebra vk.integer K} (hN : IsNoetherianRing R) (I : Set K) (hI : I ⊆ R) (h0 : (0 : K) ∈ I)
    (hadd : ∀ x ∈ I, ∀ y ∈ I, x + y ∈ I) (hmul : ∀ a ∈ R, ∀ x ∈ I, a * x ∈ I) :
    ∃ T : Set K, T.Finite ∧ I = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T := by
  let N : Submodule R K :=
    { carrier := I, add_mem' := fun {x y} hx hy => hadd x hx y hy, zero_mem' := h0
      smul_mem' := fun a x hx => by rw [Algebra.smul_def]; exact hmul _ a.2 x hx }
  obtain ⟨T, hT⟩ := submodule_fg_of_le_of_isNoetherianRing hN N hI
  exact ⟨T, T.finite_toSet, by unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span; rw [hT]; rfl⟩

variable [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem IsDiscreteBase.isNoetherianRing_of_isPoint_or_isAffineChart (hD : IsDiscreteBase vk) {R : Subalgebra vk.integer K} (h : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint R ∨ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart R) : IsNoetherianRing R :=
  h.elim (hD.isNoetherianRing_of_isPoint R) (fun h => hD.isNoetherianRing_of_fg R h.1)

end

end Desingularization.SemistableReduction.LevelIdeals
