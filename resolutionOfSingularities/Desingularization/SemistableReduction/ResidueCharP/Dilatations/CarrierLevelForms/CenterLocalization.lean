import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ArtinReesDilatation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationFromCoherence
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

section
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem le_adjoin (C : Subalgebra vk.integer K) (S : Set K) : C ≤ adjoinSet C S :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem subset_adjoin (C : Subalgebra vk.integer K) (S : Set K) : S ⊆ adjoinSet C S :=
  fun _ hx => Algebra.subset_adjoin (Or.inr hx)

theorem adjoin_le {C E : Subalgebra vk.integer K} {S : Set K} (h : C ≤ E) (hS : S ⊆ E) : adjoinSet C S ≤ E :=
  Algebra.adjoin_le (Set.union_subset h hS)

theorem adjoin_mono {C E : Subalgebra vk.integer K} {S T : Set K} (h : C ≤ E) (hS : S ⊆ T) :
    adjoinSet C S ≤ adjoinSet E T :=
  adjoin_le (h.trans (le_adjoin _ _)) (hS.trans (subset_adjoin _ _))

theorem centerOn_eq_localization {R' C : Subalgebra vk.integer K} (hR' : IsLocalSubalgebra R') (h : C ≤ R') :
    centerOn R' C = localizationAt C (comapMaximalIdeal h hR') := by
  unfold centerOn adjoinSet localizationAt
  congr 2
  ext x
  constructor
  · rintro ⟨b, hb, hu, rfl⟩
    exact ⟨⟨b, hb⟩, fun hp => (mem_comapMaximalIdeal_iff h hR' _).1 hp hu, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b, b.2, by by_contra hu; exact hb ((mem_comapMaximalIdeal_iff h hR' b).2 hu), rfl⟩

theorem centerOn_mem_spec {R' C : Subalgebra vk.integer K} (hR' : IsLocalSubalgebra R') (h : C ≤ R') :
    centerOn R' C ∈ spec C :=
  ⟨_, comapMaximalIdeal_isPrime h hR', centerOn_eq_localization hR' h⟩

theorem le_centerOn (R' C : Subalgebra vk.integer K) : C ≤ centerOn R' C := le_adjoin _ _

theorem centerOn_le {R' C : Subalgebra vk.integer K} (h : C ≤ R') : centerOn R' C ≤ R' :=
  adjoin_le h (by rintro x ⟨b, _, hu, rfl⟩; exact hu.2.2)

theorem centerOn_mono (R' : Subalgebra vk.integer K) {C E : Subalgebra vk.integer K} (h : C ≤ E) :
    centerOn R' C ≤ centerOn R' E :=
  adjoin_mono h (by rintro x ⟨b, hb, hu, rfl⟩; exact ⟨b, h hb, hu, rfl⟩)

theorem mem_centerOn_iff {R' C : Subalgebra vk.integer K} (hR' : IsLocalSubalgebra R') (h : C ≤ R') {x : K} :
    x ∈ centerOn R' C ↔ ∃ a ∈ C, ∃ b ∈ C, IsUnitIn R' b ∧ x = a / b := by
  constructor
  · intro hx
    rw [centerOn_eq_localization hR' h, mem_localizationAt_iff (comapMaximalIdeal_isPrime h hR')] at hx
    obtain ⟨a, b, hb, rfl⟩ := hx
    exact ⟨a, a.2, b, b.2, by by_contra hu; exact hb ((mem_comapMaximalIdeal_iff h hR' b).2 hu), rfl⟩
  · rintro ⟨a, ha, b, hb, hu, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (le_centerOn _ _ ha) (subset_adjoin _ _ ⟨b, hb, hu, rfl⟩)

theorem isLocalSubalgebra_centerOn {R' C : Subalgebra vk.integer K} (hR' : IsLocalSubalgebra R') (h : C ≤ R') :
    IsLocalSubalgebra (centerOn R' C) :=
  (mem_spec_iff.1 (centerOn_mem_spec hR' h)).1

theorem isUnitIn_centerOn_iff {R' C : Subalgebra vk.integer K} (hR' : IsLocalSubalgebra R') (h : C ≤ R') {x : K}
    (hx : x ∈ centerOn R' C) : IsUnitIn (centerOn R' C) x ↔ IsUnitIn R' x := by
  refine ⟨fun hu => IsUnitIn.mono (centerOn_le h) hu, fun hu => ⟨hx, hu.2.1, ?_⟩⟩
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := (mem_centerOn_iff hR' h).1 hx
  have hau : IsUnitIn R' a := by
    have := IsUnitIn.mul hu hbu
    rwa [div_mul_cancel₀ _ hbu.2.1] at this
  rw [inv_div]
  exact (mem_centerOn_iff hR' h).2 ⟨b, hb, a, ha, hau, rfl⟩

theorem dominates_centerOn {R' C : Subalgebra vk.integer K} (hR' : IsLocalSubalgebra R') (h : C ≤ R') :
    Dominates R' (centerOn R' C) :=
  ⟨centerOn_le h, fun x hx => ⟨centerOn_le h hx.1, fun hu => hx.2 ((isUnitIn_centerOn_iff hR' h hx.1).2 hu)⟩⟩

theorem mem_nonunitsIn_of_le {R' ξ : Subalgebra vk.integer K} (h : R' ≤ ξ) {x : K} (hx : x ∈ R')
    (hn : x ∈ nonunitsIn ξ) : x ∈ nonunitsIn R' :=
  ⟨hx, fun hu => hn.2 (IsUnitIn.mono h hu)⟩

end
end Desingularization.SemistableReduction.LevelIdeals.Dilatation
