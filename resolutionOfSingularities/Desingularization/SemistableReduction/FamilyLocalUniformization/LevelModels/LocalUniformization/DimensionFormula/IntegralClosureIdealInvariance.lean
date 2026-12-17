import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealCoherence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem family_mem_integralClosureIdeal_iff_div_mem_normalizedBlowupChart (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) {A : Subalgebra vk.integer K} {S : Set K} (hSf : S.Finite)
    (hnz : ∀ f ∈ S, f ≠ 0) (hne : S.Nonempty) {x : K} : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A S ↔ ∀ s ∈ S, x / s ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.normalizedBlowupChart A S s := by
  constructor
  · intro hx s hs
    refine Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_normalization_iff.2 (hB.normal_val.2 fun O hO hAO => ?_)
    have hA : A ≤ O := fun y hy => hAO (Algebra.subset_adjoin (Or.inl hy))
    have hSs : ∀ y ∈ S, y / s ∈ O := fun y hy => hAO (Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩))
    have hall : ∀ y ∈ Submodule.span O S, y / s ∈ O := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => exact hSs y hy
      | zero => simp
      | add a b _ _ ha hb => rw [add_div]; exact add_mem ha hb
      | smul r a _ ha =>
        show (r : K) * a / s ∈ O
        rw [mul_div_assoc]; exact mul_mem r.2 ha
    exact hall x (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties.mem_span_of_mem_integralClosureIdeal hx hO hA)
  · intro h
    refine (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties.mem_integralClosureIdeal_iff hB).2 fun O hO hAO => ?_
    obtain ⟨g, hgS, hg⟩ := (hB.val hO).2.2 S hSf hne
    have g0 := hnz g hgS
    have hSg : ∀ y ∈ S, y / g ∈ O := fun y hy => by
      have hy' : y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span O S := Submodule.subset_span hy
      rw [hg] at hy'
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hy'
      rw [← ha, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties.smul_eq_coe_mul, mul_div_cancel_right₀ _ g0]; exact a.2
    have hA' : Algebra.adjoin vk.integer ((A : Set K) ∪ (fun f => f / g) '' S) ≤ O :=
      Algebra.adjoin_le (Set.union_subset hAO (by rintro _ ⟨y, hy, rfl⟩; exact hSg y hy))
    have hxg : x / g ∈ O := hB.normal_val.1 (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_normalization_iff.1 (h g hgS)) O hO hA'
    show x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span O S
    rw [hg]
    exact Submodule.mem_span_singleton.2 ⟨⟨x / g, hxg⟩, by rw [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties.smul_eq_coe_mul, div_mul_cancel₀ _ g0]⟩

theorem family_component_mem_integralClosureIdeal_of_sum_mem (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hG : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.GradedSubalgebraProperties vk) (hN : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties vk) {j : ℕ} {G : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.TorusGrading vk K j} {A : Subalgebra vk.integer K}
    {S : Set K} (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) (hinv : G.IsHomogeneousSubalgebra A) (hSf : S.Finite) (hhom : ∀ f ∈ S, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G f)
    (hnz : ∀ f ∈ S, f ≠ 0) (hne : S.Nonempty) (t : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K)
    (hc : ∀ l, c l ∈ G.pc l) (hsum : ∑ l ∈ t, c l ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A S) : ∀ l ∈ t, c l ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A S := by
  intro l hl
  rw [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties.family_mem_integralClosureIdeal_iff_div_mem_normalizedBlowupChart hB hSf hnz hne] at hsum ⊢
  intro s hs
  obtain ⟨d, hd⟩ := hhom s hs
  have hinvB := (hN.blc_chart hA hSf).2 G hinv hhom ⟨d, hd⟩
  have hcomp := hG.comp (A := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.normalizedBlowupChart A S s) (S := {1}) (t.image fun l => l - d)
    (fun l => c (l + d) * s⁻¹) hinvB (by rintro f rfl; exact ⟨0, G.one⟩)
    (fun l => by
      have := G.mul _ _ _ _ (hc (l + d)) (G.inv d s hd)
      rwa [add_neg_cancel_right] at this)
    (by
      rw [Finset.sum_image (fun a _ b _ h => sub_left_injective h), Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.span_one]
      simp only [sub_add_cancel]
      rw [← Finset.sum_mul]
      have := hsum s hs
      rw [div_eq_mul_inv] at this
      exact this)
    (l - d) (Finset.mem_image_of_mem _ hl)
  rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.span_one] at hcomp
  simp only [sub_add_cancel] at hcomp
  rw [div_eq_mul_inv]
  exact hcomp

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties
universe u

theorem integralClosureIdealInvariant_of_axioms (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hG : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.GradedSubalgebraProperties vk) (hI : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties vk) (hN : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties vk) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureIdealInvariant vk := by
  intro K _ _ j G W J hJ hJinv A hA hinv hAW
  obtain ⟨S, hSf, ⟨hSA, hgen⟩, hhom, hnz, hne⟩ := hI.inv_fin hJ hJinv hA hinv hAW
  have hNA : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsNormal A := hA.2.2
  have hsub : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A S ⊆ A := fun x hx => (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties.integralClosureIdeal_subset_radical hB hNA hSA hx).1
  have key : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A S ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A {f | f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A S ∧ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G f} := by
    intro f hf
    obtain ⟨t, c, hc, rfl⟩ := hG.decomp hinv (hsub hf)
    have hc' := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties.family_component_mem_integralClosureIdeal_of_sum_mem hB hG hN hA hinv hSf hhom hnz hne t c (fun l => (hc l).1) hf
    exact Submodule.sum_mem _ fun l hl => Submodule.subset_span ⟨hc' l hl, l, (hc l).1⟩
  refine ⟨{f | f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A S ∧ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G f}, fun f hf => hsub hf.1, fun f hf => hf.2, fun R hR => ?_⟩
  have hloc := (hB.spec_iff.1 hR).2
  show Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (J R) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R _
  rw [hgen R hR, (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties.span_integralClosureIdeal_eq_and_idem hB).2.1, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties.family_integralClosureIdeal_eq_span_of_isLocalizationOf hB hloc]
  refine Set.Subset.antisymm ?_ (Submodule.span_mono fun f hf => hf.1)
  exact Submodule.span_le.2 fun f hf => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties.mem_of_mem_span_of_subset hloc.1 Submodule.subset_span f (key hf)

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra
