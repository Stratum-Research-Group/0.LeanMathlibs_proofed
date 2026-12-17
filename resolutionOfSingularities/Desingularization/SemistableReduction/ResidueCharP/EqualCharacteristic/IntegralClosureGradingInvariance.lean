import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealInvariance
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.FrameSpaceModel
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.IntegralClosureIdealFiniteSpan
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.IntegralClosureIdealCoherent
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureIdeal
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.FrameModel.FrameSpace
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem component_mem_integralClosureIdeal_of_sum_mem (hB : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts vk K) {j : ℕ} {G : TorusGrading vk K j} {A : Subalgebra vk.integer K}
    {S : Set K} (hA : IsAffineChart A) (hinv : G.IsHomogeneousSubalgebra A) (hSf : S.Finite) (hhom : ∀ f ∈ S, IsHomogeneous G f)
    (hnz : ∀ f ∈ S, f ≠ 0) (hne : S.Nonempty) (t : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K)
    (hc : ∀ l, c l ∈ G.pc l) (hsum : ∑ l ∈ t, c l ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A S) : ∀ l ∈ t, c l ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A S := by
  intro l hl
  rw [mem_integralClosureIdeal_iff_div_mem_normalizedBlowupChart hB hSf hnz hne] at hsum ⊢
  intro s hs
  obtain ⟨d, hd⟩ := hhom s hs
  have hinvB := (hN.blc_chart hA hSf).2 G hinv hhom ⟨d, hd⟩
  have hcomp := hG.comp (A := normalizedBlowupChart A S s) (S := {1}) (t.image fun l => l - d)
    (fun l => c (l + d) * s⁻¹) hinvB (by rintro f rfl; exact ⟨0, G.one⟩)
    (fun l => by
      have := G.mul _ _ _ _ (hc (l + d)) (G.inv d s hd)
      rwa [add_neg_cancel_right] at this)
    (by
      rw [Finset.sum_image (fun a _ b _ h => sub_left_injective h), span_one]
      simp only [sub_add_cancel]
      rw [← Finset.sum_mul]
      have := hsum s hs
      rw [div_eq_mul_inv] at this
      exact this)
    (l - d) (Finset.mem_image_of_mem _ hl)
  rw [span_one] at hcomp
  simp only [sub_add_cancel] at hcomp
  rw [div_eq_mul_inv]
  exact hcomp

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureIdeal
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureIdeal
universe u

theorem integralClosureGradingInvariant_of_normalizedBlowupCharts (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K] (hB : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (hI : IdealSheafProperties vk) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts vk K) :
    Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureGradingInvariant vk K := by
  intro j G W J hJ hJinv A hA hinv hAW
  obtain ⟨S, hSf, ⟨hSA, hgen⟩, hhom, hnz, hne⟩ := hI.inv_fin hJ hJinv hA hinv hAW
  have hNA : IsNormal A := hA.2.2
  have hsub : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A S ⊆ A := fun x hx => (integralClosureIdeal_subset_radical hB hNA hSA hx).1
  have key : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A S ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A {f | f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A S ∧ IsHomogeneous G f} := by
    intro f hf
    obtain ⟨t, c, hc, rfl⟩ := hG.decomp hinv (hsub hf)
    have hc' := Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureIdeal.component_mem_integralClosureIdeal_of_sum_mem hB hG hN hA hinv hSf hhom hnz hne t c (fun l => (hc l).1) hf
    exact Submodule.sum_mem _ fun l hl => Submodule.subset_span ⟨hc' l hl, l, (hc l).1⟩
  refine ⟨{f | f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A S ∧ IsHomogeneous G f}, fun f hf => hsub hf.1, fun f hf => hf.2, fun R hR => ?_⟩
  have hloc := (hB.spec_iff.1 hR).2
  show Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (J R) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R _
  rw [hgen R hR, (span_integralClosureIdeal_eq_and_idem hB).2.1, integralClosureIdeal_eq_span_of_isLocalizationOf hB hloc]
  refine Set.Subset.antisymm ?_ (Submodule.span_mono fun f hf => hf.1)
  exact Submodule.span_le.2 fun f hf => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties.mem_of_mem_span_of_subset hloc.1 Submodule.subset_span f (key hf)

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
