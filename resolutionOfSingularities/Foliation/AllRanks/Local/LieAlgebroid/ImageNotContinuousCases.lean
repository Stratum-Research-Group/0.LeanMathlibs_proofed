import Foliation.AllRanks.Local.LieAlgebroid.ResidueAlgebroidStatements
import Foliation.AllRanks.Local.TerminalCase.NormalModuleRefinedBasis

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open IsLocalRing Curves.Local.Derivations Curves.Local.ThickTowers Statement.RationalCharts Slicing

def ExistsUnitChartOfNotTangent : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (n ρ : ℕ) (D : UniformizationData k Ω E), D.IsValid n ρ → D.StandingConventions →
    ∀ (X : Derivation k E E) (al : Fin D.numBoundary → ℤ), IsFoliationLogDerivation D X → IsHomogeneousDerivation D al X → ¬ PreservesMaxIdeal D X →
    ∃ (C : RationalChart D) (cg : Fin C.r → ℤ) (p0 : Fin C.c), IsSlicingWitness D C X al cg p0

def ExistsUnitChartOfTangentNotContinuous : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (n ρ : ℕ) (D : UniformizationData k Ω E), D.IsValid n ρ → D.StandingConventions →
    ∀ (X : Derivation k E E) (al : Fin D.numBoundary → ℤ), IsFoliationLogDerivation D X → IsHomogeneousDerivation D al X → PreservesMaxIdeal D X →
    (¬ ∃ δ : Derivation k Ω Ω, IsResidueDerivation D X δ) →
    ∃ (C : RationalChart D) (cg : Fin C.r → ℤ) (p0 : Fin C.c), IsSlicingWitness D C X al cg p0

section

set_option linter.style.haveILetI false

open TerminalCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {n ρ : ℕ}

theorem derivation_sum_smul_apply {A : Type*} [CommRing A] [Algebra k A] {ι : Type*} (s : Finset ι) (c : ι → A)
    (X : ι → Derivation k A A) (z : A) : (∑ j ∈ s, c j • X j) z = ∑ j ∈ s, c j * X j z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]; rfl

theorem tang_sum_smul (hV : D.IsValidWithoutGoodOrDensity n ρ) {ι : Type*} (s : Finset ι) (c : ι → E) (X : ι → Derivation k E E)
    (hc : ∀ j, c j ∈ D.boundaryNormalization) (hT : ∀ j, PreservesMaxIdeal D (X j)) : PreservesMaxIdeal D (∑ j ∈ s, c j • X j) := by
  classical
  haveI : IsLocalRing D.boundaryNormalization := hV.isNormalized.1
  intro z hz
  rw [derivation_sum_smul_apply]
  induction s using Finset.induction_on with
  | empty => simpa using TerminalCase.isInMaximalIdeal_zero (D := D)
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact TerminalCase.isInMaximalIdeal_add (TerminalCase.isInMaximalIdeal_mul_left (hc a) (hT a z hz)) ih

theorem isResidueDerivation_sum_smul (hV : D.IsValidWithoutGoodOrDensity n ρ) {ι : Type*} (s : Finset ι) (c : ι → E) (X : ι → Derivation k E E)
    (δ : ι → Derivation k Ω Ω) (hc : ∀ j, c j ∈ D.boundaryNormalization) (hX : ∀ j, ∀ z ∈ D.boundaryNormalization, X j z ∈ D.boundaryNormalization)
    (hA : ∀ j, IsResidueDerivation D (X j) (δ j)) :
    IsResidueDerivation D (∑ j ∈ s, c j • X j) (∑ j ∈ s, sharpResidue D (c j) • δ j) := by
  haveI : IsLocalRing D.boundaryNormalization := hV.isNormalized.1
  refine ⟨Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hA j).1, fun z hz w w' hw hw' => ?_⟩
  rw [derivation_sum_smul_apply] at hw'
  have h1 : w' = sharpResidue D (∑ j ∈ s, c j * X j z) :=
    (sharpResidue_eq hV (sum_mem_boundaryNormalization s fun j _ => D.boundaryNormalization.mul_mem (hc j) (hX j z hz)) hw').symm
  rw [h1, sharpResidue_sum_of_mem_boundaryNormalization hV s fun j _ => D.boundaryNormalization.mul_mem (hc j) (hX j z hz)]
  rw [derivation_sum_smul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sharpResidue_mul_of_mem_boundaryNormalization hV (hc j) (hX j z hz)]
  congr 1
  exact (hA j).2 z hz w _ hw (sharpResidue_spec hV (hX j z hz))

theorem exists_basis_elem_not_continuous_of_not_imageLiesInContinuous (hV : D.IsValidWithoutGoodOrDensity n ρ) {X : Fin ρ → Derivation k E E} {al : Fin ρ → Fin D.numBoundary → ℤ}
    (hB : IsHomogeneousBasis D X al) (hIm : ¬ ImageLiesInContinuous D) : ∃ j, ¬ (PreservesMaxIdeal D (X j) ∧ ∃ δ, IsResidueDerivation D (X j) δ) := by
  by_contra hall
  push Not at hall
  apply hIm
  intro Y hY
  obtain ⟨c, hc, rfl⟩ := hB.spans Y hY
  choose hT δ hδ using hall
  exact ⟨tang_sum_smul hV _ c X hc hT, _, isResidueDerivation_sum_smul hV _ c X δ hc (fun j => (hB.inTTxi j).2.1) hδ⟩

end

open LieAlgebroid in

theorem existsUnitChartOfImageNotContinuous_of_basis_and_tangent_cases (hL1 : TangentModuleGradedFree.{u}) (ha : ExistsUnitChartOfNotTangent.{u}) (hb : ExistsUnitChartOfTangentNotContinuous.{u}) : ExistsUnitChartOfImageNotContinuous.{u} := by
  intro k Ω E _ _ _ _ _ _ _ n ρ D hV hC hIm
  obtain ⟨-, ⟨Xb, al, hB⟩, -⟩ := hL1 k Ω E n ρ D hV.1
  obtain ⟨j, hj⟩ := exists_basis_elem_not_continuous_of_not_imageLiesInContinuous hV.1.toIsValidWithoutGoodOrDensity hB hIm
  by_cases hT : PreservesMaxIdeal D (Xb j)
  · obtain ⟨C, cg, p0, h⟩ := hb k Ω E n ρ D hV hC (Xb j) (al j) (hB.inTTxi j) (hB.isHomogeneous j) hT (fun h => hj ⟨hT, h⟩)
    exact ⟨C, Xb j, al j, cg, p0, h⟩
  · obtain ⟨C, cg, p0, h⟩ := ha k Ω E n ρ D hV hC (Xb j) (al j) (hB.inTTxi j) (hB.isHomogeneous j) hT
    exact ⟨C, Xb j, al j, cg, p0, h⟩

end Foliation.AllRanks.Local.LieAlgebroid
