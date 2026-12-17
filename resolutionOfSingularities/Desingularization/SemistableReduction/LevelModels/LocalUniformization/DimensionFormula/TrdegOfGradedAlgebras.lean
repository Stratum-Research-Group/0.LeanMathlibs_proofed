import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.HomogeneousGenerators
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.LogBlowupsAndGaussPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

def TrdegEqOfGradedSurjection : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] (j : ℕ)
    (G : TorusGrading vk K j) (G' : TorusGrading vk K' j) (R : Subalgebra vk.integer K) (ρ : R →ₐ[vk.integer] K'),
  Function.Surjective ρ → (∀ l, ∀ x ∈ G'.pc l, ∃ f : R, (f : K) ∈ G.pc l ∧ ρ f = x) →
  G'.degreeZeroTrdeg ≤ G.degreeZeroTrdeg ∧ Algebra.trdeg k K' = G'.degreeZeroTrdeg + G'.rank

variable {vk}

theorem trdeg_eq_degreeZeroTrdeg_add_rank {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading vk K j) :
    Algebra.trdeg k K = G.degreeZeroTrdeg + G.rank :=
  Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.GradedTranscendenceDegree.trdeg_eq_degreeZeroTrdeg_add_rank G

section
open MvPolynomial in
theorem GradedTranscendenceDegree.algebraicIndependent_of_lift {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
    (R : Subalgebra vk.integer K) (ρ : R →ₐ[vk.integer] K') {ι : Type*} (y : ι → R)
    (hy : AlgebraicIndependent k (fun i => ρ (y i))) : AlgebraicIndependent k (fun i => ((y i : R) : K)) := by
  rw [algebraicIndependent_iff] at hy ⊢
  intro p hp
  by_contra hne
  obtain ⟨m0, hm0, hmax⟩ := p.support.exists_max_image (fun m => vk (p.coeff m))
    (Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hne))
  have ha : p.coeff m0 ≠ 0 := mem_support_iff.mp hm0
  set c := (p.coeff m0)⁻¹ with hcdef
  have hc : c ≠ 0 := inv_ne_zero ha
  have hint : ∀ m, vk (c * p.coeff m) ≤ 1 := by
    intro m
    rw [map_mul, map_inv₀]
    by_cases hm : m ∈ p.support
    · exact inv_mul_le_one_of_le₀ (hmax m hm) (by simp)
    · rw [notMem_support_iff.mp hm]; simp
  obtain ⟨q, hq⟩ : C c * p ∈ Set.range (map (algebraMap vk.integer k)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp hx
    exact ⟨⟨c * p.coeff m, hint m⟩, by rw [coeff_C_mul]; rfl⟩
  have h1 : aeval y q = 0 := by
    apply Subtype.val_injective
    have e1 : ((aeval y q : R) : K) = aeval (fun i => ((y i : R) : K)) q :=
      (comp_aeval_apply y R.val q)
    rw [e1, ← aeval_map_algebraMap k, hq, map_mul, aeval_C, hp, mul_zero]
    rfl
  have h2 : aeval (fun i => ρ (y i)) q = 0 := by
    rw [← comp_aeval_apply y ρ q, h1, map_zero]
  have h3 : aeval (fun i => ρ (y i)) (C c * p) = 0 := by
    rw [← hq, aeval_map_algebraMap, h2]
  rw [map_mul, aeval_C, mul_eq_zero] at h3
  exact hne (hy p (h3.resolve_left (by simpa using hc)))

end

theorem GradedTranscendenceDegree.degreeZeroTrdeg_le_of_lift {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {j : ℕ}
    (G : TorusGrading vk K j) (G' : TorusGrading vk K' j) (R : Subalgebra vk.integer K) (ρ : R →ₐ[vk.integer] K')
    (hlift : ∀ l, ∀ x ∈ G'.pc l, ∃ f : R, (f : K) ∈ G.pc l ∧ ρ f = x) : G'.degreeZeroTrdeg ≤ G.degreeZeroTrdeg := by
  classical
  rw [TorusGrading.degreeZeroTrdeg, TorusGrading.degreeZeroTrdeg, GradedTranscendenceDegree.adjoin_component_zero, GradedTranscendenceDegree.adjoin_component_zero]
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k (GradedTranscendenceDegree.degreeZeroField G')
  have hlift0 : ∀ x : s, ∃ f : R, (f : K) ∈ G.pc 0 ∧ ρ f = ((x : GradedTranscendenceDegree.degreeZeroField G') : K') :=
    fun x => hlift 0 _ (x : GradedTranscendenceDegree.degreeZeroField G').2
  choose f hf0 hf using hlift0
  have i1 : AlgebraicIndependent k (fun x : s => ((x : GradedTranscendenceDegree.degreeZeroField G') : K')) :=
    hs.1.map' (f := (GradedTranscendenceDegree.degreeZeroField G').val) Subtype.val_injective
  have i3 : AlgebraicIndependent k (fun x : s => ((f x : R) : K)) := by
    apply GradedTranscendenceDegree.algebraicIndependent_of_lift R ρ f
    have : (fun x => ρ (f x)) = fun x : s => ((x : GradedTranscendenceDegree.degreeZeroField G') : K') := funext hf
    rw [this]; exact i1
  let g : s → GradedTranscendenceDegree.degreeZeroField G := fun x => ⟨f x, hf0 x⟩
  have i4 : AlgebraicIndependent k g := AlgebraicIndependent.of_comp (GradedTranscendenceDegree.degreeZeroField G).val i3
  rw [← hs.cardinalMk_eq_trdeg]
  exact i4.cardinalMk_le_trdeg

variable (vk)

theorem trdegEqOfGradedSurjection : TrdegEqOfGradedSurjection vk := by
  intro K K' _ _ _ _ j G G' R ρ _ hlift
  exact ⟨GradedTranscendenceDegree.degreeZeroTrdeg_le_of_lift G G' R ρ hlift, trdeg_eq_degreeZeroTrdeg_add_rank G'⟩

theorem trdegResidueFieldBound : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.TrdegResidueFieldBound vk := by
  intro K K' _ _ _ _ j F G' R ρ _ hs hlift
  exact trdegEqOfGradedSurjection vk K K' j F.G G' R ρ hs hlift

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
