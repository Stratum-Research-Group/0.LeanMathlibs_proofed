import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ThickGroundChange
import Desingularization.LogResolution.FFiniteResolution.PBasis.GroundFieldChangeReductions
open scoped NNReal IntermediateField
open IntermediateField

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ValuationClosure in
theorem existsThickGroundChangeSetting_of_separableDenseGenerator (hT : ThickOfCorankZero.{u} p) (hFG : ValueGroupFreeOfRatRank.{u} p) (hLf : ExistsCoefficientFieldOfCorankZero.{u} p)
    (hNA : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ExistsSeparableDenseGenerator.{u} p) (hST : ImmediateSeparableSubsetClosure.{u} p) : ExistsThickGroundChangeSettingOfCorankZero.{u} p := by
  intro Ω _ _ _ w hc κ L hκ hLv hpos
  have hth := hT Ω w hc κ L hκ hLv hpos
  obtain ⟨r, x', hr, hxi, hrk, hxL, hgen⟩ := hFG Ω w hc κ L hκ hLv hpos
  obtain ⟨κ', htv, hκ', hball, hcl, hres, ⟨ι, ρ, hρ, hι⟩, ⟨N, τ₁, τ₂, hτ, hτ1, hτ2⟩, hD2⟩ :=
    hLf Ω w hc κ L hκ hLv hpos hth r x' hr hxi hrk hxL hgen
  let ι' : κ →+* κ' := ι.codRestrict κ' (fun a => (hι a).1)
  have hι' : ∀ a : κ, w (((ι' a : κ') : Ω) - (a : Ω)) ≤ ρ := fun a => (hι a).2
  have htv' : ∀ a : κ', a ≠ 0 → w (a : Ω) = 1 := fun a ha => htv a (by exact_mod_cast ha)
  have hx'L : ∀ i, ThickLocalUniformization.InValuationClosure w {x' i} (L : Set Ω) := fun i =>
    inValuationClosure_of_subset (by rintro _ rfl; exact (hxL i).1)
  have hτK : ∀ i, ThickLocalUniformization.InValuationClosure w {((τ₁ i : L) : Ω)}
      (IntermediateField.adjoin κ' (Set.range x') : Set Ω) := fun i =>
    inValuationClosure_of_subset (by rintro _ rfl; show (τ₁ i : Ω) ∈ _; rw [(hτ i).1]; exact (τ₂ i).2)
  obtain ⟨y, -, hsep1, hLE, hEL⟩ := hNA Ω w hc κ L hκ hLv κ' ι' ρ hρ hι' htv' hcl x' τ₁ hτ1 hx'L hτK
  let yv : Fin 1 → Ω := fun _ => y
  have hset : Set.range x' ∪ Set.range yv = insert y (Set.range x') := by
    have : Set.range yv = {y} := Set.range_const
    rw [this, Set.union_singleton]
  have hsep : ∀ j, IsSeparable (IntermediateField.adjoin κ' (Set.range x')) (yv j) := fun _ => hsep1
  have hEL' : ThickLocalUniformization.InValuationClosure w (IntermediateField.adjoin κ' (Set.range x' ∪ Set.range yv) : Set Ω) (L : Set Ω) := by
    rw [hset]; exact hEL
  have hLE' : ThickLocalUniformization.InValuationClosure w (L : Set Ω) (IntermediateField.adjoin κ' (Set.range x' ∪ Set.range yv) : Set Ω) := by
    rw [hset]; exact hLE
  have himmL := exists_adjoin_sub_lt_of_generates_values_residues (w := w) (L := L) (κ' := κ') (fun i => (hxL i).1) hxi.1 hgen hres
  have himmE := exists_sub_lt_of_inValuationClosure hEL' himmL
  have hEK := hST Ω w hc κ' htv r x' hxi 1 yv hsep himmE
  have hLK := inValuationClosure_trans hLE' hEK
  have hKE : (IntermediateField.adjoin κ' (Set.range x') : Set Ω) ⊆
      (IntermediateField.adjoin κ' (Set.range x' ∪ Set.range yv) : Set Ω) :=
    IntermediateField.adjoin.mono κ' _ _ Set.subset_union_left
  have hKL := inValuationClosure_trans (inValuationClosure_of_subset hKE) hEL'
  have hthK := isThick_of_inValuationClosure_of_pBasis p w κ κ' L _ hKL hth N τ₁ τ₂ (fun i => (hτ i).1) (fun i => (hτ i).2) hτ1 hτ2
  exact ⟨κ', r, x', htv, hκ', hxi, hr, hrk,
    ⟨⟨hκ, hκ', hLv, isRankOneFunctionFieldValuation_adjoin htv hr hxi, hLK, hKL, N, τ₁, τ₂, hτ, hτ1, hτ2⟩, groundChangeDirection_of_lift hball _ ι ρ hρ hι, hD2⟩, hth, hthK⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
