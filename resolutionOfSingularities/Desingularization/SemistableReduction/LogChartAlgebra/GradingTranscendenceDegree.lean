import Desingularization.SemistableReduction.LogChartAlgebra.DegreeLatticeBasis
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals

namespace Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable (k : Type u) [Field k]

def GradingTrdegFormula : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] (j : ℕ)
    (G : Desingularization.LogRegularModels.TorusGrading k K j) (G' : Desingularization.LogRegularModels.TorusGrading k K' j) (R : Subalgebra k K) (ρ : R →ₐ[k] K'),
  Function.Surjective ρ → (∀ l, ∀ x ∈ G'.pc l, ∃ f : R, (f : K) ∈ G.pc l ∧ ρ f = x) →
  G'.effectiveDim ≤ G.effectiveDim ∧ Algebra.trdeg k K' = G'.effectiveDim + G'.torusRank

variable {k}

theorem trdeg_eq_eff_add_rk {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : Desingularization.LogRegularModels.TorusGrading k K j) :
    Algebra.trdeg k K = G.effectiveDim + G.torusRank :=
  Desingularization.SemistableReduction.BirationalAlgebra.DegreeZeroField.trdeg_eq_eff_add_rk G

theorem DegreeZeroField.eff_le_of_forall_exists_lift {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {j : ℕ}
    (G : Desingularization.LogRegularModels.TorusGrading k K j) (G' : Desingularization.LogRegularModels.TorusGrading k K' j) (R : Subalgebra k K) (ρ : R →ₐ[k] K')
    (hlift : ∀ l, ∀ x ∈ G'.pc l, ∃ f : R, (f : K) ∈ G.pc l ∧ ρ f = x) : G'.effectiveDim ≤ G.effectiveDim := by
  classical
  rw [Desingularization.LogRegularModels.TorusGrading.effectiveDim, Desingularization.LogRegularModels.TorusGrading.effectiveDim, DegreeZeroField.adjoin_gradedPiece_zero_eq_degreeZeroField, DegreeZeroField.adjoin_gradedPiece_zero_eq_degreeZeroField]
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k (DegreeZeroField.degreeZeroField G')
  have hlift0 : ∀ x : s, ∃ f : R, (f : K) ∈ G.pc 0 ∧ ρ f = ((x : DegreeZeroField.degreeZeroField G') : K') :=
    fun x => hlift 0 _ (x : DegreeZeroField.degreeZeroField G').2
  choose f hf0 hf using hlift0
  have i1 : AlgebraicIndependent k (fun x : s => ((x : DegreeZeroField.degreeZeroField G') : K')) :=
    hs.1.map' (f := (DegreeZeroField.degreeZeroField G').val) Subtype.val_injective
  have i2 : AlgebraicIndependent k f := by
    apply AlgebraicIndependent.of_comp ρ
    have : (ρ ∘ f) = fun x : s => ((x : DegreeZeroField.degreeZeroField G') : K') := funext hf
    rw [this]; exact i1
  have i3 : AlgebraicIndependent k (fun x : s => ((f x : R) : K)) :=
    i2.map' (f := R.val) Subtype.val_injective
  let g : s → DegreeZeroField.degreeZeroField G := fun x => ⟨f x, hf0 x⟩
  have i4 : AlgebraicIndependent k g := AlgebraicIndependent.of_comp (DegreeZeroField.degreeZeroField G).val i3
  rw [← hs.cardinalMk_eq_trdeg]
  exact i4.cardinalMk_le_trdeg

variable (k)

theorem gradingTrdegFormula : GradingTrdegFormula k := by
  intro K K' _ _ _ _ j G G' R ρ _ hlift
  exact ⟨DegreeZeroField.eff_le_of_forall_exists_lift G G' R ρ hlift, trdeg_eq_eff_add_rk G'⟩

theorem trdegResidue_eq_eff_add_rank : Desingularization.SemistableReduction.BallPresentations.TrdegResidueEqEffPlusRank k := by
  intro K K' _ _ _ _ j F G' R ρ _ hs hlift
  exact gradingTrdegFormula k K K' j F.G G' R ρ hs hlift

end Desingularization.SemistableReduction.BirationalAlgebra
