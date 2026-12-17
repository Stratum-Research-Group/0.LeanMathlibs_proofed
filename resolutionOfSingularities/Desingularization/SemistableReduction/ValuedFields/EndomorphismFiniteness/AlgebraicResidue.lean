import Desingularization.SemistableReduction.ValuedFields.EndomorphismFiniteness.ResidueFlag
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.LowDegree
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.AdjoinElement
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.GaussNorm
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.ReductionDataExistence
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.TotalDegreeMap
open Polynomial
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismFiniteness
open Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

variable {p : ℕ} [Fact p.Prime] {KK : Type u} [NormedField KK] [IsUltrametricDist KK]
  [CompleteSpace KK] [CharP KK p]

theorem subfield_le_subfield (Z : EndomorphismData p KK) (θ : Z.K') (g : Polynomial Z.Kc) (hm : g.Monic)
    (hg1 : ∀ i, ‖g.coeff i‖ ≤ 1) (hg0 : aeval θ g = 0) (hgd : ‖aeval θ (derivative g)‖ = 1)
    (K1 : Subfield Z.K') (hK1 : K1 = Z.Kc ⊔ Subfield.closure {θ}) :
    (CompletionRamification.mkScalar Z θ g hm hg1 hg0 hgd).invariantField ≤ Z.K' := by
  rw [CompletionRamification.span_kernel Z θ g hm hg1 hg0 hgd K1 hK1]
  intro z hz
  obtain ⟨x, -, rfl⟩ := Subfield.mem_map.1 hz
  exact x.2

theorem isAlgebraic_of (Z : EndomorphismData p KK) (θ : Z.K') (g : Polynomial Z.Kc) (hm : g.Monic)
    (hg1 : ∀ i, ‖g.coeff i‖ ≤ 1) (hg0 : aeval θ g = 0) (hgd : ‖aeval θ (derivative g)‖ = 1) :
    ∀ y ∈ (CompletionRamification.mkScalar Z θ g hm hg1 hg0 hgd).L, IsAlgebraic
      ((CompletionRamification.mkScalar Z θ g hm hg1 hg0 hgd).compositum ⊔ Subfield.closure (Set.range Z.τ) : Subfield KK) y := by
  rw [CompletionRamification.span_closedSubspace Z θ g hm hg1 hg0 hgd]
  exact Z.alg

theorem residue_of (Z : EndomorphismData p KK) (θ : Z.K') (g : Polynomial Z.Kc) (hm : g.Monic)
    (hg1 : ∀ i, ‖g.coeff i‖ ≤ 1) (hg0 : aeval θ g = 0) (hgd : ‖aeval θ (derivative g)‖ = 1)
    (K1 : Subfield Z.K') (hK1 : K1 = Z.Kc ⊔ Subfield.closure {θ})
    {M' : Matrix (Fin Z.F.m) (Fin Z.F.m) Z.K'} (hM' : IsFramedIn K1 (fun a => Z.F.M a a) M')
    (hWi : LiesWithin M' Z.F.M 1) :
    ∃ ybar : Fin Z.i → residue KK, AlgebraicIndependent (residueSet Z.K') ybar ∧
      ∀ l, ybar l ∈ Algebra.adjoin (residueSet Z.K')
        (Set.range fun a => Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction ((CompletionRamification.mkResidue Z θ g hm hg1 hg0 hgd K1 hK1 M' hM' hWi).point a)) := by
  obtain ⟨hV, hmem⟩ :=
    lowDegree_linearIndependent Z.K' (fun a => ∑ l, (Z.F.M a l : KK) * Z.h l) Z.x_le Z.Y Z.Y_le Z.Y_ind
  refine ⟨_, hV, fun l => ?_⟩
  refine Algebra.adjoin_le ?_ (hmem l)
  rintro _ ⟨a, rfl⟩
  exact CompletionRamification.adjoin_element_eq Z θ g hm hg1 hg0 hgd K1 hK1 hM' hWi a

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismFiniteness
