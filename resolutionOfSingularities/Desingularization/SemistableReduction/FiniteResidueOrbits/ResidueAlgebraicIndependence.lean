import Desingularization.SemistableReduction.FiniteResidueOrbits.OrthonormalFlagBasis
import Desingularization.SemistableReduction.WeightedGaussCompletion.ResidueOfPolynomialEvaluation
import Desingularization.SemistableReduction.WeightedGaussCompletion.AdjoinFrameVector
import Desingularization.SemistableReduction.WeightedGaussCompletion.AdjoinExtensionBasis
import Desingularization.SemistableReduction.WeightedGaussCompletion.SimpleRootFrameOfWound
import Desingularization.SemistableReduction.WeightedGaussCompletion.SeparabilityOfSimpleRoot
open Polynomial
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.OrthonormalFlagResidues
open Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

variable {p : ℕ} [Fact p.Prime] {KK : Type u} [NormedField KK] [IsUltrametricDist KK]
  [CompleteSpace KK] [CharP KK p]

theorem baseClosureAdjoinRoot_simpleRootSetup_le (Z : ReductionSetup p KK) (θ : Z.K') (g : Polynomial Z.Kc) (hm : g.Monic)
    (hg1 : ∀ i, ‖g.coeff i‖ ≤ 1) (hg0 : aeval θ g = 0) (hgd : ‖aeval θ (derivative g)‖ = 1)
    (K1 : Subfield Z.K') (hK1 : K1 = Z.Kc ⊔ Subfield.closure {θ}) :
    (ResidueFieldFrameSetup.simpleRootSetup Z θ g hm hg1 hg0 hgd).baseClosureAdjoinRoot ≤ Z.K' := by
  rw [ResidueFieldFrameSetup.simpleRootSetup_baseClosureAdjoinRoot Z θ g hm hg1 hg0 hgd K1 hK1]
  intro z hz
  obtain ⟨x, -, rfl⟩ := Subfield.mem_map.1 hz
  exact x.2

theorem isAlgebraic_of_mem_imageSubfield_simpleRootSetup (Z : ReductionSetup p KK) (θ : Z.K') (g : Polynomial Z.Kc) (hm : g.Monic)
    (hg1 : ∀ i, ‖g.coeff i‖ ≤ 1) (hg0 : aeval θ g = 0) (hgd : ‖aeval θ (derivative g)‖ = 1) :
    ∀ y ∈ (ResidueFieldFrameSetup.simpleRootSetup Z θ g hm hg1 hg0 hgd).L, IsAlgebraic
      ((ResidueFieldFrameSetup.simpleRootSetup Z θ g hm hg1 hg0 hgd).baseClosure ⊔ Subfield.closure (Set.range Z.τ) : Subfield KK) y := by
  rw [ResidueFieldFrameSetup.simpleRootSetup_baseClosure Z θ g hm hg1 hg0 hgd]
  exact Z.alg

theorem exists_algebraicIndependent_residues_frameSetup (Z : ReductionSetup p KK) (θ : Z.K') (g : Polynomial Z.Kc) (hm : g.Monic)
    (hg1 : ∀ i, ‖g.coeff i‖ ≤ 1) (hg0 : aeval θ g = 0) (hgd : ‖aeval θ (derivative g)‖ = 1)
    (K1 : Subfield Z.K') (hK1 : K1 = Z.Kc ⊔ Subfield.closure {θ})
    {M' : Matrix (Fin Z.F.m) (Fin Z.F.m) Z.K'} (hM' : IsLowerTriangularWithDiagIn K1 (fun a => Z.F.M a a) M')
    (hWi : MatrixDistLe M' Z.F.M 1) :
    ∃ ybar : Fin Z.i → Desingularization.NonarchimedeanAnalysis.NormResidueField KK, AlgebraicIndependent (residueSubfield Z.K') ybar ∧
      ∀ l, ybar l ∈ Algebra.adjoin (residueSubfield Z.K')
        (Set.range fun a => residue ((ResidueFieldFrameSetup.frameSetup Z θ g hm hg1 hg0 hgd K1 hK1 M' hM' hWi).frameVector a)) := by
  obtain ⟨hV, hmem⟩ :=
    algebraicIndependent_residue_of_norm_coeff_le Z.K' (fun a => ∑ l, (Z.F.M a l : KK) * Z.h l) Z.x_le Z.Y Z.Y_le Z.Y_ind
  refine ⟨_, hV, fun l => ?_⟩
  refine Algebra.adjoin_le ?_ (hmem l)
  rintro _ ⟨a, rfl⟩
  exact ResidueFieldFrameSetup.residue_frame_mem_adjoin_frameVector Z θ g hm hg1 hg0 hgd K1 hK1 hM' hWi a

end Desingularization.SemistableReduction.AdditivePolynomials.OrthonormalFlagResidues
