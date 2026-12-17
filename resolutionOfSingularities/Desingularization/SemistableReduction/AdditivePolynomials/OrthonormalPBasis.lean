import Desingularization.SemistableReduction.AdditivePolynomials.OrthonormalPBasisProperties
import Desingularization.OrthogonalPBasis.SeparableOrthonormalPBasis
import Desingularization.OrthogonalPBasis.CoeffNormBound
import Desingularization.SemistableReduction.AdditivePolynomials.PBasisResidue
import Desingularization.OrthogonalPBasis.IsometricPBasisMap
import Desingularization.SemistableReduction.AdditivePolynomials.TaylorMapCoefficients
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials
open Desingularization.SemistableReduction.AdditivePolynomials.PBasisResidueLift Desingularization.PowerSeriesHomomorphisms.OrthonormalPBasis

theorem existsTaylorMap {p : ℕ} [Fact p.Prime] : ExistsTaylorMap.{u} p := Desingularization.SemistableReduction.AdditivePolynomials.PBasisResidueLift.existsTaylorMap

theorem orthonormalPBasisTransfer {p : ℕ} [Fact p.Prime] : OrthonormalPBasisTransfer.{u} p := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E _ _ _ σ _ _ z hz zb hl
    exact isPBasis_of_residue_eq σ z hz zb hl
  · intro N _ _ _ K K1 n z h hK hN hsep
    exact Desingularization.PowerSeriesHomomorphisms.OrthonormalPBasis.isOrthonormalPBasis_of_isSeparable N K K1 n z h hK hN hsep
  · intro N _ _ _ _ K'' Kc j e u s z hu hus hKc hz
    exact ⟨Desingularization.PowerSeriesHomomorphisms.OrthonormalPBasis.isOrthonormalPBasis_sumElim_closure N K'' Kc j e u s z hu hus hKc hz, Desingularization.PowerSeriesHomomorphisms.OrthonormalPBasis.norm_coeff_le_norm_eval N K'' j e u s hu hus⟩
  · intro C M _ _ _ _ f σ _ _ z hf hz hsph himm
    exact Desingularization.PowerSeriesHomomorphisms.OrthonormalPBasis.isOrthonormalPBasis_map_of_isometry f z hf hz hsph himm

end Desingularization.SemistableReduction.AdditivePolynomials
