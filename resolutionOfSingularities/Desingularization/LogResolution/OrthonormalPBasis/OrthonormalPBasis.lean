import Desingularization.LogResolution.OrthonormalPBasis.TaylorFrameApproximation
import Desingularization.OrthogonalPBasis.SeparableOrthonormalPBasis
import Desingularization.OrthogonalPBasis.CoeffNormBound
import Desingularization.LogResolution.OrthonormalPBasis.OrthonormalPBasisResidue
import Desingularization.OrthogonalPBasis.IsometricPBasisMap
import Desingularization.LogResolution.OrthonormalPBasis.TaylorMapCoefficients
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials
open Desingularization.LogResolution.AdditivePolynomials.OrthonormalPBasisResidue Desingularization.PowerSeriesHomomorphisms.OrthonormalPBasis

theorem exists_taylorMap_orthonormalPBasis {p : ℕ} [Fact p.Prime] : ExistsTaylorMapOrthonormalPBasis.{u} p := Desingularization.LogResolution.AdditivePolynomials.OrthonormalPBasisResidue.exists_taylorMap_orthonormalPBasis

theorem orthonormalPBasis_properties {p : ℕ} [Fact p.Prime] : OrthonormalPBasisStability.{u} p := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E _ _ _ σ _ _ z hz zb hl
    exact isPBasis_residue_of_isOrthonormalPBasis σ z hz zb hl
  · intro N _ _ _ K K1 n z h hK hN hsep
    exact Desingularization.PowerSeriesHomomorphisms.OrthonormalPBasis.isOrthonormalPBasis_of_isSeparable N K K1 n z h hK hN hsep
  · intro N _ _ _ _ K'' Kc j e u s z hu hus hKc hz
    exact ⟨Desingularization.PowerSeriesHomomorphisms.OrthonormalPBasis.isOrthonormalPBasis_sumElim_closure N K'' Kc j e u s z hu hus hKc hz, Desingularization.PowerSeriesHomomorphisms.OrthonormalPBasis.norm_coeff_le_norm_eval N K'' j e u s hu hus⟩
  · intro C M _ _ _ _ f σ _ _ z hf hz hsph himm
    exact Desingularization.PowerSeriesHomomorphisms.OrthonormalPBasis.isOrthonormalPBasis_map_of_isometry f z hf hz hsph himm

end Desingularization.LogResolution.AdditivePolynomials
