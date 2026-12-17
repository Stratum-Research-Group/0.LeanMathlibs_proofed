import Desingularization.SemistableReduction.OrthonormalFrames.MinpolyCoeffTateAlgebra
universe u
namespace Desingularization.SemistableReduction.AffinoidFrames

theorem minpolyMemTate_of_memClosurePolynomialsOfLeadingForms (hP3 : UniversalPolydiscs.MemClosurePolynomialsOfLeadingForms.{u}) : MinpolyMemTate.{u} := by
  intro H _ _ _ P Pc A m s w b hP hnorm hG hPc hb hTA hctl y hyA hy1 i
  exact TateClosure.minpoly_coeff_memTateAlgebra hP3 hP hnorm hG hPc hb hTA hctl hyA hy1 i

end Desingularization.SemistableReduction.AffinoidFrames
