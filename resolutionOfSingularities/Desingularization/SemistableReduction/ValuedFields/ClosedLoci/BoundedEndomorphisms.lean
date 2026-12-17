import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.HullMembership
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics

theorem isBounded_endomorphism {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hS : stabilizer.{u} p) (hP3 : cubicPolynomial.{u}) (hGlobalFrame : GlobalFrames.ExistsGlobalFrame.{u} k p) : HullEndomorphism k := by
  intro L P _ _ _ _ _ m B y η Ψ hbig hsep hfib hcc hatt hv hgen
  exact HullEndomorphisms.mem_hull_of hS hP3 hGlobalFrame B y η Ψ hbig hsep hfib hcc hatt hv hgen

theorem hull_eq {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hA : HullAttracting k) (hD : HullDense k) (hG : HullGeneratesAlgebra k) (hE : HullEndomorphism k) (hF : fiberVolume k p) : ExistsHull k := by
  intro L P _ _ _ _ _ m B y η Ψ hbig hsep hfib hft hJ hcc Q _ _ _ i hQ hi hcard Ψ' hΨ'
  obtain ⟨hbc, -, -, -⟩ := hF L P m B y η Ψ hbig hsep hfib
  obtain ⟨Ψ'', hΨ'', hfib''⟩ := hbc Q i hi
  have e : Ψ'' = Ψ' := AlgHom.ext fun h => by rw [hΨ'', hΨ']
  subst e
  obtain ⟨hJ', hdense⟩ := hD L P m B y η Ψ hbig hsep hfib hJ hcc Q i hQ hi hcard Ψ'' hΨ''
  obtain ⟨hv, hgen⟩ := hG L Q m B y (i.comp η) Ψ'' hQ hsep hfib'' hft hJ' hdense
  have hatt := hA L Q m B y (i.comp η) Ψ'' hQ hsep hfib'' hJ'
  have hcc' : ConnectedComponents (i.comp η) Ψ'' := fun h hh I hI => by
    rw [hΨ'', coeff_map, AlgHom.comp_apply]
    show ‖i (coeff I (Ψ h))‖ < ‖i (η h)‖
    rw [hi, hi]
    exact hcc h hh I hI
  obtain ⟨H, -⟩ := hE L Q m B y (i.comp η) Ψ'' hQ hsep hfib'' hcc' hatt hv hgen
  exact ⟨H⟩

end Desingularization.SemistableReduction.RegularModels.HullDynamics
