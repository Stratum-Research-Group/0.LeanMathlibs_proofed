import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.TaylorPolydiscs.TateExpansionHullCoordinates
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs

theorem existsHullOfGenerators_of_algebraicImmediate {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hS : AlgebraicImmediateMemClosureOfMaximal.{u} p) (hP3 : MemClosurePolynomialsOfLeadingForms.{u}) (hGaussField : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussFieldExists.{u} k p) : ExistsHullOfGenerators k := by
  intro L P _ _ _ _ _ m B y η Ψ hbig hsep hfib hcc hatt hv hgen
  exact RestrictedExpansion.exists_tateExpansionHull_coords_eq hS hP3 hGaussField B y η Ψ hbig hsep hfib hcc hatt hv hgen

theorem existsTateExpansionHull_of_hull {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hA : HullSupNormAttained k) (hD : HullDenseOrbitAfterExtension k) (hG : ExistsGenericCoordinatesOfDenseOrbit k) (hE : ExistsHullOfGenerators k) (hF : UniversalPolydiscFiberBaseChangeAndVolume k p) : ExistsTateExpansionHull k := by
  intro L P _ _ _ _ _ m B y η Ψ hbig hsep hfib hft hJ hcc Q _ _ _ i hQ hi hcard Ψ' hΨ'
  obtain ⟨hbc, -, -, -⟩ := hF L P m B y η Ψ hbig hsep hfib
  obtain ⟨Ψ'', hΨ'', hfib''⟩ := hbc Q i hi
  have e : Ψ'' = Ψ' := AlgHom.ext fun h => by rw [hΨ'', hΨ']
  subst e
  obtain ⟨hJ', hdense⟩ := hD L P m B y η Ψ hbig hsep hfib hJ hcc Q i hQ hi hcard Ψ'' hΨ''
  obtain ⟨hv, hgen⟩ := hG L Q m B y (i.comp η) Ψ'' hQ hsep hfib'' hft hJ' hdense
  have hatt := hA L Q m B y (i.comp η) Ψ'' hQ hsep hfib'' hJ'
  have hcc' : NormCoeffLtNormBase (i.comp η) Ψ'' := fun h hh I hI => by
    rw [hΨ'', coeff_map, AlgHom.comp_apply]
    show ‖i (coeff I (Ψ h))‖ < ‖i (η h)‖
    rw [hi, hi]
    exact hcc h hh I hI
  obtain ⟨H, -⟩ := hE L Q m B y (i.comp η) Ψ'' hQ hsep hfib'' hcc' hatt hv hgen
  exact ⟨H⟩

end Desingularization.SemistableReduction.UniversalPolydiscs
