import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.InjectiveSubstitution
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AnalyticFrame.SubstitutionInverse

theorem substitution_bijective_of_injective {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hT : HullDynamics.towerOfExtensions.{u} p) : MaximalExtensionProperties k p := by
  intro K P _ _ _ _ _ v η n t s j hj _ _ _ Y
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP Y.P₀ p := charP_of_injective_algebraMap (algebraMap k Y.P₀).injective p
  have : CompleteSpace P := Desingularization.SemistableReduction.RegularModels.GeometricFields.SphericallyComplete.completeSpace_of_sphericallyComplete Y.T.big.sph
  have : CompleteSpace Y.P₀ := Desingularization.SemistableReduction.RegularModels.GeometricFields.SphericallyComplete.completeSpace_of_sphericallyComplete Y.big₀.sph
  have hw0 : HullDynamics.autIdentityComponent Y.w₀ := by
    obtain ⟨r, hr⟩ := Y.st₀.tow
    exact bijective_of_injective hT ⟨Y.big₀.ac, Y.big₀.sph, Y.big₀.onto⟩ hr fun a a' ha ha' h =>
      (show IsInDomain a ∧ a = a' from (Y.st₀.sep a a' ha ha').1 h).2
  have hw : HullDynamics.autIdentityComponent Y.w := by
    obtain ⟨r, hr⟩ := Y.st.tow
    exact bijective_of_injective hT ⟨Y.T.big.ac, Y.T.big.sph, Y.T.big.onto⟩ hr fun a a' ha ha' h =>
      (show IsInDomain a ∧ a = a' from (Y.st.sep a a' ha ha').1 h).2
  refine ⟨?_, hw0.1, hw.1⟩
  rw [Y.Kj_eq]
  refine sup_eq_left.mpr (Subfield.closure_le.mpr ?_)
  rintro x ⟨f, g, hfg, rfl⟩
  have hfB : IsBounded (f : series n Y.P₀) := (Y.O_eq f).1 f.2
  have hgB : IsBounded g := hasBoundedCoeffs_of_upper hj (hfg ▸ hfB)
  obtain ⟨g', hg', rfl⟩ := subst_inverse hw0 hgB
  exact Y.K'_O f g' hg' hfg

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
