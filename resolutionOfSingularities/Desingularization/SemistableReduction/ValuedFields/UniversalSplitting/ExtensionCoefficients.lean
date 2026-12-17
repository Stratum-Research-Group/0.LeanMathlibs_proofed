import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.PullbackPushforward
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.BaseChangePullback
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : ChartDatum p η t (j + 1) hj .flat} {W : FlowDatum Y}

abbrev extensionCoefficients (Z : InitialData W) (E' : FieldExtensionData k Z.E.Q) : FieldExtensionData k P where
  Q := E'.Q
  big := E'.big
  i := E'.i.comp Z.E.i
  iso x := by rw [AlgHom.comp_apply, E'.iso, Z.E.iso]

variable (Z : InitialData W) (E' : FieldExtensionData k Z.E.Q)

lemma index_eq_self : ∀ x, ‖(E'.i : Z.E.Q →+* E'.Q) x‖ = ‖x‖ := E'.iso

lemma coeff_pullback (S : Subfield Z.E.Q) (f : {f : PowerSeries (S.map (E'.i : Z.E.Q →+* E'.Q)) // IsBounded f})
    (m : ℕ) : (E'.i : Z.E.Q →+* E'.Q) ((PowerSeries.coeff m (pullback (index_eq_self Z E') S f).1 : S) : Z.E.Q) =
      ((PowerSeries.coeff m f.1 : S.map (E'.i : Z.E.Q →+* E'.Q)) : E'.Q) := by
  simp only [pullback, PowerSeries.coeff_map]
  exact coordEquiv_symm _ S _

lemma coeff_pushforward (S : Subfield Z.E.Q) (f : {f : PowerSeries S // IsBounded f}) (m : ℕ) :
    ((PowerSeries.coeff m (pushforward (index_eq_self Z E') S f).1 : S.map (E'.i : Z.E.Q →+* E'.Q)) : E'.Q) =
      (E'.i : Z.E.Q →+* E'.Q) ((PowerSeries.coeff m f.1 : S) : Z.E.Q) := by
  simp only [pushforward, PowerSeries.coeff_map]
  rfl

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.BaseChangePullback
