import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ReductionSetting
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.SpecializationCoordinate
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.RelativelySeparableModel
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.SphericallyCompleteTower
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.NormalHullTransfer

section
variable {Q : Type u} [Field Q] {σ : Type}

lemma span_sub (F : Subfield Q) (s : Set (MvPowerSeries σ Q)) {x : MvPowerSeries σ Q}
    (hx : x ∈ Submodule.span F s) : x ∈ Submodule.span Q s :=
  Submodule.span_le_restrictScalars F Q s hx

end

section
variable {k A B : Type u} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] {σ : Type}

noncomputable def chartMap (f : A →ₐ[k] B) : MvPowerSeries σ A →ₐ[k] MvPowerSeries σ B where
  toRingHom := MvPowerSeries.map (f : A →+* B)
  commutes' c := by
    ext I
    simp [MvPowerSeries.algebraMap_apply]

@[simp] lemma algMap_apply (f : A →ₐ[k] B) (g : MvPowerSeries σ A) :
    chartMap (σ := σ) f g = MvPowerSeries.map (f : A →+* B) g := rfl

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.NormalHullTransfer
