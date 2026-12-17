import Desingularization.SemistableReduction.PthRootSeries.TangentSetting
import Desingularization.SemistableReduction.PthRootSeries.DiscCoordinates
import Desingularization.SemistableReduction.PthRootSeries.SeparatingTranscendenceBasisAdjoin
import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.SemistableReduction.OrthonormalFrames.FieldTower
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.PolydiscHull

section
variable {Q : Type u} [Field Q] {σ : Type}

lemma mem_span_of_mem_span_subfield (F : Subfield Q) (s : Set (MvPowerSeries σ Q)) {x : MvPowerSeries σ Q}
    (hx : x ∈ Submodule.span F s) : x ∈ Submodule.span Q s :=
  Submodule.span_le_restrictScalars F Q s hx

end

section
variable {k A B : Type u} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] {σ : Type}

noncomputable def mapAlgHom (f : A →ₐ[k] B) : MvPowerSeries σ A →ₐ[k] MvPowerSeries σ B where
  toRingHom := MvPowerSeries.map (f : A →+* B)
  commutes' c := by
    ext I
    simp [MvPowerSeries.algebraMap_apply]

@[simp] lemma mapAlgHom_apply (f : A →ₐ[k] B) (g : MvPowerSeries σ A) :
    mapAlgHom (σ := σ) f g = MvPowerSeries.map (f : A →+* B) g := rfl

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.PolydiscHull
