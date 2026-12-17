import Desingularization.SemistableReduction.DerivationLifting.BoundedSeriesFieldMap
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedSeriesTransport
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : LevelData p η t (j + 1) hj .flat} {W : LineFlow Y}

abbrev extensionComp (Z : FlowStartData W) (E' : BigIsometricExtension k Z.E.Q) : BigIsometricExtension k P where
  Q := E'.Q
  big := E'.big
  i := E'.i.comp Z.E.i
  iso x := by rw [AlgHom.comp_apply, E'.iso, Z.E.iso]

variable (Z : FlowStartData W) (E' : BigIsometricExtension k Z.E.Q)

lemma norm_embedding_eq : ∀ x, ‖(E'.i : Z.E.Q →+* E'.Q) x‖ = ‖x‖ := E'.iso

lemma coeff_pullBoundedSeries (S : Subfield Z.E.Q) (f : {f : PowerSeries (S.map (E'.i : Z.E.Q →+* E'.Q)) // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f})
    (m : ℕ) : (E'.i : Z.E.Q →+* E'.Q) ((PowerSeries.coeff m (pullBoundedSeries (norm_embedding_eq Z E') S f).1 : S) : Z.E.Q) =
      ((PowerSeries.coeff m f.1 : S.map (E'.i : Z.E.Q →+* E'.Q)) : E'.Q) := by
  simp only [pullBoundedSeries, PowerSeries.coeff_map]
  exact apply_subfieldEquivMap_symm _ S _

lemma coeff_pushBoundedSeries (S : Subfield Z.E.Q) (f : {f : PowerSeries S // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f}) (m : ℕ) :
    ((PowerSeries.coeff m (pushBoundedSeries (norm_embedding_eq Z E') S f).1 : S.map (E'.i : Z.E.Q →+* E'.Q)) : E'.Q) =
      (E'.i : Z.E.Q →+* E'.Q) ((PowerSeries.coeff m f.1 : S) : Z.E.Q) := by
  simp only [pushBoundedSeries, PowerSeries.coeff_map]
  rfl

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedSeriesTransport
