import Desingularization.ToricNormalizationOfLogResolution
import Desingularization.LogResolution.OpenRegularLocus

open AlgebraicGeometry IsLocalRing

universe u

namespace Desingularization.LogResolution.ModelsOverDVR.ResidueCharZero.QuasiExcellence

theorem isNoetherian_isQuasiExcellent_of_residueCharZero : Desingularization.SemistableModelConstruction.ToricModels.NoetherianQuasiExcellentOfResidueCharZero.{u} := by
  intro O _ _ _ h0 X f hf
  obtain ⟨-, hlft, hqc, -, -⟩ := hf
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  exact ⟨{}, Desingularization.LogResolution.OpenRegularLocusOverDvr.isQuasiExcellent_of_locallyOfFiniteType O h0 X f⟩

end Desingularization.LogResolution.ModelsOverDVR.ResidueCharZero.QuasiExcellence
