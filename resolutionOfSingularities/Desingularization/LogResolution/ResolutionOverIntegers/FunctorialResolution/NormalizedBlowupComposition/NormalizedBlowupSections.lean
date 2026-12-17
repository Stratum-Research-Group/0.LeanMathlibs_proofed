import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.PrincipalChartCoverComap
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus

theorem app_bijective_of_isIso_restrict {X Y : Scheme.{u}} (f : X ⟶ Y) (D : Y.Opens) [IsIso (f ∣_ D)] :
    Function.Bijective (f.app D).hom := by
  have h1 : IsIso ((f ∣_ D).app ⊤) := Scheme.Hom.isIso_app _ _ (by
    intro x _
    refine ⟨(inv (f ∣_ D)).base x, ?_⟩
    show ((inv (f ∣_ D)) ≫ (f ∣_ D)) x = x
    rw [IsIso.inv_hom_id]
    rfl)
  change IsIso ((f ∣_ D).appTop) at h1
  rw [morphismRestrict_appTop] at h1
  have h2 : IsIso (f.app (D.ι ''ᵁ ⊤)) :=
    @IsIso.of_isIso_comp_right _ _ _ _ _ (f.app (D.ι ''ᵁ ⊤)) _
      (by rw [eqToHom_op, eqToHom_map]; exact CategoryTheory.instIsIsoEqToHom _) h1
  rw [Scheme.Opens.ι_image_top] at h2
  exact ConcreteCategory.bijective_of_isIso _

theorem notMem_support_of_mem_basicOpen {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens)
    {f : Γ(X, U.1)} (hf : f ∈ I.ideal U) : ∀ z ∈ X.basicOpen f, z ∉ I.support := by
  intro z hz hzs
  have hzU : z ∈ U.1 := X.basicOpen_le f hz
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hzU, Scheme.mem_zeroLocus_iff] at hzs
  exact hzs f hf hz

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus
