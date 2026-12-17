import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.AdmissibilityConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.TiltDimension
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.exists_topologicalKrullDim_tilt_le {p : ℕ} [Fact p.Prime] (S : Type u) [CommRing S] (hft : ∃ f : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* S, f.FiniteType)
    (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) : ∃ N : ℕ, topologicalKrullDim tb.Vb.X ≤ (N : WithBot ℕ∞) := by
  obtain ⟨f, hf⟩ := hft
  let := f.toAlgebra
  have hA : Algebra.FiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) S := hf
  obtain ⟨ι, _, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial'.mp hA
  have : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.isNoetherianRing_intLocalizationAtPrime p
  refine ⟨1 + Fintype.card ι, ?_⟩
  have hX : topologicalKrullDim tb.Vb.X = topologicalKrullDim (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p S) :=
    IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso tb.e).isHomeomorph
  have hSpec : topologicalKrullDim (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p S) = ringKrullDim (S ⧸ Ideal.span {((p : ℕ) : S)}) :=
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _
  have hQuot : ringKrullDim (S ⧸ Ideal.span {((p : ℕ) : S)}) ≤ ringKrullDim S :=
    ringKrullDim_quotient_le _
  have hSurj : ringKrullDim S ≤ ringKrullDim (MvPolynomial ι (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) :=
    ringKrullDim_le_of_surjective g.toRingHom hg
  have hPoly := MvPolynomial.ringKrullDim_of_isNoetherianRing (R := _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (ι := ι)
  have hBase : ringKrullDim (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ≤ 1 := by
    rw [← Nat.cast_one, ← Ring.krullDimLE_iff]
    infer_instance
  rw [hX, hSpec]
  refine hQuot.trans (hSurj.trans ?_)
  rw [hPoly, ENat.card_eq_coe_fintype_card]
  calc ringKrullDim (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) + (Fintype.card ι : WithBot ℕ∞) ≤ 1 + (Fintype.card ι : WithBot ℕ∞) := by
        gcongr
    _ = ((1 + Fintype.card ι : ℕ) : WithBot ℕ∞) := by push_cast; rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.TiltDimension
