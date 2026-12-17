import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.NormalSubschemes
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.DenseIsomorphismLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.NonvanishingIntegers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.ColoredRegularity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.Definitions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.RegularLocalRingNormal
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.Flatness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.flat_of_stalks_isDomain (p : ℕ) [Fact p.Prime] {W : Scheme.{u}} (f : W ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)))
    (hdom : ∀ w : W, IsDomain (W.presheaf.stalk w)) (hp : ∀ w : W, ((p : ℕ) : W.presheaf.stalk w) ≠ 0) :
    Flat f := by
  refine Flat.of_stalkMap f fun w => ?_
  let R := CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
  let y : Spec R := f.base w
  have hyP : y.asIdeal.IsPrime := y.2
  let _ : Algebra R ((Spec R).presheaf.stalk y) := StructureSheaf.stalkAlgebra R y
  have : IsLocalization.AtPrime ((Spec R).presheaf.stalk y) y.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R y
  let φ := (f.stalkMap w).hom
  let _ : Algebra ((Spec R).presheaf.stalk y) (W.presheaf.stalk w) := φ.toAlgebra
  let _ : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (W.presheaf.stalk w) := (φ.comp (algebraMap R _)).toAlgebra
  have : IsScalarTower R ((Spec R).presheaf.stalk y) (W.presheaf.stalk w) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have := hdom w
  have h1 : Module.Flat (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (W.presheaf.stalk w) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.flat_localInt_of_isDomain p _ (hp w)
  have h2 : Module.Flat ((Spec R).presheaf.stalk y) (W.presheaf.stalk w) :=
    (Module.flat_iff_of_isLocalization ((Spec R).presheaf.stalk y) y.asIdeal.primeCompl _).mpr h1
  exact h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.isNowhereDense_support_of_natCast_mem {W : Scheme.{u}} [IsReduced W] (n : ℕ)
    (hW : ∀ w : W, ((n : ℕ) : W.presheaf.stalk w) ≠ 0) (Z : W.IdealSheafData)
    (hZ : ∀ U : W.affineOpens, ((n : ℕ) : Γ(W, U)) ∈ Z.ideal U) : IsNowhereDense (Z.support : Set W) := by
  rw [Z.support.isClosed.isNowhereDense_iff]
  by_contra hne
  obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.2 hne
  obtain ⟨_, ⟨A, hA, rfl⟩, hwA, hAle⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open hw isOpen_interior
  have hbo : W.basicOpen ((n : ℕ) : Γ(W, A)) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hxA : x ∈ A := W.basicOpen_le _ hx
    have hxZ : x ∈ (Z.support : Set W) := interior_subset (hAle hxA)
    have h1 := (Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨A, hA⟩) hxA).1 hxZ
    exact ((Scheme.mem_zeroLocus_iff _ _ _).1 h1 _ (hZ ⟨A, hA⟩) hx).elim
  have h0 := eq_zero_of_basicOpen_eq_bot _ hbo
  apply hW w
  have := congrArg (W.presheaf.germ A w hwA) h0
  simpa only [map_natCast, map_zero] using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.normalized_blowup_flat (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.NormalizedBlowupFlatAndBoundaryNowhereDense.{u} p := by
  intro s X K _ W ν hν
  obtain ⟨-, -, -, hflat, hreg, hpπ, -⟩ := X.crs
  have : Flat X.str := hflat
  have hdomV : ∀ x : X.V, IsDomain (X.V.presheaf.stalk x) := fun x => by
    have : IsRegularLocalRing (X.V.presheaf.stalk x) := hreg x
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.regularLocalRingIsNormalDomain _).1
  have : IsReduced X.V := isReduced_of_isReduced_stalk _
  obtain ⟨D, hD, hDi⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.exists_dense_open_stalkMap_isIso hν
  have hpW := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.natCast_stalk_ne_zero_of_dense_iso ν p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.natCast_stalk_ne_zero_of_flat p X.str) D hD
    (fun w hw => (hDi w hw).1)
  obtain ⟨B, b, ν', -, -, -, hnorm, -⟩ := hν
  have hdomW : ∀ w : W, IsDomain (W.presheaf.stalk w) := fun w => (hnorm w).1
  have : IsReduced W := isReduced_of_isReduced_stalk _
  exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.flat_of_stalks_isDomain p (ν ≫ X.str) hdomW hpW,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.isNowhereDense_support_of_natCast_mem p hpW (X.π.comap ν) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.natCast_mem_comap ν X.π p hpπ)⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.Flatness
