import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalIdealOffSupport.AffineGenerators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.Definitions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupLocalizedIntegers
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupLocalizedIntegersSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.ColoredRegularity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.LiftedIntegers : Type u := ULift.{u} ℤ

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.toSpecLiftedIntegers (Y : Scheme.{u}) : Y ⟶ Spec (CommRingCat.of _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.LiftedIntegers.{u}) :=
  Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ((Int.castRingHom Γ(Y, ⊤)).comp ULift.ringEquiv.toRingHom))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.natIdeal (n : ℕ) : (Spec (CommRingCat.of _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.LiftedIntegers.{u})).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (Ideal.span {((n : ℕ) : Γ(Spec (CommRingCat.of _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.LiftedIntegers.{u}), ⊤))})

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.natCast_mem_natIdeal_comap {Z : Scheme.{u}} (h : Z ⟶ Spec (CommRingCat.of _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.LiftedIntegers.{u})) (n : ℕ)
    (U : Z.affineOpens) : ((n : ℕ) : Γ(Z, U)) ∈ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.natIdeal n).comap h).ideal U := by
  rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.natIdeal n) h ⟨⊤, isAffineOpen_top _⟩ U (by simp)]
  have h1 : ((n : ℕ) : Γ(Spec (CommRingCat.of _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.LiftedIntegers.{u}), ⊤)) ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.natIdeal n).ideal ⟨⊤, isAffineOpen_top _⟩ := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.natIdeal, Scheme.IdealSheafData.ofIdealTop_ideal]
    have : ((n : ℕ) : Γ(Spec (CommRingCat.of _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.LiftedIntegers.{u}), ⊤)) =
        (Spec (CommRingCat.of _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.LiftedIntegers.{u})).presheaf.map (homOfLE (le_top : (⊤ : (Spec (CommRingCat.of _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.LiftedIntegers.{u})).Opens) ≤ ⊤)).op
          ((n : ℕ) : Γ(Spec (CommRingCat.of _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.LiftedIntegers.{u}), ⊤)) := by rw [map_natCast]
    rw [this]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)
  have h2 := Ideal.mem_map_of_mem (h.appLE ⊤ U.1 (by simp)).hom h1
  rwa [map_natCast] at h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.natIdeal_comap_le {Y : Scheme.{u}} (I : Y.IdealSheafData) (n : ℕ)
    (hI : ∀ U : Y.affineOpens, ((n : ℕ) : Γ(Y, U)) ∈ I.ideal U) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.natIdeal n).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.toSpecLiftedIntegers Y) ≤ I := by
  intro U
  rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.natIdeal n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.toSpecLiftedIntegers Y) ⟨⊤, isAffineOpen_top _⟩ U (by simp),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.natIdeal, Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_map, Ideal.map_span, Set.image_singleton, map_natCast,
    Ideal.span_le, Set.singleton_subset_iff]
  exact hI U

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.natCast_mem_comap {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData) (n : ℕ)
    (hI : ∀ U : Y.affineOpens, ((n : ℕ) : Γ(Y, U)) ∈ I.ideal U) (U : X.affineOpens) :
    ((n : ℕ) : Γ(X, U)) ∈ (I.comap f).ideal U := by
  have hle : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.natIdeal n).comap (f ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.toSpecLiftedIntegers Y) ≤ I.comap f := by
    rw [Scheme.IdealSheafData.comap_comp]
    exact Scheme.IdealSheafData.comap_mono f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.natIdeal_comap_le I n hI)
  exact hle U (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.natCast_mem_natIdeal_comap (f ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.toSpecLiftedIntegers Y) n U)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.isProper_of_isNormalizedBlowup {V W : Scheme.{u}} [IsLocallyNoetherian V] {ν : W ⟶ V} {K : V.IdealSheafData}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν K) : IsProper ν := by
  obtain ⟨B, b, ν', hb, hcomp, hfin, -⟩ := h
  have : IsProper b := _root_.Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hb
  subst hcomp
  infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.isEffectiveCartier_comap_of_locally_principal {V W : Scheme.{u}} (ν : W ⟶ V) (π I : V.IdealSheafData)
    (hsupp : (I.support : Set V) ⊆ π.support)
    (hZ : ∀ w ∈ ((π.comap ν).support : Set W), ∃ (U : W.affineOpens) (f : Γ(W, U.1)),
      w ∈ U.1 ∧ f ∈ nonZeroDivisors Γ(W, U.1) ∧ (I.comap ν).ideal U = Ideal.span {f}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I.comap ν) := by
  intro w
  by_cases hw : w ∈ ((π.comap ν).support : Set W)
  · exact hZ w hw
  · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalIdealOffSupport.exists_affine_generator_of_not_mem_support
    rw [Scheme.IdealSheafData.support_comap]
    intro h
    apply hw
    rw [Scheme.IdealSheafData.support_comap]
    exact hsupp h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.window_blowup_colored_regular_of (p : ℕ) [Fact p.Prime] (hEx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.NormalizedBlowupExistsProper.{u} p) (hFl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.NormalizedBlowupFlatAndBoundaryNowhereDense.{u} p) (hReg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.NormalizedBlowupRegularOffCenter.{u})
    (hDim : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.NormalizedBlowupDimensionLe.{u} p) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.WindowBlowupGood.{u} p) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.WindowColorsClosedCover.{u} p) (hPr : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.WindowIdealPrincipalOnBlowup.{u} p)
    (hPow : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.CartierOfPowerCartier.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBlowupIsColouredRegular.{u} p := by
  intro s T hT Θ X J K hJ hA hK
  have hKs : (K.support : Set X.V) ⊆ X.π.support := hK.2.1
  refine ⟨hEx s X K hKs, fun W ν hν => ?_⟩
  obtain ⟨hsep, hlft, hqc, -, hreg, hp, -, -, -, -, -⟩ := X.crs
  have : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.isNoetherianRing_intLocalizationAtPrime p
  have : IsLocallyNoetherian X.V := LocallyOfFiniteType.isLocallyNoetherian X.str
  have : IsProper ν := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.isProper_of_isNormalizedBlowup hν
  obtain ⟨hflat, hnd⟩ := hFl s X K hKs W ν hν
  obtain ⟨hcl, hun⟩ := hC s T hT Θ X J K hJ hA hK W ν hν
  have hgood := hG s T hT Θ X J K hJ hA hK W ν hν
  have hπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (X.π.comap ν) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.isEffectiveCartier_comap_of_locally_principal ν X.π X.π subset_rfl (fun w hw => by
    obtain ⟨-, -, -, -, -, -, hc, -⟩ := hgood w hw
    exact hc)
  refine ⟨⟨inferInstance, inferInstance, inferInstance, hflat, fun w => ?_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.natCast_mem_comap ν X.π p hp, hnd,
    Set.toFinite _, hcl, hun, hgood⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.isEffectiveCartier_comap_of_locally_principal ν X.π J hJ.2.1 (hPr s T hT Θ X J K hJ hA hK W ν hν),
    hPow X.V W X.Tm X.π X.r0 (by have := X.r0_ge; omega) X.Tm_pow ν hπ, hDim s X K hKs W ν hν⟩
  by_cases hw : w ∈ ((X.π.comap ν).support : Set W)
  · obtain ⟨hr, -⟩ := hgood w hw
    exact hr
  · refine hReg X.V W K ν hν hreg w fun h => hw ?_
    rw [Scheme.IdealSheafData.support_comap]
    exact hKs h

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.ColoredRegularity
