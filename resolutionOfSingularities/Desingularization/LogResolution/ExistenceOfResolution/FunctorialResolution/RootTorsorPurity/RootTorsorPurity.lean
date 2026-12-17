import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.RegularStalksAndZeroLoci
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootPowerMapFlatness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootTorsorAndLift
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorPurity.RootTorsorPurity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

section

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorPurity.fromSpecStalk_comp_apply (x : X) (P : Spec (X.presheaf.stalk x)) :
    f (X.fromSpecStalk x P) = Y.fromSpecStalk (f x) (Spec.map (f.stalkMap x) P) := by
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Scheme.SpecMap_stalkMap_fromSpecStalk]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorPurity.fromSpecStalk_specializes (x : X) (P : Spec (X.presheaf.stalk x)) : X.fromSpecStalk x P ⤳ x := by
  have : X.fromSpecStalk x P ∈ Set.range (X.fromSpecStalk x) := ⟨P, rfl⟩
  rwa [Scheme.range_fromSpecStalk] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorPurity.mem_support_comap_iff (J : Y.IdealSheafData) (y : X) :
    y ∈ ((J.comap f).support : Set X) ↔ f y ∈ (J.support : Set Y) := by
  rw [Scheme.IdealSheafData.support_comap]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorPurity.exists_generization_lift_of_flat [Flat f] (x : X) (z : Y) (hz : z ⤳ f x) : ∃ y : X, y ⤳ x ∧ f y = z := by
  have hz' : z ∈ Set.range (Y.fromSpecStalk (f x)) := by rw [Scheme.range_fromSpecStalk]; exact hz
  obtain ⟨pt, rfl⟩ := hz'
  algebraize [(f.stalkMap x).hom]
  have hfl : Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := Flat.stalkMap f x
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  have : pt.asIdeal.IsPrime := pt.isPrime
  obtain ⟨P, -, hP, hPo⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := pt.asIdeal)
    (q := maximalIdeal (Y.presheaf.stalk (f x))) (maximalIdeal (X.presheaf.stalk x))
    (le_maximalIdeal pt.2.ne_top)
  refine ⟨X.fromSpecStalk x ⟨P, hP⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorPurity.fromSpecStalk_specializes x _, ?_⟩
  refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorPurity.fromSpecStalk_comp_apply f x _).trans ?_
  congr 1
  exact PrimeSpectrum.ext hPo.over.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorPurity.prime_eq_maximalIdeal_of_minimal (x : X) (J : Y.IdealSheafData) (hx : x ∈ ((J.comap f).support : Set X))
    (hmin : ∀ y ∈ ((J.comap f).support : Set X), y ⤳ x → y = x) (Q : Ideal (X.presheaf.stalk x)) (hQ : Q.IsPrime)
    (hle : Q.comap (f.stalkMap x).hom = maximalIdeal (Y.presheaf.stalk (f x))) :
    Q = maximalIdeal (X.presheaf.stalk x) := by
  obtain ⟨P, rfl⟩ : ∃ P : Spec (X.presheaf.stalk x), P.asIdeal = Q := ⟨⟨Q, hQ⟩, rfl⟩
  have h1 : X.fromSpecStalk x P = x := by
    apply hmin _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorPurity.fromSpecStalk_specializes x _)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorPurity.mem_support_comap_iff, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorPurity.fromSpecStalk_comp_apply]
    have : (Spec.map (f.stalkMap x)) P = closedPoint (Y.presheaf.stalk (f x)) :=
      PrimeSpectrum.ext hle
    rw [this, Scheme.fromSpecStalk_closedPoint]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorPurity.mem_support_comap_iff f J x).1 hx
  have h2 : P = closedPoint (X.presheaf.stalk x) :=
    (X.fromSpecStalk x).isEmbedding.injective (h1.trans Scheme.fromSpecStalk_closedPoint.symm)
  exact congrArg PrimeSpectrum.asIdeal h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorPurity.stalk_ringKrullDim_eq_of_flat_of_minimal [Flat f] [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (x : X) (J : Y.IdealSheafData)
    (hx : x ∈ ((J.comap f).support : Set X))
    (hmin : ∀ y ∈ ((J.comap f).support : Set X), y ⤳ x → y = x) :
    ringKrullDim (X.presheaf.stalk x) = ringKrullDim (Y.presheaf.stalk (f x)) := by
  algebraize [(f.stalkMap x).hom]
  have hfl : Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := Flat.stalkMap f x
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  set I := (maximalIdeal (Y.presheaf.stalk (f x))).map (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) with hI
  have : (maximalIdeal (X.presheaf.stalk x)).LiesOver (maximalIdeal (Y.presheaf.stalk (f x))) :=
    ⟨(((local_hom_TFAE (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x))).out 1 5 rfl rfl).mp inferInstance).symm⟩
  have hIS : I ≤ maximalIdeal (X.presheaf.stalk x) := Ideal.map_le_iff_le_comap.mpr
    (le_of_eq ((maximalIdeal (X.presheaf.stalk x)).over_def (maximalIdeal (Y.presheaf.stalk (f x)))))
  have hh := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal (Y.presheaf.stalk (f x))) (maximalIdeal (X.presheaf.stalk x))
  have hIP : ((maximalIdeal (X.presheaf.stalk x)).map (Ideal.Quotient.mk I)).IsPrime :=
    Ideal.isPrime_map_quotientMk_of_isPrime hIS
  have h0 : ((maximalIdeal (X.presheaf.stalk x)).map (Ideal.Quotient.mk I)).height = 0 := by
    rw [Ideal.height_eq_zero_iff]
    refine ⟨⟨hIP, bot_le⟩, fun Q' hQ' hle => ?_⟩
    have hQ'p : Q'.IsPrime := hQ'.1
    have hker : I ≤ Q'.comap (Ideal.Quotient.mk I) := fun a ha => by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact Q'.zero_mem
    have hc : (Q'.comap (Ideal.Quotient.mk I)).comap (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) = maximalIdeal (Y.presheaf.stalk (f x)) :=
      le_antisymm (le_maximalIdeal (Ideal.IsPrime.comap _).ne_top)
        ((Ideal.map_le_iff_le_comap (f := algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x))).mp hker)
    change Ideal.comap (f.stalkMap x).hom _ = _ at hc
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorPurity.prime_eq_maximalIdeal_of_minimal f x J hx hmin _ (Ideal.IsPrime.comap _) hc
    rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Q', this]
  rw [← maximalIdeal_height_eq_ringKrullDim, ← maximalIdeal_height_eq_ringKrullDim, hh, h0, add_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorPurity.stalk_ringKrullDim_eq_of_flat_of_pure [Flat f] [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (J : Y.IdealSheafData) (c : WithBot ℕ∞)
    (hJ : ∀ z ∈ (J.support : Set Y), (∀ w ∈ (J.support : Set Y), w ⤳ z → w = z) →
      ringKrullDim (Y.presheaf.stalk z) = c)
    (x : X) (hx : x ∈ ((J.comap f).support : Set X))
    (hmin : ∀ y ∈ ((J.comap f).support : Set X), y ⤳ x → y = x) :
    ringKrullDim (X.presheaf.stalk x) = c := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorPurity.stalk_ringKrullDim_eq_of_flat_of_minimal f x J hx hmin]
  refine hJ _ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorPurity.mem_support_comap_iff f J x).1 hx) fun w hw hwx => ?_
  obtain ⟨y, hyx, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorPurity.exists_generization_lift_of_flat f x w hwx
  rw [hmin y ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorPurity.mem_support_comap_iff f J y).2 hw) hyx]

end

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorPurity.isNoetherianRing_localInt (p : ℕ) [Fact p.Prime] : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) :=
  IsLocalization.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
    (isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm)

end

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsor_fiber_pureDimensional : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootTorsorFiberPureDimensional.{u} p := fun E r0 h1 x hx hmin => by
  have : Flat (pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p r0)) :=
    MorphismProperty.of_isPullback (P := @Flat) (IsPullback.of_hasPullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p r0)).flip
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.flat_surjective_rootPowerMap p r0 h1).1
  have : IsLocallyNoetherian E.EE := by
    have := E.lft
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isLocallyNoetherian_of_locallyOfFiniteType_noetherian E.s
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorPurity.stalk_ringKrullDim_eq_of_flat_of_pure _ E.I _ E.pure x hx hmin

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorPurity.RootTorsorPurity
