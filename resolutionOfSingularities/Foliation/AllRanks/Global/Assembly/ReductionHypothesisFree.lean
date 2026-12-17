import Foliation.Statement.AnyRankReduction
import Foliation.Statement.AnyRankNonVacuity
import Foliation.Curves.GaloisCharts.ReductionToSmoothOfWeakResolution
import ResolutionCharZero.MainTheorem
import Foliation.AllRanks.Global.Assembly.TangentTransferFromStalk

import Foliation.AllRanks.Global.Assembly.ReductionOfGRho

open AlgebraicGeometry CategoryTheory Topology Foliation.Statement RationalCharts Foliation.Curves.GaloisCharts

universe u

namespace Foliation.AllRanks.Global.Assembly

section Transport

variable {k K L : Type u} [Field k] [CommRing K] [CommRing L] [Algebra k K] [Algebra k L]
  (e : K ≃+* L) (he : ∀ c : k, e (algebraMap k K c) = algebraMap k L c)

theorem transportDerivation_apply' (D : Derivation k K K) (b : L) :
    transportDerivation' e he D b = e (D (e.symm b)) := by
  have h := Curves.GaloisCharts.transportDerivation_apply' e he D (e.symm b)
  simpa using h

theorem transportDerivation_add (D E : Derivation k K K) :
    transportDerivation' e he (D + E) = transportDerivation' e he D + transportDerivation' e he E := by
  ext b; simp [transportDerivation_apply']

theorem transportDerivation_zero : transportDerivation' e he (0 : Derivation k K K) = 0 := by
  ext b; simp [transportDerivation_apply']

theorem transportDerivation_smul (c : K) (D : Derivation k K K) :
    transportDerivation' e he (c • D) = e c • transportDerivation' e he D := by
  ext b; simp [transportDerivation_apply']

theorem transportDerivation_lie (D E : Derivation k K K) :
    transportDerivation' e he ⁅D, E⁆ = ⁅transportDerivation' e he D, transportDerivation' e he E⁆ := by
  ext b; simp [transportDerivation_apply', Derivation.commutator_apply]

theorem transportDerivation_injective : Function.Injective (transportDerivation' e he) := by
  intro D E h
  ext a
  have h1 := congrArg (fun T : Derivation k L L => T (e a)) h
  simp only [Curves.GaloisCharts.transportDerivation_apply'] at h1
  exact e.injective h1

end Transport

section TransportF

variable {k K L : Type u} [Field k] [CommRing K] [CommRing L] [Algebra k K] [Algebra k L]
  (e : K ≃+* L) (he : ∀ c : k, e (algebraMap k K c) = algebraMap k L c)

theorem ringEquiv_symm_commutes_algebraMap (h : ∀ c : k, e (algebraMap k K c) = algebraMap k L c) :
    ∀ c : k, e.symm (algebraMap k L c) = algebraMap k K c := fun c => by
  rw [← h c, RingEquiv.symm_apply_apply]

theorem transportDerivation_transportDerivation_symm (D' : Derivation k L L) :
    transportDerivation' e he (transportDerivation' e.symm (ringEquiv_symm_commutes_algebraMap e he) D') = D' := by
  ext b; simp [transportDerivation_apply']

noncomputable def foliationTransportRingEquiv (F : Submodule K (Derivation k K K)) : Submodule L (Derivation k L L) where
  carrier := {D' | ∃ D ∈ F, transportDerivation' e he D = D'}
  add_mem' := by
    rintro _ _ ⟨D, hD, rfl⟩ ⟨E, hE, rfl⟩
    exact ⟨D + E, F.add_mem hD hE, transportDerivation_add e he D E⟩
  zero_mem' := ⟨0, F.zero_mem, transportDerivation_zero e he⟩
  smul_mem' := by
    rintro c _ ⟨D, hD, rfl⟩
    refine ⟨e.symm c • D, F.smul_mem _ hD, ?_⟩
    rw [transportDerivation_smul]
    simp

theorem mem_foliationTransportRingEquiv (F : Submodule K (Derivation k K K)) (D' : Derivation k L L) :
    D' ∈ foliationTransportRingEquiv e he F ↔ ∃ D ∈ F, transportDerivation' e he D = D' := Iff.rfl

theorem foliationTransportRingEquiv_lie_mem (F : Submodule K (Derivation k K K)) (hF : ∀ D ∈ F, ∀ E ∈ F, ⁅D, E⁆ ∈ F) :
    ∀ D ∈ foliationTransportRingEquiv e he F, ∀ E ∈ foliationTransportRingEquiv e he F, ⁅D, E⁆ ∈ foliationTransportRingEquiv e he F := by
  rintro _ ⟨D, hD, rfl⟩ _ ⟨E, hE, rfl⟩
  exact ⟨⁅D, E⁆, hF D hD E hE, transportDerivation_lie e he D E⟩

noncomputable def foliationTransportRingEquivAddHom (F : Submodule K (Derivation k K K)) : F →+ foliationTransportRingEquiv e he F where
  toFun D := ⟨transportDerivation' e he D, D, D.2, rfl⟩
  map_zero' := Subtype.ext (transportDerivation_zero e he)
  map_add' D E := Subtype.ext (transportDerivation_add e he D E)

theorem finrank_foliationTransportRingEquiv (F : Submodule K (Derivation k K K)) :
    Module.finrank L (foliationTransportRingEquiv e he F) = Module.finrank K F := by
  have hb : Function.Bijective (foliationTransportRingEquivAddHom e he F) := by
    refine ⟨fun D E h => Subtype.ext (transportDerivation_injective e he (congrArg Subtype.val h)), ?_⟩
    rintro ⟨_, D, hD, rfl⟩
    exact ⟨⟨D, hD⟩, rfl⟩
  have h := rank_eq_of_equiv_equiv (R := K) (R' := L) (M := F) (M₁ := foliationTransportRingEquiv e he F) e
    (AddEquiv.ofBijective (foliationTransportRingEquivAddHom e he F) hb) e.bijective
    (fun c D => Subtype.ext (transportDerivation_smul e he c D))
  unfold Module.finrank
  rw [h]

theorem isCompl_foliationTransportRingEquiv {P C : Submodule K (Derivation k K K)} (h : IsCompl P C) :
    IsCompl (foliationTransportRingEquiv e he P) (foliationTransportRingEquiv e he C) := by
  constructor
  · rw [Submodule.disjoint_def]
    rintro _ ⟨D, hD, rfl⟩ ⟨E, hE, hED⟩
    have hDE : E = D := transportDerivation_injective e he hED
    rw [hDE] at hE
    have h0 : D = 0 := (Submodule.disjoint_def.mp h.1) D hD hE
    rw [h0, transportDerivation_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro D' _
    have hm : transportDerivation' e.symm (ringEquiv_symm_commutes_algebraMap e he) D' ∈ P ⊔ C := by
      rw [h.2.eq_top]; exact Submodule.mem_top
    obtain ⟨p, hp, c, hc, hpc⟩ := Submodule.mem_sup.mp hm
    rw [← transportDerivation_transportDerivation_symm e he D', ← hpc, transportDerivation_add]
    exact Submodule.add_mem_sup ⟨p, hp, rfl⟩ ⟨c, hc, rfl⟩

end TransportF

section TransportFField

variable {k K L : Type u} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
  (e : K ≃+* L) (he : ∀ c : k, e (algebraMap k K c) = algebraMap k L c)

theorem derivationBaseChangeSpan_comp_ringEquiv {B' : Type u} [Field B'] [Algebra k B'] (ιK : L →+* B') (F : Submodule K (Derivation k K K)) :
    derivationBaseChangeSpan (ιK.comp e.toRingHom) F = derivationBaseChangeSpan ιK (foliationTransportRingEquiv e he F) := by
  unfold derivationBaseChangeSpan
  congr 1
  ext Dt
  constructor
  · rintro ⟨D, hD, h⟩
    refine ⟨transportDerivation' e he D, ⟨D, hD, rfl⟩, fun b => ?_⟩
    have h1 := h (e.symm b)
    simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.apply_symm_apply] at h1
    rw [h1, transportDerivation_apply']
  · rintro ⟨_, ⟨D, hD, rfl⟩, h⟩
    refine ⟨D, hD, fun a => ?_⟩
    have h1 := h (e a)
    simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    rw [h1, Curves.GaloisCharts.transportDerivation_apply']

theorem logFoliationOnChart_comp_ringEquiv {B B' : Type u} [CommRing B] [Field B'] [Algebra k B] [Algebra k B'] [Algebra B B']
    (ιK : L →+* B') (F : Submodule K (Derivation k K K)) {r : ℕ} (x : Fin r → B) :
    logFoliationOnChart (ιK.comp e.toRingHom) F x = logFoliationOnChart ιK (foliationTransportRingEquiv e he F) x := by
  unfold logFoliationOnChart
  congr 1
  ext θ
  show (∃ η ∈ derivationBaseChangeSpan (ιK.comp e.toRingHom) F, _) ↔ (∃ η ∈ derivationBaseChangeSpan ιK (foliationTransportRingEquiv e he F), _)
  rw [derivationBaseChangeSpan_comp_ringEquiv e he]

end TransportFField

set_option linter.style.haveILetI false

section StalkTransfer

open TopCat

variable {k : Type u} [Field k]

theorem algebraMap_stalk_germ_eq_germToFunctionField {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] (U : X.Opens) (x : X) (hx : x ∈ U) (s : Γ(X, U)) :
    haveI : Nonempty U := ⟨⟨x, hx⟩⟩
    algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U x hx s) = X.germToFunctionField U s := by
  haveI : Nonempty U := ⟨⟨x, hx⟩⟩
  show (X.presheaf.stalkSpecializes _).hom (X.presheaf.germ U x hx s) = _
  rw [TopCat.Presheaf.germ_stalkSpecializes_apply]

theorem algebraMap_stalk_functionField_algebraMap_base {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] (f : X ⟶ Spec (.of k)) (x : X) (c : k) :
    algebraMap (X.presheaf.stalk x) X.functionField (@algebraMap k _ _ _ (stalkAlgebra f x) c) =
      @algebraMap k X.functionField _ _ (functionFieldAlgebra f) c := by
  have h := algebraMap_stalk_germ_eq_germToFunctionField (⊤ : X.Opens) x trivial (globalSectionsHom f c)
  exact h

variable {X Y : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y] (f : X ⟶ Spec (.of k)) (π1 : Y ⟶ X)

theorem isIso_of_isLocallyGeneratedByNonZeroDivisor_stalkMap_of_isIso_of_isLocallyGeneratedByNonZeroDivisor_restrict (S : X.Opens) (hS : IsIso (π1 ∣_ S)) (y : Y) (hy : π1 y ∈ S) :
    IsIso (π1.stalkMap y) := by
  have h1 : IsIso ((π1 ∣_ S).stalkMap ⟨y, hy⟩) := ((isIso_iff_isIso_stalkMap (π1 ∣_ S)).mp hS).2 _
  exact ((MorphismProperty.isomorphisms CommRingCat).arrow_mk_iso_iff
      (morphismRestrictStalkMap π1 S ⟨y, hy⟩)).mp h1

theorem algebraMap_functionField_stalkMap (e : X.functionField ≃+* Y.functionField)
    (he : ∀ (U : X.Opens) [Nonempty U] [Nonempty (π1 ⁻¹ᵁ U)] (s : Γ(X, U)),
        e (X.germToFunctionField U s) = Y.germToFunctionField (π1 ⁻¹ᵁ U) (π1.app U s)) (y : Y)
    (a : X.presheaf.stalk (π1 y)) :
    algebraMap (Y.presheaf.stalk y) Y.functionField ((π1.stalkMap y).hom a) =
      e (algebraMap (X.presheaf.stalk (π1 y)) X.functionField a) := by
  obtain ⟨U, hxU, s, rfl⟩ := X.presheaf.exists_germ_eq a
  haveI : Nonempty U := ⟨⟨π1 y, hxU⟩⟩
  haveI : Nonempty (π1 ⁻¹ᵁ U) := ⟨⟨y, hxU⟩⟩
  rw [Scheme.Hom.germ_stalkMap_apply, algebraMap_stalk_germ_eq_germToFunctionField U (π1 y) hxU]
  exact (algebraMap_stalk_germ_eq_germToFunctionField (π1 ⁻¹ᵁ U) y (show y ∈ π1 ⁻¹ᵁ U from hxU) _).trans (he U s).symm

theorem stalkMap_algebraMap_base (e : X.functionField ≃+* Y.functionField)
    (he : ∀ (U : X.Opens) [Nonempty U] [Nonempty (π1 ⁻¹ᵁ U)] (s : Γ(X, U)),
        e (X.germToFunctionField U s) = Y.germToFunctionField (π1 ⁻¹ᵁ U) (π1.app U s)) (y : Y) (c : k) :
    (π1.stalkMap y).hom (@algebraMap k _ _ _ (stalkAlgebra f (π1 y)) c) =
      @algebraMap k _ _ _ (stalkAlgebra (π1 ≫ f) y) c := by
  apply IsFractionRing.injective (Y.presheaf.stalk y) Y.functionField
  rw [algebraMap_functionField_stalkMap π1 e he y, algebraMap_stalk_functionField_algebraMap_base, algebraMap_stalk_functionField_algebraMap_base, functionFieldEquiv_algebraMap_of_germ_compat f π1 e he]

end StalkTransfer

section Glue

def RegularPointIsSmooth : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] (x : X), IsRegularLocalRing (X.presheaf.stalk x) → x ∈ f.smoothLocus

theorem hasReductionOver_of_resolution (hA : FoliationReductionAnyRank.{u}) (hRS : RegularPointIsSmooth.{u})
    (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsIntegral X]
    [IsProper f]
    (F : letI := functionFieldAlgebra f; Submodule X.functionField (Derivation k X.functionField X.functionField))
    (hF : letI := functionFieldAlgebra f; ∀ D ∈ F, ∀ E ∈ F, ⁅D, E⁆ ∈ F)
    (Z : Set X) (hZ : IsClosed Z) (hne : Z ≠ Set.univ)
    (hreg : ∀ x : X, x ∉ Z → IsRegularLocalRing (X.presheaf.stalk x))
    (hgood : ∀ (Y : Scheme.{u}) [AlgebraicGeometry.IsIntegral Y] (π1 : Y ⟶ X), Smooth (π1 ≫ f) → ∀ (S : X.Opens), IsIso (π1 ∣_ S) →
      ∀ (e : X.functionField ≃+* Y.functionField)
      (he : ∀ (U : X.Opens) [Nonempty U] [Nonempty (π1 ⁻¹ᵁ U)] (s : Γ(X, U)),
        e (X.germToFunctionField U s) = Y.germToFunctionField (π1 ⁻¹ᵁ U) (π1.app U s)),
      ∀ y : Y, π1 y ∉ Z → π1 y ∈ S →
        letI := functionFieldAlgebra f
        letI := functionFieldAlgebra (π1 ≫ f)
        IsFreeStronglyGoodStalk (π1 ≫ f) (foliationTransportRingEquiv e (functionFieldEquiv_algebraMap_of_germ_compat f π1 e he) F) y) :
    HasReductionOver f F Z hZ := by
  letI := functionFieldAlgebra f
  have hsm : ∀ x : X, x ∉ Z → x ∈ f.smoothLocus := fun x hx => hRS k X f x (hreg x hx)
  obtain ⟨Y, π1, hsmY, hprop, hiso, hdense⟩ := Hironaka.weakResolutionOfSingularitiesCharZero_holds k X f
  haveI := hprop
  haveI := hsmY
  let S := f.smoothLocus
  have hSne : (S : Set X).Nonempty := ⟨genericPoint X, f.genericPoint_mem_smoothLocus_of_perfectField⟩
  haveI : AlgebraicGeometry.IsReduced Y := Hironaka.isReduced_of_smooth' (π1 ≫ f) hsmY
  haveI : AlgebraicGeometry.IsIntegral Y := Foliation.Curves.GaloisCharts.isIntegral_of_isIso_restrict_of_dense π1 S hiso hSne hdense
  obtain ⟨e, he⟩ := Foliation.Curves.GaloisCharts.exists_functionFieldEquiv_germ_of_isIso_restrict π1 S hSne hiso
  letI iY := functionFieldAlgebra (π1 ≫ f)
  have hek := functionFieldEquiv_algebraMap_of_germ_compat f π1 e he
  let F' := foliationTransportRingEquiv e hek F
  have hF' : ∀ D ∈ F', ∀ E ∈ F', ⁅D, E⁆ ∈ F' := foliationTransportRingEquiv_lie_mem e hek F hF
  let Z' : Set Y := (⇑π1) ⁻¹' Z
  have hZ' : IsClosed Z' := hZ.preimage π1.continuous
  have hZ'ne : Z' ≠ Set.univ := by
    obtain ⟨x, hx⟩ : ∃ x, x ∉ Z := by
      by_contra h
      push Not at h
      exact hne (Set.eq_univ_of_forall h)
    obtain ⟨y, hy⟩ := Foliation.Curves.GaloisCharts.exists_preimage_of_mem_of_isIso_restrict π1 S hiso (hsm x hx)
    intro h
    have hyZ : y ∈ Z' := h ▸ Set.mem_univ y
    exact hx (hy ▸ hyZ)
  have hGG : ∀ y : Y, y ∉ Z' → IsFreeStronglyGoodStalk (π1 ≫ f) F' y := fun y hy =>
    hgood Y π1 hsmY S hiso e he y hy (hsm _ hy)
  obtain ⟨W, π', hprop', hiso', hdense', hch⟩ := hA k Y (π1 ≫ f) F' hF' Z' hZ' hZ'ne hGG
  haveI := hprop'
  let U : X.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
  have hUS : U ≤ S := fun x hx => hsm x hx
  have hle : π1 ⁻¹ᵁ U ≤ (⟨Z'ᶜ, hZ'.isOpen_compl⟩ : Y.Opens) := fun y hy => hy
  refine ⟨W, π' ≫ π1, inferInstance, ?_, ?_, ?_⟩
  · show IsIso ((π' ≫ π1) ∣_ U)
    rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' (isIso_restrict_of_le π' hle hiso') (isIso_restrict_of_le π1 hUS hiso)
  · refine hdense'.mono ?_
    intro w hw
    exact hw
  · obtain ⟨ι, hι, B, i1, i2, i3, G, i4, i5, i6, i7, ee, hee, hcov, hBc⟩ := hch
    refine ⟨ι, hι, B, i1, i2, i3, G, i4, i5, i6, i7, ee, hee, hcov, fun i => ?_⟩
    obtain ⟨hsm', hft, hφ, ιK, r, x, hgerm, hbd, hsnc, ha17, hbasis, hsg⟩ := hBc i
    refine ⟨hsm', hft, ?_⟩
    intro φ
    refine ⟨?_, ιK.comp e.toRingHom, r, x, ?_, ?_, hsnc, ha17, ?_, ?_⟩
    · simpa [φ, Category.assoc] using hφ
    · exact Foliation.Curves.GaloisCharts.functionField_germ_compat_comp π1 _ φ (by simp [φ, Category.assoc]) e he ιK hgerm
    · intro q
      have h1 := hbd q
      simpa [φ, Z', Category.assoc] using h1
    · letI := specFunctionFieldAlgebra (B i)
      letI := specFunctionFieldKAlgebra k (B i)
      rw [logFoliationOnChart_comp_ringEquiv e hek, ← finrank_foliationTransportRingEquiv e hek F]
      exact hbasis
    · letI := specFunctionFieldAlgebra (B i)
      letI := specFunctionFieldKAlgebra k (B i)
      intro p _
      rw [logFoliationOnChart_comp_ringEquiv e hek]
      exact hsg p

end Glue

section StalkTT

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y] (f : X ⟶ Spec (.of k)) (π1 : Y ⟶ X)

noncomputable def stalkEquivOfIsIsoRestrict (S : X.Opens) (hS : IsIso (π1 ∣_ S)) (y : Y) (hy : π1 y ∈ S) :
    X.presheaf.stalk (π1 y) ≃+* Y.presheaf.stalk y :=
  haveI := isIso_of_isLocallyGeneratedByNonZeroDivisor_stalkMap_of_isIso_of_isLocallyGeneratedByNonZeroDivisor_restrict π1 S hS y hy
  (asIso (π1.stalkMap y)).commRingCatIsoToRingEquiv

theorem stalkEquivOfIsIsoRestrict_apply (S : X.Opens) (hS : IsIso (π1 ∣_ S)) (y : Y) (hy : π1 y ∈ S) (a : X.presheaf.stalk (π1 y)) :
    stalkEquivOfIsIsoRestrict π1 S hS y hy a = (π1.stalkMap y).hom a := rfl

theorem stalkEquivOfIsIsoRestrict_algebraMap_base (S : X.Opens) (hS : IsIso (π1 ∣_ S)) (e : X.functionField ≃+* Y.functionField)
    (he : ∀ (U : X.Opens) [Nonempty U] [Nonempty (π1 ⁻¹ᵁ U)] (s : Γ(X, U)),
        e (X.germToFunctionField U s) = Y.germToFunctionField (π1 ⁻¹ᵁ U) (π1.app U s))
    (y : Y) (hy : π1 y ∈ S) (c : k) :
    stalkEquivOfIsIsoRestrict π1 S hS y hy (@algebraMap k _ _ _ (stalkAlgebra f (π1 y)) c) =
      @algebraMap k _ _ _ (stalkAlgebra (π1 ≫ f) y) c := by
  rw [stalkEquivOfIsIsoRestrict_apply]
  exact stalkMap_algebraMap_base f π1 e he y c

theorem foliationStalk_foliationTransport_of_isIso_of_isLocallyGeneratedByNonZeroDivisor_restrict
    (F : letI := functionFieldAlgebra f; Submodule X.functionField (Derivation k X.functionField X.functionField))
    (S : X.Opens) (hS : IsIso (π1 ∣_ S)) (e : X.functionField ≃+* Y.functionField)
    (he : ∀ (U : X.Opens) [Nonempty U] [Nonempty (π1 ⁻¹ᵁ U)] (s : Γ(X, U)),
        e (X.germToFunctionField U s) = Y.germToFunctionField (π1 ⁻¹ᵁ U) (π1.app U s))
    (y : Y) (hy : π1 y ∈ S) :
    letI := functionFieldAlgebra f
    letI := functionFieldAlgebra (π1 ≫ f)
    letI := stalkAlgebra f (π1 y)
    letI := stalkAlgebra (π1 ≫ f) y
    foliationStalk (π1 ≫ f) (foliationTransportRingEquiv e (functionFieldEquiv_algebraMap_of_germ_compat f π1 e he) F) y =
      foliationTransportRingEquiv (stalkEquivOfIsIsoRestrict π1 S hS y hy) (stalkEquivOfIsIsoRestrict_algebraMap_base f π1 S hS e he y hy) (foliationStalk f F (π1 y)) := by
  letI := functionFieldAlgebra f
  letI := functionFieldAlgebra (π1 ≫ f)
  letI := stalkAlgebra f (π1 y)
  letI := stalkAlgebra (π1 ≫ f) y
  have hφ : ∀ a, algebraMap (Y.presheaf.stalk y) Y.functionField (stalkEquivOfIsIsoRestrict π1 S hS y hy a) =
      e (algebraMap (X.presheaf.stalk (π1 y)) X.functionField a) := algebraMap_functionField_stalkMap π1 e he y
  ext θ'
  constructor
  · rintro ⟨D', ⟨D, hD, rfl⟩, hθ'⟩
    refine ⟨transportDerivation' (stalkEquivOfIsIsoRestrict π1 S hS y hy).symm (ringEquiv_symm_commutes_algebraMap _ (stalkEquivOfIsIsoRestrict_algebraMap_base f π1 S hS e he y hy)) θ',
      ⟨D, hD, fun a => ?_⟩, transportDerivation_transportDerivation_symm _ (stalkEquivOfIsIsoRestrict_algebraMap_base f π1 S hS e he y hy) θ'⟩
    apply e.injective
    have h1 : ∀ z, e (algebraMap (X.presheaf.stalk (π1 y)) X.functionField ((stalkEquivOfIsIsoRestrict π1 S hS y hy).symm z)) =
        algebraMap (Y.presheaf.stalk y) Y.functionField z := fun z => by
      rw [← hφ, RingEquiv.apply_symm_apply]
    rw [transportDerivation_apply' (stalkEquivOfIsIsoRestrict π1 S hS y hy).symm _ θ' a, RingEquiv.symm_symm, h1, hθ', hφ, Curves.GaloisCharts.transportDerivation_apply']
  · rintro ⟨θ, ⟨D, hD, hθ⟩, rfl⟩
    refine ⟨transportDerivation' e (functionFieldEquiv_algebraMap_of_germ_compat f π1 e he) D, ⟨D, hD, rfl⟩, fun b => ?_⟩
    have h2 : algebraMap (Y.presheaf.stalk y) Y.functionField b =
        e (algebraMap (X.presheaf.stalk (π1 y)) X.functionField ((stalkEquivOfIsIsoRestrict π1 S hS y hy).symm b)) := by
      rw [← hφ, RingEquiv.apply_symm_apply]
    rw [transportDerivation_apply' (stalkEquivOfIsIsoRestrict π1 S hS y hy) _ θ b, hφ, hθ, h2, Curves.GaloisCharts.transportDerivation_apply']

theorem isRegularPointOfFoliation_foliationTransport_of_isIso_of_isLocallyGeneratedByNonZeroDivisor_restrict
    (F : letI := functionFieldAlgebra f; Submodule X.functionField (Derivation k X.functionField X.functionField))
    (hsm : Smooth (π1 ≫ f)) (S : X.Opens) (hS : IsIso (π1 ∣_ S)) (e : X.functionField ≃+* Y.functionField)
    (he : ∀ (U : X.Opens) [Nonempty U] [Nonempty (π1 ⁻¹ᵁ U)] (s : Γ(X, U)),
        e (X.germToFunctionField U s) = Y.germToFunctionField (π1 ⁻¹ᵁ U) (π1.app U s))
    (y : Y) (hy : π1 y ∈ S) (h : IsRegularPointOfFoliation f F (π1 y)) :
    letI := functionFieldAlgebra f
    letI := functionFieldAlgebra (π1 ≫ f)
    IsRegularPointOfFoliation (π1 ≫ f) (foliationTransportRingEquiv e (functionFieldEquiv_algebraMap_of_germ_compat f π1 e he) F) y := by
  letI := functionFieldAlgebra f
  letI := functionFieldAlgebra (π1 ≫ f)
  refine ⟨Hironaka.isRegularLocalRing_stalk_of_smooth' (π1 ≫ f) hsm y, ?_⟩
  letI := stalkAlgebra f (π1 y)
  letI := stalkAlgebra (π1 ≫ f) y
  obtain ⟨_, C, hC⟩ := h
  refine ⟨foliationTransportRingEquiv (stalkEquivOfIsIsoRestrict π1 S hS y hy) (stalkEquivOfIsIsoRestrict_algebraMap_base f π1 S hS e he y hy) C, ?_⟩
  rw [foliationStalk_foliationTransport_of_isIso_of_isLocallyGeneratedByNonZeroDivisor_restrict f π1 F S hS e he y hy]
  exact isCompl_foliationTransportRingEquiv _ _ hC

end StalkTT

section HypFreeReg

def SingularLocusIsClosed : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsIntegral X]
    [LocallyOfFiniteType f]
    (F : letI := functionFieldAlgebra f; Submodule X.functionField (Derivation k X.functionField X.functionField)),
    IsClosed (singularLocus f F)

def RegularPointIsFreeStronglyGood : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsIntegral X]
    [LocallyOfFiniteType f]
    (F : letI := functionFieldAlgebra f; Submodule X.functionField (Derivation k X.functionField X.functionField))
    (x : X), IsRegularPointOfFoliation f F x → IsFreeStronglyGoodStalk f F x

theorem foliationReductionAnyRankSingularLocus_of_foliationReductionAnyRank (hA : FoliationReductionAnyRank.{u}) (hRS : RegularPointIsSmooth.{u}) (hCl : SingularLocusIsClosed.{u})
    (hGG : RegularPointIsFreeStronglyGood.{u}) : FoliationReductionAnyRankSingularLocus.{u} := by
  intro k _ _ _ X f _ _ F hF
  letI := functionFieldAlgebra f
  have hcl := hCl k X f F
  have hne : singularLocus f F ≠ Set.univ := fun h =>
    genericPoint_notMem_singularLocus f F (h ▸ Set.mem_univ _)
  refine ⟨hcl, hne, ?_⟩
  refine hasReductionOver_of_resolution hA hRS k X f F hF _ hcl hne (fun x hx => (not_not.mp hx).1) ?_
  intro Y _ π1 hsm S hS e he y hy hyS
  letI := functionFieldAlgebra (π1 ≫ f)
  haveI := hsm
  exact hGG k Y (π1 ≫ f) _ y (isRegularPointOfFoliation_foliationTransport_of_isIso_of_isLocallyGeneratedByNonZeroDivisor_restrict f π1 F hsm S hS e he y hyS (not_not.mp hy))

end HypFreeReg

section HypFree

open Foliation.AllRanks.Local.GoodLocus in

theorem ggStalk_foliationTransport_of_isIso_of_isLocallyGeneratedByNonZeroDivisor_restrict {k : Type u} [Field k] {X Y : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (f : X ⟶ Spec (.of k)) (π1 : Y ⟶ X)
    (F : letI := functionFieldAlgebra f; Submodule X.functionField (Derivation k X.functionField X.functionField))
    (S : X.Opens) (hS : IsIso (π1 ∣_ S)) (e : X.functionField ≃+* Y.functionField)
    (he : ∀ (U : X.Opens) [Nonempty U] [Nonempty (π1 ⁻¹ᵁ U)] (s : Γ(X, U)),
        e (X.germToFunctionField U s) = Y.germToFunctionField (π1 ⁻¹ᵁ U) (π1.app U s))
    (y : Y) (hy : π1 y ∈ S) (h : IsFreeStronglyGoodStalk f F (π1 y)) :
    letI := functionFieldAlgebra f
    letI := functionFieldAlgebra (π1 ≫ f)
    IsFreeStronglyGoodStalk (π1 ≫ f) (foliationTransportRingEquiv e (functionFieldEquiv_algebraMap_of_germ_compat f π1 e he) F) y := by
  letI := functionFieldAlgebra f
  letI := functionFieldAlgebra (π1 ≫ f)
  letI := stalkAlgebra f (π1 y)
  letI := stalkAlgebra (π1 ≫ f) y
  let φA : X.presheaf.stalk (π1 y) ≃ₐ[k] Y.presheaf.stalk y :=
    AlgEquiv.ofRingEquiv (f := stalkEquivOfIsIsoRestrict π1 S hS y hy) (stalkEquivOfIsIsoRestrict_algebraMap_base f π1 S hS e he y hy)
  have key : ∀ θ, Local.GoodLocus.conjDerivation φA θ = transportDerivation' (stalkEquivOfIsIsoRestrict π1 S hS y hy) (stalkEquivOfIsIsoRestrict_algebraMap_base f π1 S hS e he y hy) θ := by
    intro θ; ext b; rw [Local.GoodLocus.conjDerivation_apply, transportDerivation_apply']; rfl
  have hT := foliationStalk_foliationTransport_of_isIso_of_isLocallyGeneratedByNonZeroDivisor_restrict f π1 F S hS e he y hy
  have h1 : ∀ δ ∈ foliationStalk f F (π1 y), Local.GoodLocus.conjDerivation φA δ ∈ foliationStalk (π1 ≫ f) (foliationTransportRingEquiv e (functionFieldEquiv_algebraMap_of_germ_compat f π1 e he) F) y := by
    intro δ hδ
    rw [hT]
    exact ⟨δ, hδ, (key δ).symm⟩
  have h2 : ∀ δ' ∈ foliationStalk (π1 ≫ f) (foliationTransportRingEquiv e (functionFieldEquiv_algebraMap_of_germ_compat f π1 e he) F) y,
      Local.GoodLocus.conjDerivation φA.symm δ' ∈ foliationStalk f F (π1 y) := by
    intro δ' hδ'
    rw [hT] at hδ'
    obtain ⟨δ, hδ, rfl⟩ := hδ'
    have : Local.GoodLocus.conjDerivation φA.symm (transportDerivation' (stalkEquivOfIsIsoRestrict π1 S hS y hy) (stalkEquivOfIsIsoRestrict_algebraMap_base f π1 S hS e he y hy) δ) = δ := by
      ext a
      rw [Local.GoodLocus.conjDerivation_apply, transportDerivation_apply']
      simp [φA]
    rw [this]
    exact hδ
  obtain ⟨hfr, hfi, hsg⟩ := h
  exact ⟨(free_finite_of_conjDerivation φA h1 h2).1 hfr, (free_finite_of_conjDerivation φA h1 h2).2 hfi, isStronglyGood_of_conjDerivation φA h1 h2 hsg⟩

def BadLocusIsClosed : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsIntegral X]
    [LocallyOfFiniteType f]
    (F : letI := functionFieldAlgebra f; Submodule X.functionField (Derivation k X.functionField X.functionField)),
    (letI := functionFieldAlgebra f; ∀ D ∈ F, ∀ E ∈ F, ⁅D, E⁆ ∈ F) → IsClosed (badLocus f F)

def FunctionFieldDerivationsFinite : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsIntegral X]
    [LocallyOfFiniteType f],
    letI := functionFieldAlgebra f
    Module.Finite X.functionField (Derivation k X.functionField X.functionField)

theorem essFiniteType_functionField {k : Type u} [Field k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] :
    letI := functionFieldAlgebra f
    Algebra.EssFiniteType k X.functionField := by
  letI := functionFieldAlgebra f
  let η := genericPoint X
  have hft : (f.stalkMap η).hom.EssFiniteType := LocallyOfFiniteType.stalkMap f η
  let ψ : k →+* (Spec (.of k)).presheaf.stalk (f η) :=
    ((Spec (.of k)).presheaf.germ ⊤ (f η) trivial).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  have hψ : Function.Surjective ψ := by
    intro t
    obtain ⟨V, hV, s, rfl⟩ := (Spec (.of k)).presheaf.exists_germ_eq t
    have hVtop : V = ⊤ := by
      ext z
      simp only [TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
      have hz : z = f η := Subsingleton.elim (α := PrimeSpectrum k) z (f η)
      rw [hz]
      exact hV
    subst hVtop
    refine ⟨(Scheme.ΓSpecIso (.of k)).hom.hom s, ?_⟩
    simp [ψ]
  have hψft : ψ.EssFiniteType := (RingHom.FiniteType.of_surjective ψ hψ).essFiniteType
  have heq : algebraMap k X.functionField = (f.stalkMap η).hom.comp ψ := by
    ext c
    haveI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
    show (X.germToFunctionField ⊤).hom (f.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom c)) =
      (f.stalkMap η).hom (((Spec (.of k)).presheaf.germ ⊤ (f η) trivial).hom ((Scheme.ΓSpecIso (.of k)).inv.hom c))
    have h := Scheme.Hom.germ_stalkMap_apply f ⊤ η (show f η ∈ (⊤ : (Spec (.of k)).Opens) from trivial)
      ((Scheme.ΓSpecIso (.of k)).inv.hom c)
    refine Eq.trans ?_ h.symm
    rfl
  have := RingHom.EssFiniteType.comp hψft hft
  rw [← heq] at this
  exact this

theorem functionFieldDerivationsFinite : FunctionFieldDerivationsFinite.{u} := by
  intro k _ _ _ X f _ _
  letI := functionFieldAlgebra f
  haveI := essFiniteType_functionField f
  exact Module.Finite.equiv (KaehlerDifferential.linearMapEquivDerivation k X.functionField)

theorem foliationReductionAnyRankBadLocus_of_foliationReductionAnyRank (hA : FoliationReductionAnyRank.{u}) (hRS : RegularPointIsSmooth.{u}) (hCl : BadLocusIsClosed.{u})
    (hFD : FunctionFieldDerivationsFinite.{u}) : FoliationReductionAnyRankBadLocus.{u} := by
  intro k _ _ _ X f _ _ F hF
  letI := functionFieldAlgebra f
  have hcl := hCl k X f F hF
  have hne : badLocus f F ≠ Set.univ := by
    intro h
    have hg : genericPoint X ∈ badLocus f F := h ▸ Set.mem_univ _
    apply hg
    letI := stalkAlgebra f (genericPoint X)
    haveI : Module.Finite X.functionField (Derivation k X.functionField X.functionField) := hFD k X f
    refine ⟨(inferInstance : IsRegularLocalRing X.functionField), ?_, ?_, ?_⟩
    · exact (inferInstance : Module.Free X.functionField (foliationStalk f F (genericPoint X)))
    · exact (inferInstance : Module.Finite X.functionField (foliationStalk f F (genericPoint X)))
    · exact isStronglyGood_of_maximalIdeal_eq_bot (IsLocalRing.maximalIdeal_eq_bot (R := X.functionField)) _
  refine ⟨hcl, hne, ?_⟩
  refine hasReductionOver_of_resolution hA hRS k X f F hF _ hcl hne (fun x hx => (not_not.mp hx).1) ?_
  intro Y _ π1 hsm S hS e he y hy hyS
  exact ggStalk_foliationTransport_of_isIso_of_isLocallyGeneratedByNonZeroDivisor_restrict f π1 F S hS e he y hyS (not_not.mp hy).2

end HypFree

section Final

theorem foliationReductionAnyRankSingularLocus_of_gRho
    (hP4 : ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
      (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K), ListedStructures.ListedStructuresGlue K F X π)
    (hRS : RegularPointIsSmooth.{u}) (hCl : SingularLocusIsClosed.{u}) (hGG : RegularPointIsFreeStronglyGood.{u}) :
    FoliationReductionAnyRankSingularLocus.{u} :=
  foliationReductionAnyRankSingularLocus_of_foliationReductionAnyRank (foliationReductionAnyRank_of_gRho hP4) hRS hCl hGG

theorem foliationReductionAnyRankBadLocus_of_gRho
    (hP4 : ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
      (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K), ListedStructures.ListedStructuresGlue K F X π)
    (hRS : RegularPointIsSmooth.{u}) (hBC : BadLocusIsClosed.{u}) :
    FoliationReductionAnyRankBadLocus.{u} :=
  foliationReductionAnyRankBadLocus_of_foliationReductionAnyRank (foliationReductionAnyRank_of_gRho hP4) hRS hBC functionFieldDerivationsFinite

end Final

end Foliation.AllRanks.Global.Assembly
