import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.StatementMixed
import LargeCharacteristic.Excellent.StageChain
import LargeCharacteristic.CharZero.Excellent
import LargeCharacteristic.Mixed.ExcellentFiniteType

noncomputable section

universe u

open scoped Classical

open AlgebraicGeometry CategoryTheory Topology IsLocalRing

namespace LargeCharacteristic.Mixed

variable {X : Scheme.{u}}

def boundaryGoodAt (U₀ : X.Opens) {m : ℕ} (H : Fin m → X.IdealSheafData) (x : X) : Prop :=
  IsRegularLocalRing (X.presheaf.stalk x) ∧
    (∃ z : Fin m → X.presheaf.stalk x,
      (∀ j, x ∈ (H j).support → ∀ (V : X.affineOpens) (hxV : x ∈ V.1),
        Ideal.map (X.presheaf.germ V.1 x hxV).hom ((H j).ideal V) = Ideal.span {z j}) ∧
      ∀ a : Fin m → X.presheaf.stalk x,
        (∑ j ∈ Finset.univ.filter (fun j => x ∈ (H j).support), a j * z j) ∈
          maximalIdeal (X.presheaf.stalk x) ^ 2 →
        ∀ j, x ∈ (H j).support → a j ∈ maximalIdeal (X.presheaf.stalk x)) ∧
    ∀ y : X, y ⤳ x → (y ∈ U₀ ↔ ∀ j, y ∉ (H j).support)

section GenericFibreQgf

open CategoryTheory.Limits

open scoped TensorProduct

private abbrev genericFibre_qgf_posZ : Submonoid (ULift.{u} ℤ) :=
  Submonoid.map (Nat.castRingHom (ULift.{u} ℤ)) (nonZeroDivisors ℕ)

private def genericFibre_qgf_zq : CommRingCat.of (ULift.{u} ℤ) ⟶ CommRingCat.of (ULift.{u} ℚ) :=
  CommRingCat.ofHom (@algebraMap (ULift.{u} ℤ) (ULift.{u} ℚ) _ _ (ULift.algebra' ℤ (ULift.{u} ℚ)))

private theorem genericFibre_qgf_zq_apply (x : ULift.{u} ℤ) :
    genericFibre_qgf_zq.hom x = ULift.up (x.down : ℚ) := rfl

private theorem genericFibre_qgf_isLocalization :
    letI := ULift.algebra' ℤ (ULift.{u} ℚ)
    IsLocalization genericFibre_qgf_posZ.{u} (ULift.{u} ℚ) := by
  let _ := ULift.algebra' ℤ (ULift.{u} ℚ)
  refine (isLocalization_iff_isLocalizationMap _ _).2 ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, hn, rfl⟩
    have hn0 : n ≠ 0 := nonZeroDivisors.ne_zero hn
    rw [isUnit_iff_ne_zero]
    intro h
    have h' := congrArg ULift.down h
    change ((((n : ℕ) : ULift.{u} ℤ).down : ℤ) : ℚ) = 0 at h'
    simp only [ULift.down_natCast, Int.cast_natCast, Nat.cast_eq_zero] at h'
    exact hn0 h'
  · intro z
    refine ⟨⟨ULift.up z.down.num, ⟨((z.down.den : ℕ) : ULift.{u} ℤ), z.down.den,
      mem_nonZeroDivisors_of_ne_zero z.down.den_nz, rfl⟩⟩, ?_⟩
    apply ULift.ext
    change z.down * ((((z.down.den : ℕ) : ULift.{u} ℤ).down : ℤ) : ℚ) = ((z.down.num : ℤ) : ℚ)
    simp only [ULift.down_natCast, Int.cast_natCast]
    exact Rat.mul_den_eq_num z.down
  · intro x y h
    refine ⟨1, ?_⟩
    have h' := congrArg ULift.down h
    change ((x.down : ℤ) : ℚ) = ((y.down : ℤ) : ℚ) at h'
    rw [Int.cast_inj] at h'
    rw [ULift.ext h']

private def genericFibre_qgf_q :
    Spec (CommRingCat.of (ULift.{u} ℚ)) ⟶ Spec (CommRingCat.of (ULift.{u} ℤ)) :=
  Spec.map genericFibre_qgf_zq

private instance genericFibre_qgf_q_preimm : IsPreimmersion genericFibre_qgf_q.{u} := by
  let _ := ULift.algebra' ℤ (ULift.{u} ℚ)
  have := genericFibre_qgf_isLocalization.{u}
  exact IsPreimmersion.of_isLocalization (R := ULift.{u} ℤ) (S := ULift.{u} ℚ)
    genericFibre_qgf_posZ

private instance genericFibre_qgf_q_flat : Flat genericFibre_qgf_q.{u} := by
  refine (HasRingHomProperty.Spec_iff (P := @Flat)).2 ?_
  let _ := ULift.algebra' ℤ (ULift.{u} ℚ)
  have := genericFibre_qgf_isLocalization.{u}
  exact IsLocalization.flat (R := ULift.{u} ℤ) (ULift.{u} ℚ) genericFibre_qgf_posZ.{u}

private def genericFibre_qgf_toZ (X : Scheme.{u}) : X ⟶ Spec (CommRingCat.of (ULift.{u} ℤ)) :=
  specULiftZIsTerminal.from X

private abbrev genericFibre_qgf_XQ (X : Scheme.{u}) : Scheme.{u} :=
  pullback (genericFibre_qgf_toZ X) genericFibre_qgf_q

private abbrev genericFibre_qgf_ι (X : Scheme.{u}) : genericFibre_qgf_XQ X ⟶ X :=
  pullback.fst (genericFibre_qgf_toZ X) genericFibre_qgf_q

set_option backward.isDefEq.respectTransparency.types false in
private instance genericFibre_qgf_ι_affine : IsAffineHom (genericFibre_qgf_ι X) :=
  MorphismProperty.pullback_fst _ _ inferInstance

private theorem genericFibre_qgf_isIso_stalk (y : genericFibre_qgf_XQ X) :
    IsIso ((genericFibre_qgf_ι X).stalkMap y) := by
  set ι := genericFibre_qgf_ι X
  have hsurj : Function.Surjective (ι.stalkMap y) := ι.stalkMap_surjective y
  have hflat := Flat.stalkMap ι y
  let _ := (ι.stalkMap y).hom.toAlgebra
  have : Module.Flat (X.presheaf.stalk (ι.base y)) ((genericFibre_qgf_XQ X).presheaf.stalk y) := hflat
  have : IsLocalHom (algebraMap (X.presheaf.stalk (ι.base y))
      ((genericFibre_qgf_XQ X).presheaf.stalk y)) :=
    inferInstanceAs (IsLocalHom (ι.stalkMap y).hom)
  have := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := X.presheaf.stalk (ι.base y))
    (B := (genericFibre_qgf_XQ X).presheaf.stalk y)
  have hinj : Function.Injective (ι.stalkMap y).hom := FaithfulSMul.algebraMap_injective _ _
  exact (ConcreteCategory.isIso_iff_bijective _).2 ⟨hinj, hsurj⟩

private theorem genericFibre_qgf_rat :
    RationalsInGlobalSections (genericFibre_qgf_XQ X) := by
  intro n hn
  have : CharZero (ULift.{u} ℚ) := CharP.charP_to_charZero _
  have h1 : IsUnit (n : ULift.{u} ℚ) := isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 hn)
  have h2 : IsUnit (n : Γ(Spec (CommRingCat.of (ULift.{u} ℚ)), ⊤)) := by
    have := h1.map (Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℚ))).inv.hom
    rwa [map_natCast] at this
  have := h2.map (pullback.snd (genericFibre_qgf_toZ X) genericFibre_qgf_q).appTop.hom
  rwa [map_natCast] at this

private theorem genericFibre_qgf_univ (T : Scheme.{u}) (g : T ⟶ X)
    (hT : RationalsInGlobalSections T) :
    ∃! h : T ⟶ genericFibre_qgf_XQ X,
      h ≫ pullback.fst _ _ = g := by
  obtain ⟨φ⟩ := CharZero.exists_toSpecRationals T hT
  refine ⟨pullback.lift g φ (specULiftZIsTerminal.hom_ext _ _), pullback.lift_fst _ _ _, ?_⟩
  intro h' hh'
  apply pullback.hom_ext
  · rw [hh', pullback.lift_fst]
  · apply (cancel_mono genericFibre_qgf_q).1
    exact specULiftZIsTerminal.hom_ext _ _

private theorem genericFibre_qgf_range (x : X) :
    x ∈ Set.range (genericFibre_qgf_ι X).base ↔
      ringChar (X.residueField x) = 0 := by
  set ι := genericFibre_qgf_ι X
  constructor
  · rintro ⟨y, rfl⟩
    by_contra hne
    have hp0 : ((ringChar (X.residueField (ι.base y)) : ℕ) : X.residueField (ι.base y)) = 0 :=
      ringChar.Nat.cast_ringChar
    have hunitQ : IsUnit ((ringChar (X.residueField (ι.base y)) : ℕ) :
        (genericFibre_qgf_XQ X).presheaf.stalk y) := by
      have := (genericFibre_qgf_rat _ hne).map
        ((genericFibre_qgf_XQ X).presheaf.germ ⊤ y trivial).hom
      rwa [map_natCast] at this
    have hunitX : IsUnit ((ringChar (X.residueField (ι.base y)) : ℕ) :
        X.presheaf.stalk (ι.base y)) := by
      have h' : IsUnit ((ι.stalkMap y).hom
          ((ringChar (X.residueField (ι.base y)) : ℕ) : X.presheaf.stalk (ι.base y))) := by
        rwa [map_natCast]
      exact isUnit_of_map_unit _ _ h'
    have := hunitX.map (X.residue (ι.base y)).hom
    rw [map_natCast, hp0] at this
    exact not_isUnit_zero this
  · intro h0
    have : CharP (X.residueField x) 0 := h0 ▸ ringChar.charP (X.residueField x)
    have : CharZero (X.residueField x) := CharP.charP_to_charZero _
    have hT : RationalsInGlobalSections (Spec (X.residueField x)) := by
      intro n hn
      have h1 : IsUnit (n : X.residueField x) := isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 hn)
      have := h1.map (Scheme.ΓSpecIso (X.residueField x)).inv.hom
      rwa [map_natCast] at this
    obtain ⟨h, hh, -⟩ := genericFibre_qgf_univ _ (X.fromSpecResidueField x) hT
    refine ⟨h.base (show Spec (X.residueField x) from IsLocalRing.closedPoint (X.residueField x)), ?_⟩
    show (h ≫ genericFibre_qgf_ι X).base _ = x
    rw [hh]
    exact Scheme.fromSpecResidueField_apply _ _

private theorem genericFibre_qgf_reduced [IsReduced X] :
    IsReduced (genericFibre_qgf_XQ X) := by
  set ι := genericFibre_qgf_ι X
  have : ∀ y : (genericFibre_qgf_XQ X),
      _root_.IsReduced ((genericFibre_qgf_XQ X).presheaf.stalk y) := by
    intro y
    have := genericFibre_qgf_isIso_stalk y
    exact isReduced_of_injective (inv (ι.stalkMap y)).hom
      (ConcreteCategory.bijective_of_isIso (inv (ι.stalkMap y))).1
  exact isReduced_of_isReduced_stalk _

private theorem genericFibre_qgf_compact [CompactSpace X] :
    CompactSpace (genericFibre_qgf_XQ X) := by
  have hX : QuasiCompact (terminal.from X) := (compactSpace_iff_quasiCompact X).1 inferInstance
  rw [compactSpace_iff_quasiCompact,
    show terminal.from (genericFibre_qgf_XQ X) =
      genericFibre_qgf_ι X ≫ terminal.from X from
      terminal.hom_ext _ _]
  infer_instance

private theorem genericFibre_qgf_dim {d : ℕ} (hd : topologicalKrullDim X ≤ (d : WithBot ℕ∞)) :
    topologicalKrullDim (genericFibre_qgf_XQ X) ≤
      (d : WithBot ℕ∞) :=
  ((genericFibre_qgf_ι X).isEmbedding.isInducing.topologicalKrullDim_le).trans hd

set_option maxHeartbeats 1000000 in
private theorem genericFibre_qgf_loc (V : X.affineOpens) :
    IsAffineOpen (genericFibre_qgf_ι X ⁻¹ᵁ V.1) ∧
      (letI := ((genericFibre_qgf_ι X).app V.1).hom.toAlgebra
       IsLocalization (Submonoid.map (Nat.castRingHom Γ(X, V.1)) (nonZeroDivisors ℕ))
         Γ(genericFibre_qgf_XQ X, genericFibre_qgf_ι X ⁻¹ᵁ V.1)) := by
  set ι := genericFibre_qgf_ι X with hι
  have hV' : IsAffineOpen (ι ⁻¹ᵁ V.1) := V.2.preimage ι
  refine ⟨hV', ?_⟩
  letI : Algebra (ULift.{u} ℤ) Γ(X, V.1) := ULift.algebra' ℤ Γ(X, V.1)
  letI : Algebra (ULift.{u} ℤ) (ULift.{u} ℚ) := ULift.algebra' ℤ (ULift.{u} ℚ)
  have hQloc : IsLocalization genericFibre_qgf_posZ.{u} (ULift.{u} ℚ) :=
    genericFibre_qgf_isLocalization
  have : IsOpenImmersion hV'.fromSpec := hV'.isOpenImmersion_fromSpec
  have : IsOpenImmersion V.2.fromSpec := V.2.isOpenImmersion_fromSpec
  have S1 : IsPullback (Spec.map (ι.appLE V.1 (ι ⁻¹ᵁ V.1) le_rfl)) hV'.fromSpec V.2.fromSpec ι :=
    IsOpenImmersion.isPullback _ _ _ _ (IsAffineOpen.SpecMap_appLE_fromSpec ι V.2 hV' le_rfl).symm
      (by rw [V.2.opensRange_fromSpec, hV'.opensRange_fromSpec])
  have P0 : IsPullback ι (pullback.snd (genericFibre_qgf_toZ X) genericFibre_qgf_q)
      (genericFibre_qgf_toZ X) genericFibre_qgf_q := IsPullback.of_hasPullback _ _
  have S2 := S1.paste_vert P0
  have hR : V.2.fromSpec ≫ genericFibre_qgf_toZ X =
      Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) Γ(X, V.1))) :=
    specULiftZIsTerminal.hom_ext _ _
  rw [hR] at S2
  have T : IsPullback
      (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
        Γ(X, V.1) →+* Γ(X, V.1) ⊗[ULift.{u} ℤ] ULift.{u} ℚ)))
      (Spec.map (CommRingCat.ofHom (R := ULift.{u} ℚ) (S := Γ(X, V.1) ⊗[ULift.{u} ℤ] ULift.{u} ℚ)
        (AlgHom.toRingHom Algebra.TensorProduct.includeRight)))
      (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) Γ(X, V.1))))
      genericFibre_qgf_q.{u} :=
    IsPullback.of_iso_pullback
      ⟨by
        rw [← pullbackSpecIso_inv_fst_assoc, pullback.condition, ← Category.assoc,
          pullbackSpecIso_inv_snd]
        rfl⟩
      (pullbackSpecIso (ULift.{u} ℤ) Γ(X, V.1) (ULift.{u} ℚ)).symm
      (pullbackSpecIso_inv_fst _ _ _) (pullbackSpecIso_inv_snd _ _ _)
  let e := S2.isoIsPullback _ _ T
  have he : e.hom ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
      Γ(X, V.1) →+* Γ(X, V.1) ⊗[ULift.{u} ℤ] ULift.{u} ℚ)) =
      Spec.map (ι.appLE V.1 (ι ⁻¹ᵁ V.1) le_rfl) := IsPullback.isoIsPullback_hom_fst _ _ S2 T
  let ψ := Spec.preimage e.hom
  let ψ' := Spec.preimage e.inv
  have hψ : Spec.map ψ = e.hom := Spec.map_preimage _
  have hψ' : Spec.map ψ' = e.inv := Spec.map_preimage _
  have hcomp : CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
      Γ(X, V.1) →+* Γ(X, V.1) ⊗[ULift.{u} ℤ] ULift.{u} ℚ) ≫ ψ =
      ι.appLE V.1 (ι ⁻¹ᵁ V.1) le_rfl := by
    apply Spec.map_injective
    rw [Spec.map_comp, hψ, he]
  have h1 : ψ ≫ ψ' = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, hψ, hψ', Iso.inv_hom_id, Spec.map_id]
  have h2 : ψ' ≫ ψ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, hψ, hψ', Iso.hom_inv_id, Spec.map_id]
  let eI : CommRingCat.of (Γ(X, V.1) ⊗[ULift.{u} ℤ] ULift.{u} ℚ) ≅
      Γ(genericFibre_qgf_XQ X, ι ⁻¹ᵁ V.1) := ⟨ψ, ψ', h1, h2⟩
  let Er : (Γ(X, V.1) ⊗[ULift.{u} ℤ] ULift.{u} ℚ) ≃+* Γ(genericFibre_qgf_XQ X, ι ⁻¹ᵁ V.1) :=
    eI.commRingCatIsoToRingEquiv
  let _ : Algebra Γ(X, V.1) Γ(genericFibre_qgf_XQ X, ι ⁻¹ᵁ V.1) := (ι.app V.1).hom.toAlgebra
  let E : (Γ(X, V.1) ⊗[ULift.{u} ℤ] ULift.{u} ℚ) ≃ₐ[Γ(X, V.1)]
      Γ(genericFibre_qgf_XQ X, ι ⁻¹ᵁ V.1) := AlgEquiv.ofRingEquiv (f := Er) (fun x => by
    change ψ.hom (x ⊗ₜ 1) = (ι.app V.1).hom x
    rw [Scheme.Hom.app_eq_appLE, ← hcomp]
    rfl)
  have hloc2 := IsLocalization.isLocalization_of_algEquiv
    (Algebra.algebraMapSubmonoid Γ(X, V.1) genericFibre_qgf_posZ.{u}) E
  have hM : Algebra.algebraMapSubmonoid Γ(X, V.1) genericFibre_qgf_posZ.{u} =
      Submonoid.map (Nat.castRingHom Γ(X, V.1)) (nonZeroDivisors ℕ) := by
    ext y
    simp only [Algebra.algebraMapSubmonoid, Submonoid.mem_map]
    constructor
    · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
      exact ⟨n, hn, by simp⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨_, ⟨n, hn, rfl⟩, by simp⟩
  rw [← hM]
  exact hloc2

end GenericFibreQgf

theorem genericFibre_exists {d : ℕ} (hX : ExcellentHypotheses d X) :
    ∃ (XQ : Scheme.{u}) (ι : XQ ⟶ X), RationalsInGlobalSections XQ ∧ ExcellentHypotheses d XQ ∧
      Function.Injective ι.base ∧
      (∀ x : X, x ∈ Set.range ι.base ↔ ringChar (X.residueField x) = 0) ∧
      (∀ y : XQ, IsIso (ι.stalkMap y)) ∧
      (∀ (T : Scheme.{u}) (g : T ⟶ X), RationalsInGlobalSections T → ∃! h : T ⟶ XQ, h ≫ ι = g) ∧
      ∀ V : X.affineOpens, IsAffineOpen (ι ⁻¹ᵁ V.1) ∧
        (letI := (ι.app V.1).hom.toAlgebra
         IsLocalization (Submonoid.map (Nat.castRingHom Γ(X, V.1)) (nonZeroDivisors ℕ))
           Γ(XQ, ι ⁻¹ᵁ V.1)) := by
  have : CompactSpace X := hX.1
  have : IsReduced X := hX.2.1
  refine ⟨genericFibre_qgf_XQ X, genericFibre_qgf_ι X, genericFibre_qgf_rat,
    ⟨genericFibre_qgf_compact, genericFibre_qgf_reduced, ?_, genericFibre_qgf_dim hX.2.2.2⟩,
    (genericFibre_qgf_ι X).isEmbedding.injective, genericFibre_qgf_range,
    genericFibre_qgf_isIso_stalk, genericFibre_qgf_univ, genericFibre_qgf_loc⟩
  intro y
  obtain ⟨V, hyV, hV⟩ := hX.2.2.1 ((genericFibre_qgf_ι X).base y)
  obtain ⟨hV', hl⟩ := genericFibre_qgf_loc V
  refine ⟨⟨_, hV'⟩, hyV, ?_⟩
  letI := ((genericFibre_qgf_ι X).app V.1).hom.toAlgebra
  have := hl
  exact Excellent.isExcellentRing_localization
    (Submonoid.map (Nat.castRingHom Γ(X, V.1)) (nonZeroDivisors ℕ)) _ hV

private theorem genericFibre_qgf_closure_mem {x : X} (hgen : ∀ x' : X, x' ⤳ x → x' = x) :
    closure {x} ∈ irreducibleComponents X := by
  obtain ⟨Z, hZ, hxZ⟩ :=
    exists_mem_irreducibleComponents_subset_of_isIrreducible _ (isIrreducible_singleton (x := x)).closure
  have hZc := isClosed_of_mem_irreducibleComponents Z hZ
  obtain ⟨z, hz⟩ := QuasiSober.sober hZ.1 hZc
  have hz' : closure {z} = Z := hz
  have hzx : z ⤳ x := by
    rw [specializes_iff_mem_closure, hz']
    exact hxZ (subset_closure rfl)
  rw [← hgen z hzx, hz']
  exact hZ

private theorem genericFibre_qgf_not_mem_support (hred : IsReduced X) (I : X.IdealSheafData)
    (hI : IsNonzeroAtGenericPoints I) (x : X) (hgen : ∀ x' : X, x' ⤳ x → x' = x) :
    x ∉ I.support := by
  have hcomp := genericFibre_qgf_closure_mem hgen
  obtain ⟨V, hxV, hne⟩ := hI x hcomp
  have hfield : IsField (X.presheaf.stalk x) := by
    have := hred
    exact isField_stalk_of_closure_mem_irreducibleComponents X x hcomp
  obtain ⟨f, hf, hf0⟩ : ∃ f ∈ I.ideal V, (X.presheaf.germ V x hxV).hom f ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hne
    rw [Ideal.map_eq_bot_iff_le_ker]
    intro f hf
    exact hcon f hf
  have hunit : IsUnit ((X.presheaf.germ V x hxV).hom f) := by
    let := hfield.toField
    exact isUnit_iff_ne_zero.2 hf0
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hxV]
  intro hzero
  rw [Scheme.mem_zeroLocus_iff] at hzero
  exact hzero f hf ((Scheme.mem_basicOpen X f x hxV).2 hunit)

private theorem genericFibre_qgf_generic {XQ : Scheme.{u}} (ι : XQ ⟶ X)
    (hstalk : ∀ y : XQ, IsIso (ι.stalkMap y)) (y : XQ) (hgen : ∀ y' : XQ, y' ⤳ y → y' = y) :
    ∀ x : X, x ⤳ ι.base y → x = ι.base y := by
  intro x hx
  have hx' : x ∈ Set.range (X.fromSpecStalk (ι.base y)) := by
    rw [Scheme.range_fromSpecStalk]
    exact hx
  obtain ⟨p, rfl⟩ := hx'
  have := hstalk y
  have heq : X.fromSpecStalk (ι.base y) =
      inv (Spec.map (ι.stalkMap y)) ≫ XQ.fromSpecStalk y ≫ ι := by
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk ι, IsIso.inv_hom_id_assoc]
  have hq : XQ.fromSpecStalk y ((inv (Spec.map (ι.stalkMap y))).base p) ⤳ y := by
    have hm : XQ.fromSpecStalk y ((inv (Spec.map (ι.stalkMap y))).base p) ∈
        Set.range (XQ.fromSpecStalk y) := ⟨_, rfl⟩
    rwa [Scheme.range_fromSpecStalk] at hm
  rw [heq]
  exact congrArg ι.base (hgen _ hq)

theorem genericFibre_stageHypotheses {d : ℕ} (hX : ExcellentHypotheses d X) (I : X.IdealSheafData)
    (hI : IsNonzeroAtGenericPoints I) (U : X.Opens)
    (hU : ∀ x, x ∈ U ↔ IsRegularLocalRing (X.presheaf.stalk x) ∧ x ∉ I.support)
    {XQ : Scheme.{u}} (ι : XQ ⟶ X) (hinj : Function.Injective ι.base)
    (hrange : ∀ x : X, x ∈ Set.range ι.base ↔ ringChar (X.residueField x) = 0)
    (hstalk : ∀ y : XQ, IsIso (ι.stalkMap y)) :
    StageHypotheses ((ι ⁻¹ᵁ U : XQ.Opens) : Set XQ) (inverseImageIdeal I ι) := by
  have hsupp : ∀ y : XQ, y ∈ (inverseImageIdeal I ι).support ↔ ι.base y ∈ I.support := by
    intro y
    rw [inverseImageIdeal, Scheme.IdealSheafData.support_comap]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    have hreg : IsRegularLocalRing (X.presheaf.stalk (ι.base y)) := ((hU (ι.base y)).1 hy).1
    have := hstalk y
    exact IsRegularLocalRing.of_ringEquiv (asIso (ι.stalkMap y)).commRingCatIsoToRingEquiv
  · intro y hy
    rw [hsupp]
    exact ((hU (ι.base y)).1 hy).2
  · intro y hy y' hy'
    exact (hy'.map ι.continuous).mem_open U.isOpen hy
  · intro y hgen
    rw [hsupp]
    exact genericFibre_qgf_not_mem_support hX.2.1 I hI _ (genericFibre_qgf_generic ι hstalk y hgen)

theorem genericFibre_exists_contraction {XQ : Scheme.{u}} (ι : XQ ⟶ X)
    (hloc : ∀ V : X.affineOpens, IsAffineOpen (ι ⁻¹ᵁ V.1) ∧
      (letI := (ι.app V.1).hom.toAlgebra
       IsLocalization (Submonoid.map (Nat.castRingHom Γ(X, V.1)) (nonZeroDivisors ℕ))
         Γ(XQ, ι ⁻¹ᵁ V.1)))
    (U : X.Opens) (JQ : XQ.IdealSheafData)
    (hJQ : (JQ.support : Set XQ) ⊆ ((ι ⁻¹ᵁ U : XQ.Opens) : Set XQ)ᶜ) :
    ∃ J₁ : X.IdealSheafData, inverseImageIdeal J₁ ι = JQ ∧
      (J₁.support : Set X) ⊆ (U : Set X)ᶜ := by
  haveI : IsAffineHom ι := ⟨fun V hV => (hloc ⟨V, hV⟩).1⟩
  refine ⟨(JQ.subschemeι ≫ ι).ker, ?_, ?_⟩
  · have hker : ∀ V : X.affineOpens, (JQ.subschemeι ≫ ι).ker.ideal V =
        (JQ.ideal ⟨ι ⁻¹ᵁ V.1, (hloc V).1⟩).comap (ι.app V.1).hom := by
      intro V
      rw [Scheme.Hom.ker_apply]
      ext r
      rw [RingHom.mem_ker, Ideal.mem_comap,
        ← Scheme.IdealSheafData.ker_subschemeι_app JQ ⟨ι ⁻¹ᵁ V.1, (hloc V).1⟩, RingHom.mem_ker]
      exact Iff.rfl
    refine Scheme.IdealSheafData.ext_of_iSup_eq_top
      (fun V : X.affineOpens => (⟨ι ⁻¹ᵁ V.1, (hloc V).1⟩ : XQ.affineOpens)) ?_ ?_
    · refine eq_top_iff.2 fun y _ => ?_
      obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (ι.base y)) isOpen_univ
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨V, hV⟩, hyV⟩
    · intro V
      rw [inverseImageIdeal_ideal _ ι V ⟨ι ⁻¹ᵁ V.1, (hloc V).1⟩ le_rfl, hker,
        ← Scheme.Hom.app_eq_appLE]
      let := (ι.app V.1).hom.toAlgebra
      have := (hloc V).2
      exact IsLocalization.map_under
        (Submonoid.map (Nat.castRingHom Γ(X, V.1)) (nonZeroDivisors ℕ)) Γ(XQ, ι ⁻¹ᵁ V.1) _
  · rw [Scheme.Hom.support_ker]
    refine closure_minimal ?_ U.isOpen.isClosed_compl
    rintro _ ⟨z, rfl⟩
    have hz : JQ.subschemeι.base z ∈ (JQ.support : Set XQ) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨z, rfl⟩
    exact hJQ hz

private theorem genericFibre_qgf_witness_span_eq_top {R : Type*} [CommRing R] {A B : Ideal R}
    {f : R} (hAB : A * B = Ideal.span {f}) (hf : f ∈ nonZeroDivisors R) :
    Ideal.span {c | ∃ a ∈ A, ∃ b ∈ B, a * b = f * c} = ⊤ := by
  set Φ := Ideal.span {c | ∃ a ∈ A, ∃ b ∈ B, a * b = f * c}
  have hle : A * B ≤ Ideal.span {f} * Φ := by
    refine Ideal.mul_le.2 fun a ha b hb => ?_
    have hab : a * b ∈ Ideal.span {f} := hAB ▸ Ideal.mul_mem_mul ha hb
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hab
    have hc' : a * b = f * c := by rw [← hc, mul_comm]
    rw [hc']
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self f)
      (Ideal.subset_span ⟨a, ha, b, hb, hc'⟩)
  have hf' : f ∈ Ideal.span {f} * Φ := hle (hAB ▸ Ideal.mem_span_singleton_self f)
  obtain ⟨c, hc, hfc⟩ := Ideal.mem_span_singleton_mul.1 hf'
  have h1 : c = 1 := by
    have h0 : (c - 1) * f = 0 := by rw [sub_mul, one_mul, mul_comm, hfc, sub_self]
    exact sub_eq_zero.1 ((mem_nonZeroDivisors_iff_right.1 hf) _ h0)
  rw [h1] at hc
  exact (Ideal.eq_top_iff_one _).2 hc

private theorem genericFibre_qgf_map_eq_span {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {A B : Ideal R} {f a b c : R} (hAB : A * B = Ideal.span {f})
    (hf : f ∈ nonZeroDivisors R) (ha : a ∈ A) (hb : b ∈ B) (habc : a * b = f * c)
    [IsLocalization.Away c S] :
    A.map (algebraMap R S) = Ideal.span {algebraMap R S a} ∧
      algebraMap R S a ∈ nonZeroDivisors S := by
  have hcu : IsUnit (algebraMap R S c) := IsLocalization.Away.algebraMap_isUnit c
  have hcancel : ∀ x y : R, f * x = f * y → x = y := by
    intro x y hxy
    have h0 : (x - y) * f = 0 := by rw [sub_mul, mul_comm x, mul_comm y, hxy, sub_self]
    exact sub_eq_zero.1 ((mem_nonZeroDivisors_iff_right.1 hf) _ h0)
  constructor
  · apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      have hxb : x * b ∈ Ideal.span {f} := hAB ▸ Ideal.mul_mem_mul hx hb
      obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 hxb
      have key : x * c = a * e := by
        apply hcancel
        calc f * (x * c) = x * (a * b) := by rw [habc]; ring
          _ = a * (x * b) := by ring
          _ = f * (a * e) := by rw [← he]; ring
      rw [Ideal.mem_comap, Ideal.mem_span_singleton']
      refine ⟨algebraMap R S e * ↑hcu.unit⁻¹, ?_⟩
      have hk := congrArg (algebraMap R S) key
      rw [map_mul, map_mul] at hk
      calc algebraMap R S e * ↑hcu.unit⁻¹ * algebraMap R S a
          = (algebraMap R S a * algebraMap R S e) * ↑hcu.unit⁻¹ := by ring
        _ = (algebraMap R S x * algebraMap R S c) * ↑hcu.unit⁻¹ := by rw [hk]
        _ = algebraMap R S x := by
          rw [mul_assoc, IsUnit.mul_val_inv, mul_one]
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_map_of_mem _ ha
  · rw [mem_nonZeroDivisors_iff_right]
    intro y hy
    obtain ⟨⟨z, s⟩, hzs⟩ := IsLocalization.surj (Submonoid.powers c) y
    have hza : algebraMap R S (z * a) = 0 := by
      rw [map_mul, ← hzs]
      calc y * algebraMap R S s * algebraMap R S a
          = (y * algebraMap R S a) * algebraMap R S s := by ring
        _ = 0 := by rw [hy, zero_mul]
    obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers c) S _).1 hza
    have hmzc : (m : R) * z * c = 0 := by
      apply hcancel
      rw [mul_zero]
      calc f * ((m : R) * z * c) = (m : R) * z * (a * b) := by rw [habc]; ring
        _ = ((m : R) * (z * a)) * b := by ring
        _ = 0 := by rw [hm, zero_mul]
    have hz : algebraMap R S z = 0 := by
      refine (IsLocalization.map_eq_zero_iff (Submonoid.powers c) S _).2
        ⟨⟨(m : R) * c, mul_mem m.2 (Submonoid.mem_powers c)⟩, ?_⟩
      rw [← hmzc]
      ring
    have hs : IsUnit (algebraMap R S s) := IsLocalization.map_units S s
    rw [hz] at hzs
    exact (hs.mul_left_eq_zero).1 hzs

private theorem genericFibre_qgf_inverseImage_mul {T Y : Scheme.{u}} (J II : Y.IdealSheafData)
    (g : T ⟶ Y) (V : Y.affineOpens) (D : T.affineOpens)
    (h : (D : T.Opens) ≤ g ⁻¹ᵁ (V : Y.Opens)) :
    (inverseImageIdeal (J * II) g).ideal D =
      (inverseImageIdeal J g).ideal D * (inverseImageIdeal II g).ideal D := by
  rw [inverseImageIdeal_ideal _ g V D h, inverseImageIdeal_ideal _ g V D h,
    inverseImageIdeal_ideal _ g V D h, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply,
    Ideal.map_mul]

private theorem genericFibre_qgf_exists_affine {T Y : Scheme.{u}} (g : T ⟶ Y) (x : T) :
    ∃ (V : Y.affineOpens) (U : T.affineOpens), x ∈ (U : T.Opens) ∧
      (U : T.Opens) ≤ g ⁻¹ᵁ (V : Y.Opens) := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g.base x)) isOpen_univ
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
    T.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ ((g ⁻¹ᵁ V : T.Opens) : Set T) from hxV) (g ⁻¹ᵁ V).2
  exact ⟨⟨V, hV⟩, ⟨U, hU⟩, hxU, hUV⟩

private theorem genericFibre_qgf_restrict {T : Scheme.{u}} {I : T.IdealSheafData}
    {W : T.affineOpens} {g : Γ(T, W)} (hI : I.ideal W = Ideal.span {g})
    (hg : g ∈ nonZeroDivisors Γ(T, W)) (t : Γ(T, W)) :
    ∃ h : Γ(T, T.affineBasicOpen t), I.ideal (T.affineBasicOpen t) = Ideal.span {h} ∧
      h ∈ nonZeroDivisors Γ(T, T.affineBasicOpen t) := by
  refine ⟨(T.presheaf.map (homOfLE (T.basicOpen_le t)).op).hom g, ?_, ?_⟩
  · rw [← I.map_ideal_basicOpen W t, hI, Ideal.map_span, Set.image_singleton]
    rfl
  · let _ : Algebra Γ(T, W) Γ(T, T.basicOpen t) :=
      (T.presheaf.map (homOfLE (T.basicOpen_le t)).op).hom.toAlgebra
    have : IsLocalization.Away t Γ(T, T.basicOpen t) :=
      W.2.isLocalization_of_eq_basicOpen t (homOfLE (T.basicOpen_le t)) rfl
    exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers t) Γ(T, T.basicOpen t) hg

private theorem genericFibre_qgf_cartier_mul {T Y : Scheme.{u}} {J II : Y.IdealSheafData}
    (g : T ⟶ Y) (hJ : IsEffectiveCartier (inverseImageIdeal J g))
    (hII : IsEffectiveCartier (inverseImageIdeal II g)) :
    IsEffectiveCartier (inverseImageIdeal (J * II) g) := by
  intro x
  obtain ⟨V, U, hxU, hUV⟩ := genericFibre_qgf_exists_affine g x
  obtain ⟨s, hxs, f₁, hf₁I, hf₁⟩ := BlowUp.IsEffectiveCartier.exists_basicOpen hJ U x hxU
  obtain ⟨t, hxt, f₂, hf₂I, hf₂⟩ :=
    BlowUp.IsEffectiveCartier.exists_basicOpen hII (T.affineBasicOpen s) x hxs
  obtain ⟨f₁', hf₁'I, hf₁'⟩ := genericFibre_qgf_restrict hf₁I hf₁ t
  refine ⟨T.affineBasicOpen t, hxt, f₁' * f₂, ?_, mul_mem hf₁' hf₂⟩
  have hle : ((T.affineBasicOpen t : T.affineOpens) : T.Opens) ≤ g ⁻¹ᵁ (V : Y.Opens) :=
    (T.basicOpen_le t).trans ((T.basicOpen_le s).trans hUV)
  rw [genericFibre_qgf_inverseImage_mul J II g V _ hle, hf₁'I, hf₂I,
    Ideal.span_singleton_mul_span_singleton]

private theorem genericFibre_qgf_cartier_left {T Y : Scheme.{u}} {J II : Y.IdealSheafData}
    (g : T ⟶ Y) (h : IsEffectiveCartier (inverseImageIdeal (J * II) g)) :
    IsEffectiveCartier (inverseImageIdeal J g) := by
  intro x
  obtain ⟨V, U, hxU, hUV⟩ := genericFibre_qgf_exists_affine g x
  obtain ⟨s, hxs, f, hfI, hf⟩ := BlowUp.IsEffectiveCartier.exists_basicOpen h U x hxU
  have hle : (T.basicOpen s) ≤ g ⁻¹ᵁ (V : Y.Opens) := (T.basicOpen_le s).trans hUV
  have hAB : (inverseImageIdeal J g).ideal (T.affineBasicOpen s) * (inverseImageIdeal II g).ideal (T.affineBasicOpen s) =
      Ideal.span {f} := by
    rw [← genericFibre_qgf_inverseImage_mul J II g V _ hle, hfI]
  have htop := genericFibre_qgf_witness_span_eq_top hAB hf
  have hxD : x ∈ ((T.affineBasicOpen s : T.affineOpens) : T.Opens) := hxs
  obtain ⟨c, ⟨a, ha, b, hb, habc⟩, hxc⟩ : ∃ c ∈ {c | ∃ a ∈ (inverseImageIdeal J g).ideal (T.affineBasicOpen s),
      ∃ b ∈ (inverseImageIdeal II g).ideal (T.affineBasicOpen s), a * b = f * c}, x ∈ T.basicOpen c := by
    by_contra hcon
    push Not at hcon
    have hsub : Ideal.span {c | ∃ a ∈ (inverseImageIdeal J g).ideal (T.affineBasicOpen s),
        ∃ b ∈ (inverseImageIdeal II g).ideal (T.affineBasicOpen s), a * b = f * c} ≤
        (maximalIdeal (T.presheaf.stalk x)).comap (T.presheaf.germ ((T.affineBasicOpen s : T.affineOpens) : T.Opens) x hxD).hom := by
      rw [Ideal.span_le]
      intro c hc
      have hc' := hcon c hc
      rw [Scheme.mem_basicOpen (x := x) (hx := hxD)] at hc'
      exact (mem_maximalIdeal _).2 (mem_nonunits_iff.2 hc')
    rw [htop] at hsub
    have h1 := hsub (Submodule.mem_top : (1 : Γ(T, T.affineBasicOpen s)) ∈ (⊤ : Ideal Γ(T, T.affineBasicOpen s)))
    have h1' : (T.presheaf.germ ((T.affineBasicOpen s : T.affineOpens) : T.Opens) x hxD).hom 1 ∈
        maximalIdeal (T.presheaf.stalk x) := h1
    rw [map_one] at h1'
    exact (maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).2 h1')
  let _ : Algebra Γ(T, T.affineBasicOpen s) Γ(T, T.basicOpen c) :=
    (T.presheaf.map (homOfLE (T.basicOpen_le c)).op).hom.toAlgebra
  have : IsLocalization.Away c Γ(T, T.basicOpen c) :=
    (T.affineBasicOpen s).2.isLocalization_of_eq_basicOpen c (homOfLE (T.basicOpen_le c)) rfl
  obtain ⟨hmap, hnzd⟩ :=
    genericFibre_qgf_map_eq_span (S := Γ(T, T.basicOpen c)) hAB hf ha hb habc
  refine ⟨T.affineBasicOpen c, hxc, algebraMap Γ(T, T.affineBasicOpen s) Γ(T, T.basicOpen c) a, ?_, hnzd⟩
  rw [← (inverseImageIdeal J g).map_ideal_basicOpen (T.affineBasicOpen s) c]
  exact hmap

private theorem genericFibre_qgf_cartier_right {T Y : Scheme.{u}} {J II : Y.IdealSheafData}
    (g : T ⟶ Y) (h : IsEffectiveCartier (inverseImageIdeal (J * II) g)) :
    IsEffectiveCartier (inverseImageIdeal II g) := by
  rw [mul_comm] at h
  exact genericFibre_qgf_cartier_left g h

theorem genericFibre_isBlowUp_mul {Y W : Scheme.{u}} {J II : Y.IdealSheafData} {π : W ⟶ Y}
    (hπ : IsBlowUp J π) (hII : IsEffectiveCartier (inverseImageIdeal II π)) :
    IsBlowUp (J * II) π :=
  ⟨genericFibre_qgf_cartier_mul π hπ.1 hII,
    fun T g hg => hπ.2 T g (genericFibre_qgf_cartier_left g hg)⟩

theorem genericFibre_isEffectiveCartier_of_isBlowUp_mul {Y W : Scheme.{u}}
    {J II : Y.IdealSheafData} {π : W ⟶ Y} (hπ : IsBlowUp (J * II) π) :
    IsEffectiveCartier (inverseImageIdeal II π) :=
  genericFibre_qgf_cartier_right π hπ.1

private theorem genericFibre_qgfx_topDim_le {T : Type u} [TopologicalSpace T] (n : WithBot ℕ∞)
    (h : ∀ x : T, ∃ (β : Type u) (_ : TopologicalSpace β) (f : β → T),
      IsOpenEmbedding f ∧ x ∈ Set.range f ∧ topologicalKrullDim β ≤ n) :
    topologicalKrullDim T ≤ n := by
  unfold topologicalKrullDim Order.krullDim
  refine iSup_le fun p => ?_
  obtain ⟨x, hx⟩ := p.head.isIrreducible.nonempty
  obtain ⟨β, _, f, hf, ⟨y, rfl⟩, hβ⟩ := h x
  let e := TopologicalSpace.IrreducibleCloseds.orderIsoOfIsOpenEmbedding f hf
  have hmem : ∀ i, (f ⁻¹' (p i : Set T)).Nonempty := fun i => ⟨y, p.head_le i hx⟩
  let q : LTSeries {V : TopologicalSpace.IrreducibleCloseds T | (f ⁻¹' V).Nonempty} :=
    ⟨p.length, fun i => ⟨p i, hmem i⟩, fun i => p.step i⟩
  let q' := q.map e.symm e.symm.strictMono
  calc (p.length : WithBot ℕ∞) = q'.length := rfl
    _ ≤ Order.krullDim (TopologicalSpace.IrreducibleCloseds β) := Order.LTSeries.length_le_krullDim q'
    _ ≤ n := hβ

private theorem genericFibre_qgfx_chart_finiteType {R : Type u} [CommRing R] (J : Ideal R) (hJ : J.FG)
    (g : R) : Algebra.FiniteType R (BlowUp.blowUpChart J g) := by
  obtain ⟨s, hs⟩ := hJ
  rw [← Subalgebra.fg_iff_finiteType]
  set u : Localization.Away g :=
    IsLocalization.mk' (Localization.Away g) (1 : R) (⟨g, Submonoid.mem_powers g⟩ : Submonoid.powers g)
  have hmk : ∀ a : R, IsLocalization.mk' (Localization.Away g) a
      (⟨g, Submonoid.mem_powers g⟩ : Submonoid.powers g) = algebraMap R _ a * u :=
    fun a => IsLocalization.mk'_eq_mul_mk'_one _ _
  refine ⟨s.image (fun a => IsLocalization.mk' (Localization.Away g) a
      (⟨g, Submonoid.mem_powers g⟩ : Submonoid.powers g)), ?_⟩
  rw [Finset.coe_image]
  apply le_antisymm
  · exact Algebra.adjoin_mono (Set.image_mono (by rw [← hs]; exact Submodule.subset_span))
  · rw [BlowUp.blowUpChart, Algebra.adjoin_le_iff]
    rintro _ ⟨a, ha, rfl⟩
    rw [← hs, SetLike.mem_coe] at ha
    dsimp only
    rw [hmk]
    induction ha using Submodule.span_induction with
    | mem x hx =>
      rw [← hmk]
      exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | zero => rw [map_zero, zero_mul]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add, add_mul]; exact add_mem hx hy
    | smul c x _ hx =>
      rw [smul_eq_mul, map_mul, mul_assoc]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c) hx

private theorem genericFibre_qgfx_ringKrullDim_chart {R : Type u} [CommRing R] [IsNoetherianRing R]
    (J : Ideal R) (hJ : J.FG) {g : R} (hg : g ∈ J) :
    ringKrullDim (BlowUp.blowUpChart J g) ≤ ringKrullDim R := by
  set S := BlowUp.blowUpChart J g
  have := genericFibre_qgfx_chart_finiteType J hJ g
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
  rw [ringKrullDim_le_iff_height_le]
  intro q hq
  obtain ⟨l, hlast, hlen⟩ := q.exists_ltSeries_length_eq_height
  obtain ⟨q0, hq0, hq0le⟩ := Ideal.exists_minimalPrimes_le (show ⊥ ≤ l.head.asIdeal from bot_le)
  have : q0.IsPrime := hq0.1.1
  have hgq0 : algebraMap R S g ∉ q0 := fun h =>
    Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hq0) h
      (BlowUp.blowUpChart_algebraMap_mem_nonZeroDivisors J g)
  set p0 := q0.comap (algebraMap R S)
  let φ : R ⧸ p0 →+* S ⧸ q0 := Ideal.quotientMap q0 (algebraMap R S) le_rfl
  let _ : Algebra (R ⧸ p0) (S ⧸ q0) := φ.toAlgebra
  have : IsScalarTower R (R ⧸ p0) (S ⧸ q0) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.FiniteType R (S ⧸ q0) :=
    Algebra.FiniteType.trans (S := S) inferInstance inferInstance
  have : Algebra.FiniteType (R ⧸ p0) (S ⧸ q0) :=
    Algebra.FiniteType.of_restrictScalars_finiteType R (R ⧸ p0) (S ⧸ q0)
  have : FaithfulSMul (R ⧸ p0) (S ⧸ q0) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (Ideal.quotientMap_injective' le_rfl)
  have : Algebra.IsAlgebraic (R ⧸ p0) (S ⧸ q0) := by
    constructor
    intro b
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨n, a, -, hs⟩ := (BlowUp.mem_blowUpChart_iff J hg (s : Localization.Away g)).1 s.2
    have key : algebraMap R S (g ^ n) * s = algebraMap R S a := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
      rw [hs]
      exact IsLocalization.mk'_spec' (Localization.Away g) a (⟨g ^ n, n, rfl⟩ : Submonoid.powers g)
    have hc : Ideal.Quotient.mk p0 (g ^ n) ≠ 0 := by
      rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap, map_pow]
      exact fun h => hgq0 (‹q0.IsPrime›.mem_of_pow_mem n h)
    refine ⟨Polynomial.C (Ideal.Quotient.mk p0 (g ^ n)) * Polynomial.X -
      Polynomial.C (Ideal.Quotient.mk p0 a), ?_, ?_⟩
    · intro h0
      have h1 := congrArg (fun P => Polynomial.coeff P 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_C, one_ne_zero, if_false, sub_zero, Polynomial.coeff_zero] at h1
      exact hc h1
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change φ (Ideal.Quotient.mk p0 (g ^ n)) * Ideal.Quotient.mk q0 s - φ (Ideal.Quotient.mk p0 a) = 0
      rw [Ideal.quotientMap_mk, Ideal.quotientMap_mk, ← map_mul, key, sub_self]
  have htr : Algebra.trdeg (R ⧸ p0) (S ⧸ q0) = 0 := trdeg_eq_zero
  let e := q0.primeSpectrumQuotientOrderIsoZeroLocus
  let l' : LTSeries (PrimeSpectrum.zeroLocus (R := S) q0) :=
    ⟨l.length, fun i => ⟨l i, (PrimeSpectrum.mem_zeroLocus _ _).2 (hq0le.trans (l.head_le i))⟩,
      fun i => l.step i⟩
  let l'' := l'.map e.symm e.symm.strictMono
  set Q := l''.last
  have h1 : (q.height : WithBot ℕ∞) ≤ (Q.asIdeal.height : WithBot ℕ∞) := by
    rw [← hlen, PrimeSpectrum.height_eq_orderHeight Q]
    exact WithBot.coe_le_coe.2 (Order.length_le_height_last (p := l''))
  set x := Q.asIdeal.comap (algebraMap (R ⧸ p0) (S ⧸ q0))
  have : Q.asIdeal.LiesOver x := ⟨rfl⟩
  have h2 := Excellent.dimensionInequality x Q.asIdeal
  rw [htr, map_zero, add_zero] at h2
  have h3 : Q.asIdeal.height ≤ x.height := le_trans le_self_add h2
  calc (q.height : WithBot ℕ∞) ≤ Q.asIdeal.height := h1
    _ ≤ x.height := WithBot.coe_le_coe.2 h3
    _ ≤ ringKrullDim (R ⧸ p0) := Ideal.height_le_ringKrullDim_of_isPrime
    _ ≤ ringKrullDim R := ringKrullDim_quotient_le p0

private theorem genericFibre_qgfx_closure_mem {x : X} (hgen : ∀ x' : X, x' ⤳ x → x' = x) :
    closure {x} ∈ irreducibleComponents X := by
  obtain ⟨Z, hZ, hxZ⟩ :=
    exists_mem_irreducibleComponents_subset_of_isIrreducible _ (isIrreducible_singleton (x := x)).closure
  obtain ⟨z, hz⟩ := QuasiSober.sober hZ.1 (isClosed_of_mem_irreducibleComponents Z hZ)
  have hz' : closure {z} = Z := hz
  have hzx : z ⤳ x := by
    rw [specializes_iff_mem_closure, hz']
    exact hxZ (subset_closure rfl)
  rw [← hgen z hzx, hz']
  exact hZ

private theorem genericFibre_qgfx_exists_chart {W : Scheme.{u}} {J : X.IdealSheafData}
    {π : W ⟶ X} (hπ : IsBlowUp J π) (w : W) :
    ∃ (U : X.affineOpens) (g : J.ideal U)
      (ι : Spec (CommRingCat.of (BlowUp.blowUpChart (J.ideal U) (g : Γ(X, U)))) ⟶ W),
      IsOpenImmersion ι ∧ w ∈ Set.range ι.base := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (π.base w)) isOpen_univ
  obtain ⟨ι, hι, -, hcov⟩ := BlowUp.isBlowUp_charts hπ ⟨U, hU⟩
  have hw : w ∈ π ⁻¹ᵁ U := hxU
  rw [← hcov Set.univ (by simp)] at hw
  obtain ⟨g, hw⟩ := TopologicalSpace.Opens.mem_iSup.1 hw
  obtain ⟨-, hw⟩ := TopologicalSpace.Opens.mem_iSup.1 hw
  exact ⟨⟨U, hU⟩, g, ι g, hι g, hw⟩

private theorem genericFibre_qgfx_isReduced_chart {R : Type u} [CommRing R] [IsReduced R]
    (J : Ideal R) (g : R) : IsReduced (BlowUp.blowUpChart J g) :=
  isReduced_of_injective (Subalgebra.val _) Subtype.val_injective

theorem genericFibre_excellentHypotheses_of_isBlowUp {p₀ d : ℕ} (hX : ExcellentHypotheses d X)
    (hres : ResidueCharacteristicsZeroOrAtLeast p₀ X) (J : X.IdealSheafData)
    (hJ : IsNonzeroAtGenericPoints J) {W : Scheme.{u}} {π : W ⟶ X} (hπ : IsBlowUp J π) :
    ExcellentHypotheses d W ∧ ResidueCharacteristicsZeroOrAtLeast p₀ W ∧
      ∀ w : W, (∀ w' : W, w' ⤳ w → w' = w) →
        (∀ x : X, x ⤳ π.base w → x = π.base w) ∧ π.base w ∉ J.support := by
  obtain ⟨hcpt, hred, hexc, hdim⟩ := hX
  have hnoeth : ∀ U : X.affineOpens, IsNoetherianRing Γ(X, U) :=
    fun U => Excellent.isNoetherianRing_affineOpen_of_excellent hexc U
  have hFG : ∀ U : X.affineOpens, (J.ideal U).FG := fun U => by
    have := hnoeth U
    exact IsNoetherian.noetherian _
  have hredW : IsReduced W := by
    have : ∀ w : W, _root_.IsReduced (W.presheaf.stalk w) := by
      intro w
      obtain ⟨U, g, ι, hι, s, rfl⟩ := genericFibre_qgfx_exists_chart hπ w
      have : _root_.IsReduced (CommRingCat.of (BlowUp.blowUpChart (J.ideal U) (g : Γ(X, U)))) :=
        genericFibre_qgfx_isReduced_chart _ _
      exact isReduced_of_injective (ι.stalkMap s).hom
        (asIso (ι.stalkMap s)).commRingCatIsoToRingEquiv.injective
    exact isReduced_of_isReduced_stalk W
  refine ⟨⟨?_, hredW, ?_, ?_⟩, ?_, ?_⟩
  · have : IsProper π := BlowUp.isProper_of_isBlowUp hπ hFG
    exact QuasiCompact.compactSpace_of_compactSpace π
  · intro w
    obtain ⟨U, g, ι, hι, s, rfl⟩ := genericFibre_qgfx_exists_chart hπ w
    have hRexc := Excellent.isExcellentRing_affineOpen hexc U
    have := genericFibre_qgfx_chart_finiteType (J.ideal U) (hFG U) (g : Γ(X, U))
    have hSexc : IsExcellentRing (BlowUp.blowUpChart (J.ideal U) (g : Γ(X, U))) :=
      excellentFiniteType_isExcellentRing hRexc
    refine ⟨⟨ι ''ᵁ ⊤, (isAffineOpen_top _).image_of_isOpenImmersion ι⟩, ⟨s, trivial, rfl⟩, ?_⟩
    exact Excellent.isExcellentRing_of_ringEquiv
      ((ι.appIso ⊤) ≪≫ Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.symm hSexc
  · apply genericFibre_qgfx_topDim_le
    intro w
    obtain ⟨U, g, ι, hι, hw⟩ := genericFibre_qgfx_exists_chart hπ w
    refine ⟨_, inferInstance, fun s => ι.base s, ι.isOpenEmbedding, hw, ?_⟩
    have hUa : IsAffineOpen (U : X.Opens) := U.2
    have h1 : topologicalKrullDim (Spec Γ(X, U)) ≤ topologicalKrullDim X :=
      hUa.fromSpec.isOpenEmbedding.isInducing.topologicalKrullDim_le
    have := hnoeth U
    calc topologicalKrullDim (Spec (CommRingCat.of (BlowUp.blowUpChart (J.ideal U) (g : Γ(X, U)))))
        = ringKrullDim (BlowUp.blowUpChart (J.ideal U) (g : Γ(X, U))) :=
          PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _
      _ ≤ ringKrullDim Γ(X, U) := genericFibre_qgfx_ringKrullDim_chart _ (hFG U) g.2
      _ = topologicalKrullDim (Spec Γ(X, U)) :=
          (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).symm
      _ ≤ topologicalKrullDim X := h1
      _ ≤ d := hdim
  · intro w
    let _ : Algebra (X.residueField (π.base w)) (W.residueField w) :=
      (π.residueFieldMap w).hom.toAlgebra
    rw [← Algebra.ringChar_eq (X.residueField (π.base w)) (W.residueField w)]
    exact hres (π.base w)
  · intro w hgen
    have hfield : IsField (W.presheaf.stalk w) :=
      isField_stalk_of_closure_mem_irreducibleComponents W w (genericFibre_qgfx_closure_mem hgen)
    have hnot : w ∉ (inverseImageIdeal J π).support := by
      obtain ⟨V, hwV, h, hVh, hh⟩ := hπ.1 w
      rw [Scheme.IdealSheafData.mem_support_iff_of_mem hwV, Scheme.mem_zeroLocus_iff]
      intro hz
      refine hz h (by rw [hVh]; exact Ideal.mem_span_singleton_self h) ?_
      rw [Scheme.mem_basicOpen W h w hwV]
      let _ := W.presheaf.algebra_section_stalk ⟨w, hwV⟩
      have := V.2.isLocalization_stalk ⟨w, hwV⟩
      have hnz := IsLocalization.nonZeroDivisors_le_comap
        (V.2.primeIdealOf ⟨w, hwV⟩).asIdeal.primeCompl (W.presheaf.stalk w) hh
      let _ := hfield.toField
      exact isUnit_iff_ne_zero.2 (nonZeroDivisors.ne_zero hnz)
    have hJw : π.base w ∉ J.support := by
      intro h
      apply hnot
      rw [inverseImageIdeal, Scheme.IdealSheafData.support_comap]
      exact h
    refine ⟨fun x hx => ?_, hJw⟩
    set C : X.Opens := J.support.compl
    have hwC : π.base w ∈ C := hJw
    have hxC : x ∈ C := hx.mem_open C.isOpen hwC
    have hiso : IsIso (π ∣_ C) := BlowUp.isIso_restrict_compl_support hπ
    have kinv : ∀ z, (inv (π ∣_ C)) ((π ∣_ C) z) = z := fun z => by
      rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id]
      rfl
    have kinv' : ∀ z, (π ∣_ C) ((inv (π ∣_ C)) z) = z := fun z => by
      rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
      rfl
    have hwC' : w ∈ π ⁻¹ᵁ C := hwC
    obtain ⟨a, ha⟩ : ∃ a : (C : Scheme), C.ι a = x := ⟨⟨x, hxC⟩, rfl⟩
    let b : (π ⁻¹ᵁ C : Scheme) := ⟨w, hwC'⟩
    have e1 : C.ι ((π ∣_ C) b) = π w := morphismRestrict_base_coe π C b
    have hab : a ⤳ (π ∣_ C) b :=
      (C.ι.isOpenEmbedding.isInducing.specializes_iff).1 (by rw [e1, ha]; exact hx)
    have hab' := hab.map (inv (π ∣_ C)).continuous
    rw [kinv] at hab'
    have heq : (π ⁻¹ᵁ C).ι ((inv (π ∣_ C)) a) = w :=
      hgen _ (hab'.map (π ⁻¹ᵁ C).ι.continuous)
    calc x = C.ι ((π ∣_ C) ((inv (π ∣_ C)) a)) := by rw [kinv', ha]
      _ = π ((π ⁻¹ᵁ C).ι ((inv (π ∣_ C)) a)) := morphismRestrict_base_coe π C _
      _ = π.base w := by rw [heq]

theorem genericFibre_exists_pow_eq {d : ℕ} (hX : ExcellentHypotheses d X) (st : Stage X)
    (hS1 : ∀ U : X.affineOpens, (st.affine U).S1) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ n : ℕ, 1 ≤ n → st.J ((n * c) • st.lam) = st.J (c • st.lam) ^ n := by
  have : CompactSpace X := hX.1
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun U : X.affineOpens => ((U : X.Opens) : Set X)) (fun U => (U : X.Opens).isOpen)
    (fun x _ => by
      have hx : x ∈ (⨆ U : X.affineOpens, (U : X.Opens)) := by
        rw [iSup_affineOpens_eq_top]
        trivial
      obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
      exact Set.mem_iUnion.mpr ⟨U, hU⟩)
  have hU : ∀ U : X.affineOpens, ∃ c, 1 ≤ c ∧ ∀ k, 1 ≤ k → ∀ n, 1 ≤ n →
      (st.J ((n * (k * c)) • st.lam)).ideal U = ((st.J ((k * c) • st.lam)).ideal U) ^ n :=
    fun U => BlowUp.filtrationRees_exists_pow_eq _ _ _ (stagePower_fg (st.affine U) (hS1 U))
  choose c hc1 hc using hU
  have hne : ∏ U ∈ t, c U ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun U _ => Nat.one_le_iff_ne_zero.mp (hc1 U)
  refine ⟨∏ U ∈ t, c U, Nat.one_le_iff_ne_zero.mpr hne, fun n hn => ?_⟩
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (fun U : t => U.1) ?_ fun U => ?_
  · rw [eq_top_iff]
    intro x _
    obtain ⟨U, hUt, hxU⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨U, hUt⟩, hxU⟩
  · obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem c U.2
    have hk1 : 1 ≤ k := by
      refine Nat.one_le_iff_ne_zero.mpr fun hk0 => ?_
      rw [hk0, mul_zero] at hk
      exact hne hk
    rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, hk, mul_comm (c U.1) k]
    exact hc U.1 k hk1 n hn

private theorem genericFibre_g2_rationals_of_hom {T Y : Scheme.{u}} (g : T ⟶ Y)
    (hY : RationalsInGlobalSections Y) : RationalsInGlobalSections T := by
  intro n hn
  have := (hY n hn).map g.appTop.hom
  rwa [map_natCast] at this

private theorem genericFibre_g2_cartier_comap {Y Z : Scheme.{u}} (ι : Z ⟶ Y)
    (hloc : ∀ V : Y.affineOpens, IsAffineOpen (ι ⁻¹ᵁ V.1) ∧
      (letI := (ι.app V.1).hom.toAlgebra
       IsLocalization (Submonoid.map (Nat.castRingHom Γ(Y, V.1)) (nonZeroDivisors ℕ))
         Γ(Z, ι ⁻¹ᵁ V.1)))
    (K : Y.IdealSheafData) (hK : IsEffectiveCartier K) :
    IsEffectiveCartier (inverseImageIdeal K ι) := by
  intro z
  obtain ⟨V, hzV, g, hg, hgnz⟩ := hK (ι.base z)
  obtain ⟨haff, hl⟩ := hloc V
  let := (ι.app V.1).hom.toAlgebra
  refine ⟨⟨ι ⁻¹ᵁ V.1, haff⟩, hzV, (ι.app V.1).hom g, ?_, ?_⟩
  · rw [inverseImageIdeal_ideal K ι V ⟨ι ⁻¹ᵁ V.1, haff⟩ le_rfl, hg, Ideal.map_span,
      Set.image_singleton, ← Scheme.Hom.app_eq_appLE]
  · exact IsLocalization.map_nonZeroDivisors_le
      (Submonoid.map (Nat.castRingHom Γ(Y, V.1)) (nonZeroDivisors ℕ)) (S := Γ(Z, ι ⁻¹ᵁ V.1))
      (Submonoid.mem_map_of_mem _ hgnz)

theorem genericFibre_blowUp_baseChange {d : ℕ} {XQ : Scheme.{u}} (ι : XQ ⟶ X)
    (hinj : Function.Injective ι.base)
    (hrange : ∀ x : X, x ∈ Set.range ι.base ↔ ringChar (X.residueField x) = 0)
    (hstalk : ∀ y : XQ, IsIso (ι.stalkMap y))
    (hloc : ∀ V : X.affineOpens, IsAffineOpen (ι ⁻¹ᵁ V.1) ∧
      (letI := (ι.app V.1).hom.toAlgebra
       IsLocalization (Submonoid.map (Nat.castRingHom Γ(X, V.1)) (nonZeroDivisors ℕ))
         Γ(XQ, ι ⁻¹ᵁ V.1)))
    (hQ : RationalsInGlobalSections XQ)
    (huniv : ∀ (T : Scheme.{u}) (g : T ⟶ X), RationalsInGlobalSections T → ∃! h : T ⟶ XQ, h ≫ ι = g)
    (J : X.IdealSheafData) {X₁ : Scheme.{u}} {π₁ : X₁ ⟶ X} (hπ₁ : IsBlowUp J π₁)
    (hX₁ : ExcellentHypotheses d X₁) :
    ∃ (XQ₁ : Scheme.{u}) (ι₁ : XQ₁ ⟶ X₁) (π₁Q : XQ₁ ⟶ XQ), ι₁ ≫ π₁ = π₁Q ≫ ι ∧
      IsBlowUp (inverseImageIdeal J ι) π₁Q ∧ Function.Injective ι₁.base ∧
      (∀ x : X₁, x ∈ Set.range ι₁.base ↔ ringChar (X₁.residueField x) = 0) ∧
      (∀ y : XQ₁, IsIso (ι₁.stalkMap y)) ∧
      ∀ V : X₁.affineOpens, IsAffineOpen (ι₁ ⁻¹ᵁ V.1) ∧
        (letI := (ι₁.app V.1).hom.toAlgebra
         IsLocalization (Submonoid.map (Nat.castRingHom Γ(X₁, V.1)) (nonZeroDivisors ℕ))
           Γ(XQ₁, ι₁ ⁻¹ᵁ V.1)) := by
  obtain ⟨XQ₁, ι₁, hQ₁, -, hinj₁, hrange₁, hstalk₁, huniv₁, hloc₁⟩ := genericFibre_exists hX₁
  obtain ⟨π₁Q, hπ₁Q, -⟩ := huniv XQ₁ (ι₁ ≫ π₁) hQ₁
  have hcomp : ∀ {T : Scheme.{u}} (g : T ⟶ XQ),
      inverseImageIdeal (inverseImageIdeal J ι) g = inverseImageIdeal J (g ≫ ι) := fun g => by
    simp only [inverseImageIdeal, Scheme.IdealSheafData.comap_comp]
  refine ⟨XQ₁, ι₁, π₁Q, hπ₁Q.symm, ⟨?_, fun T g hg => ?_⟩, hinj₁, hrange₁, hstalk₁, hloc₁⟩
  · rw [hcomp, hπ₁Q]
    have : inverseImageIdeal J (ι₁ ≫ π₁) = inverseImageIdeal (inverseImageIdeal J π₁) ι₁ := by
      simp only [inverseImageIdeal, Scheme.IdealSheafData.comap_comp]
    rw [this]
    exact genericFibre_g2_cartier_comap ι₁ hloc₁ _ hπ₁.1
  · rw [hcomp] at hg
    obtain ⟨h₁, hh₁, huniq₁⟩ := hπ₁.2 T (g ≫ ι) hg
    have hT := genericFibre_g2_rationals_of_hom g hQ
    obtain ⟨h, hh, huniqh⟩ := huniv₁ T h₁ hT
    have hgh : h ≫ π₁Q = g := by
      refine (huniv T (g ≫ ι) hT).unique ?_ rfl
      rw [Category.assoc, hπ₁Q, ← Category.assoc, hh, hh₁]
    refine ⟨h, hgh, fun h' hh' => huniqh h' (huniq₁ _ ?_)⟩
    change (h' ≫ ι₁) ≫ π₁ = g ≫ ι
    rw [Category.assoc, ← hπ₁Q, ← Category.assoc, show h' ≫ π₁Q = g from hh']

private def genericFibre_g2_stalkIdeal {Z : Scheme.{u}} (K : Z.IdealSheafData) (z : Z) :
    Ideal (Z.presheaf.stalk z) :=
  ⨆ (V : Z.affineOpens) (h : z ∈ (V : Z.Opens)), Ideal.map (Z.presheaf.germ V z h).hom (K.ideal V)

private theorem genericFibre_g2_map_germ_le {Z : Scheme.{u}} (K : Z.IdealSheafData) (z : Z)
    (V D : Z.affineOpens) (hDV : (D : Z.Opens) ≤ V) (hz : z ∈ (D : Z.Opens)) :
    Ideal.map (Z.presheaf.germ V z (hDV hz)).hom (K.ideal V) =
      Ideal.map (Z.presheaf.germ D z hz).hom (K.ideal D) := by
  rw [← Scheme.IdealSheafData.map_ideal K hDV, Ideal.map_map, ← CommRingCat.hom_comp]
  congr 2
  exact (Z.presheaf.germ_res (homOfLE hDV) z hz).symm

private theorem genericFibre_g2_stalkIdeal_eq {Z : Scheme.{u}} (K : Z.IdealSheafData) (z : Z)
    (V : Z.affineOpens) (hz : z ∈ (V : Z.Opens)) :
    genericFibre_g2_stalkIdeal K z = Ideal.map (Z.presheaf.germ V z hz).hom (K.ideal V) := by
  refine le_antisymm (iSup₂_le fun V' hz' => ?_) (le_iSup₂_of_le V hz le_rfl)
  obtain ⟨_, ⟨D, hD, rfl⟩, hzD, hDsub⟩ := Z.isBasis_affineOpens.exists_subset_of_mem_open
    (show z ∈ ((V : Z.Opens) ⊓ (V' : Z.Opens) : Z.Opens) from ⟨hz, hz'⟩)
    ((V : Z.Opens) ⊓ (V' : Z.Opens)).isOpen
  have h1 : (D : Z.Opens) ≤ V := fun x hx => (hDsub hx).1
  have h2 : (D : Z.Opens) ≤ V' := fun x hx => (hDsub hx).2
  rw [genericFibre_g2_map_germ_le K z V ⟨D, hD⟩ h1 hzD,
    genericFibre_g2_map_germ_le K z V' ⟨D, hD⟩ h2 hzD]

private theorem genericFibre_g2_stalkIdeal_comap {Z T : Scheme.{u}} (f : T ⟶ Z)
    (K : Z.IdealSheafData) (t : T) :
    genericFibre_g2_stalkIdeal (inverseImageIdeal K f) t =
      Ideal.map (f.stalkMap t).hom (genericFibre_g2_stalkIdeal K (f.base t)) := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hfV, -⟩ := Z.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f.base t)) isOpen_univ
  obtain ⟨_, ⟨V', hV', rfl⟩, htV', hV'le⟩ := T.isBasis_affineOpens.exists_subset_of_mem_open
    (show t ∈ f ⁻¹ᵁ V from hfV) (f ⁻¹ᵁ V).isOpen
  rw [genericFibre_g2_stalkIdeal_eq _ t ⟨V', hV'⟩ htV', genericFibre_g2_stalkIdeal_eq K _ ⟨V, hV⟩ hfV,
    inverseImageIdeal_ideal K f ⟨V, hV⟩ ⟨V', hV'⟩ hV'le, Ideal.map_map, Ideal.map_map]
  congr 1
  rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp]
  congr 1
  rw [Scheme.Hom.germ_stalkMap]
  simp only [Scheme.Hom.appLE, Category.assoc]
  rw [T.presheaf.germ_res]

private theorem genericFibre_g2_appLE_congr {T Y : Scheme.{u}} (f g : T ⟶ Y) (hfg : f = g)
    (U : Y.Opens) (V : T.Opens) (h : V ≤ f ⁻¹ᵁ U) :
    f.appLE U V h = g.appLE U V (hfg ▸ h) := by
  subst hfg
  rfl

private theorem genericFibre_g2_fromSpec_appLE {Y : Scheme.{u}} {U : Y.Opens} (hU : IsAffineOpen U)
    {A : CommRingCat.{u}} (φ : Γ(Y, U) ⟶ A)
    (e : (⊤ : (Spec A).Opens) ≤ Spec.map φ ⁻¹ᵁ (hU.fromSpec ⁻¹ᵁ U)) :
    hU.fromSpec.app U ≫ (Spec.map φ).appLE (hU.fromSpec ⁻¹ᵁ U) ⊤ e =
      φ ≫ (Scheme.ΓSpecIso A).inv := by
  rw [IsAffineOpen.fromSpec_app_self, Category.assoc, Scheme.Hom.map_appLE,
    Scheme.ΓSpecIso_inv_naturality]
  congr 1

private theorem genericFibre_g2_chart_germ {Y W : Scheme.{u}} {π : W ⟶ Y} {U : Y.Opens}
    (hU : IsAffineOpen U) {A : CommRingCat.{u}} (φ : Γ(Y, U) ⟶ A) (ιg : Spec A ⟶ W)
    (hιπ : ιg ≫ π = Spec.map φ ≫ hU.fromSpec) (P : PrimeSpectrum A)
    (hP : π.base (ιg.base (P : Spec A)) ∈ U) (r : Γ(Y, U)) :
    (Spec.stalkIso A P).hom.hom (ιg.stalkMap (P : Spec A) (π.stalkMap (ιg.base (P : Spec A))
      (Y.presheaf.germ U _ hP r))) = algebraMap A (Localization.AtPrime P.asIdeal) (φ.hom r) := by
  have hle : (⊤ : (Spec A).Opens) ≤ (ιg ≫ π) ⁻¹ᵁ U := by
    intro x _
    change (ιg ≫ π).base x ∈ U
    rw [hιπ]
    change hU.fromSpec.base ((Spec.map φ).base x) ∈ U
    exact (IsAffineOpen.range_fromSpec hU).le ⟨(Spec.map φ).base x, rfl⟩
  have h1 : ιg.stalkMap (P : Spec A) (π.stalkMap (ιg.base (P : Spec A)) (Y.presheaf.germ U _ hP r)) =
      (Spec A).presheaf.germ ⊤ (P : Spec A) trivial ((ιg ≫ π).appLE U ⊤ hle r) := by
    have h0 := congrArg (fun f => f.hom (Y.presheaf.germ U _ hP r))
      (Scheme.Hom.stalkMap_comp ιg π (P : Spec A))
    erw [← h0]
    erw [Scheme.Hom.germ_stalkMap_apply]
    rw [Scheme.Hom.appLE, CommRingCat.comp_apply]
    exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm
  have h5 : (Spec.stalkIso A P).hom.hom ((Spec A).presheaf.germ ⊤ (P : Spec A) trivial
      ((Scheme.ΓSpecIso A).inv.hom (φ.hom r))) =
        algebraMap A (Localization.AtPrime P.asIdeal) (φ.hom r) := by
    have h6 := congrArg (fun f => f.hom ((Scheme.ΓSpecIso A).inv.hom (φ.hom r)))
      (Spec.germ_stalkMapIso_hom (R := A) (x := P))
    refine h6.trans ?_
    simp
  have h7 : (ιg ≫ π).appLE U ⊤ hle = φ ≫ (Scheme.ΓSpecIso A).inv := by
    rw [genericFibre_g2_appLE_congr _ _ hιπ, Scheme.Hom.comp_appLE]
    exact genericFibre_g2_fromSpec_appLE hU φ _
  rw [h1]
  simp only [h7, CommRingCat.comp_apply]
  exact h5

private theorem genericFibre_g2_chart_mem {Y W : Scheme.{u}} {π : W ⟶ Y} {U : Y.Opens}
    (hU : IsAffineOpen U) {A : CommRingCat.{u}} (φ : Γ(Y, U) ⟶ A) (ιg : Spec A ⟶ W)
    (hιπ : ιg ≫ π = Spec.map φ ≫ hU.fromSpec) (x : Spec A) : π.base (ιg.base x) ∈ U := by
  change (ιg ≫ π).base x ∈ U
  rw [hιπ]
  change hU.fromSpec.base ((Spec.map φ).base x) ∈ U
  exact (IsAffineOpen.range_fromSpec hU).le ⟨(Spec.map φ).base x, rfl⟩

private theorem genericFibre_g2_chart_stalkIdeal {Y W : Scheme.{u}} {π : W ⟶ Y} {U : Y.Opens}
    (hU : IsAffineOpen U) {A : CommRingCat.{u}} (φ : Γ(Y, U) ⟶ A) (ιg : Spec A ⟶ W)
    (hιπ : ιg ≫ π = Spec.map φ ≫ hU.fromSpec) (P : PrimeSpectrum A) (K : Y.IdealSheafData) :
    Ideal.map ((Spec.stalkIso A P).hom.hom.comp (ιg.stalkMap (P : Spec A)).hom)
        (genericFibre_g2_stalkIdeal (inverseImageIdeal K π) (ιg.base (P : Spec A))) =
      Ideal.map ((algebraMap A (Localization.AtPrime P.asIdeal)).comp φ.hom) (K.ideal ⟨U, hU⟩) := by
  have hP := genericFibre_g2_chart_mem hU φ ιg hιπ (P : Spec A)
  rw [genericFibre_g2_stalkIdeal_comap, genericFibre_g2_stalkIdeal_eq K _ ⟨U, hU⟩ hP,
    Ideal.map_map, Ideal.map_map]
  congr 1
  ext r
  exact genericFibre_g2_chart_germ hU φ ιg hιπ P hP r

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem genericFibre_g2_map_germ_vanishingIdeal {Z : Scheme.{u}}
    (C : TopologicalSpace.Closeds Z) (V : Z.affineOpens) (z : Z) (hz : z ∈ (V : Z.Opens)) :
    Ideal.map (Z.presheaf.germ V z hz).hom ((Scheme.IdealSheafData.vanishingIdeal C).ideal V) =
      PrimeSpectrum.vanishingIdeal ((Z.fromSpecStalk z).base ⁻¹' (C : Set Z)) := by
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
  have hT : IsClosed (V.2.fromSpec.base ⁻¹' (C : Set Z)) :=
    C.isClosed.preimage V.2.fromSpec.continuous
  obtain ⟨I, hI, e⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_radical_ideal _).mp hT
  let := Z.presheaf.algebra_section_stalk ⟨z, hz⟩
  have hloc := V.2.isLocalization_stalk ⟨z, hz⟩
  have hpre : (Z.fromSpecStalk z).base ⁻¹' (C : Set Z) =
      PrimeSpectrum.comap (Z.presheaf.germ V z hz).hom ⁻¹' (V.2.fromSpec.base ⁻¹' (C : Set Z)) := by
    rw [← V.2.fromSpecStalk_eq_fromSpecStalk hz]
    rfl
  have h1 : PrimeSpectrum.vanishingIdeal (V.2.fromSpec.base ⁻¹' (C : Set Z)) = I := by
    rw [e, PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, hI.radical]
  have h := IsLocalization.map_radical (V.2.primeIdealOf ⟨z, hz⟩).asIdeal.primeCompl
    (Z.presheaf.stalk z) I
  rw [hI.radical] at h
  have h2 : PrimeSpectrum.vanishingIdeal ((Z.fromSpecStalk z).base ⁻¹' (C : Set Z)) =
      Ideal.map (Z.presheaf.germ V z hz).hom I := by
    rw [hpre, e, PrimeSpectrum.preimage_comap_zeroLocus, ← PrimeSpectrum.zeroLocus_span,
      PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical]
    exact h.symm
  exact (congrArg (Ideal.map (Z.presheaf.germ V z hz).hom) h1).trans h2.symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem genericFibre_g2_chart_fromSpecStalk {W : Scheme.{u}} {A : CommRingCat.{u}}
    (ιg : Spec A ⟶ W) (P : PrimeSpectrum A) :
    Spec.map (ιg.stalkMap (P : Spec A) ≫ (Spec.stalkIso A P).hom) ≫
        W.fromSpecStalk (ιg.base (P : Spec A)) =
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.AtPrime P.asIdeal))) ≫ ιg := by
  rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk, Spec.fromSpecStalk_eq,
    ← Category.assoc, ← Spec.map_comp]
  congr 2
  rw [Category.assoc, Spec.germ_stalkMapIso_hom, Iso.inv_hom_id_assoc]

private theorem genericFibre_g2_frac_exists {R : Type u} [CommRing R] (J : Ideal R) {g : R}
    (hg : g ∈ J) (n : ℕ) {a : R} (ha : a ∈ J ^ n) :
    ∃ y : BlowUp.blowUpChart J g, (y : Localization.Away g) =
        IsLocalization.mk' (Localization.Away g) a (⟨g ^ n, n, rfl⟩ : Submonoid.powers g) ∧
      algebraMap R (BlowUp.blowUpChart J g) a = algebraMap R (BlowUp.blowUpChart J g) g ^ n * y := by
  refine ⟨⟨_, (BlowUp.mem_blowUpChart_iff J hg _).2 ⟨n, a, ha, rfl⟩⟩, rfl, ?_⟩
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap]
  rw [mul_comm, ← map_pow]
  exact (IsLocalization.mk'_spec (Localization.Away g) a
    (⟨g ^ n, n, rfl⟩ : Submonoid.powers g)).symm

set_option backward.isDefEq.respectTransparency false in
private theorem genericFibre_g2_chart_crit {R : Type u} [CommRing R] (J K : Ideal R) {g : R}
    (hg : g ∈ J) (n : ℕ) (hK : K ≤ J ^ n) (P : Ideal (BlowUp.blowUpChart J g)) [P.IsPrime] :
    K.map ((algebraMap (BlowUp.blowUpChart J g) (Localization.AtPrime P)).comp
        (algebraMap R (BlowUp.blowUpChart J g))) =
      (J.map ((algebraMap (BlowUp.blowUpChart J g) (Localization.AtPrime P)).comp
        (algebraMap R (BlowUp.blowUpChart J g)))) ^ n ↔
    ∃ a ∈ K, ∃ y : BlowUp.blowUpChart J g, (y : Localization.Away g) =
        IsLocalization.mk' (Localization.Away g) a (⟨g ^ n, n, rfl⟩ : Submonoid.powers g) ∧
      y ∉ P := by
  set f := algebraMap (BlowUp.blowUpChart J g) (Localization.AtPrime P) with hf
  set ψ := algebraMap R (BlowUp.blowUpChart J g) with hψ
  set G := f (ψ g) with hG
  have hJ : J.map (f.comp ψ) = Ideal.span {G} := by
    rw [← Ideal.map_map, BlowUp.blowUpChart_map_eq_span J hg, Ideal.map_span, Set.image_singleton]
  have hGnz : G ^ n ∈ nonZeroDivisors (Localization.AtPrime P) := by
    refine pow_mem ?_ n
    exact IsLocalization.map_nonZeroDivisors_le P.primeCompl (Localization.AtPrime P)
      (Submonoid.mem_map_of_mem _ (BlowUp.blowUpChart_algebraMap_mem_nonZeroDivisors J g))
  have hgen : ∀ a ∈ K, ∃ y : BlowUp.blowUpChart J g, (y : Localization.Away g) =
      IsLocalization.mk' (Localization.Away g) a (⟨g ^ n, n, rfl⟩ : Submonoid.powers g) ∧
      (f.comp ψ) a = G ^ n * f y := by
    intro a ha
    obtain ⟨y, hy1, hy2⟩ := genericFibre_g2_frac_exists J hg n (hK ha)
    refine ⟨y, hy1, ?_⟩
    rw [RingHom.comp_apply, hy2, map_mul, map_pow]
  rw [hJ, Ideal.span_singleton_pow]
  constructor
  · intro heq
    by_contra hcon
    push Not at hcon
    have hle : K.map (f.comp ψ) ≤ Ideal.span {G ^ n} * maximalIdeal (Localization.AtPrime P) := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      obtain ⟨y, hy1, hy2⟩ := hgen a ha
      rw [Ideal.mem_comap, hy2]
      refine Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) ?_
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P y).mpr (hcon a ha y hy1)
    have hmem : G ^ n ∈ Ideal.span {G ^ n} * maximalIdeal (Localization.AtPrime P) :=
      hle (heq ▸ Ideal.mem_span_singleton_self _)
    obtain ⟨b, hb, hbe⟩ := Ideal.mem_span_singleton_mul.mp hmem
    have h0 : G ^ n * (1 - b) = 0 := by rw [mul_sub, mul_one, hbe, sub_self]
    have h1 : 1 - b = 0 := (mem_nonZeroDivisors_iff.mp hGnz).1 _ h0
    have : b = 1 := (sub_eq_zero.mp h1).symm
    exact (maximalIdeal.isMaximal (Localization.AtPrime P)).ne_top
      ((Ideal.eq_top_iff_one _).mpr (this ▸ hb))
  · rintro ⟨a, ha, y, hy1, hyP⟩
    have hy2 : (f.comp ψ) a = G ^ n * f y := by
      obtain ⟨y', hy1', hy2'⟩ := hgen a ha
      have : y' = y := Subtype.ext (hy1'.trans hy1.symm)
      rw [hy2', this]
    have hu : IsUnit (f y) := (IsLocalization.AtPrime.isUnit_to_map_iff _ P y).mpr hyP
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro a' ha'
      obtain ⟨y', -, hy2'⟩ := hgen a' ha'
      rw [Ideal.mem_comap, hy2']
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      have : G ^ n = (f.comp ψ) a * ↑hu.unit⁻¹ := by
        rw [hy2, mul_assoc, IsUnit.mul_val_inv, mul_one]
      rw [SetLike.mem_coe, this]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha)

private theorem genericFibre_g2_J_le {R : Type u} [CommRing R] {r : ℕ} (st : AffineStage R r)
    (l : Fin r → ℤ) (j : Fin r) : st.J (l - Pi.single j 1) ≤ st.J l := by
  have h := st.J_mul (l - Pi.single j 1) (Pi.single j 1)
  rw [st.J_eq_top _ (Pi.single_nonneg.2 zero_le_one), Ideal.mul_top, sub_add_cancel] at h
  exact h

private theorem genericFibre_g2_J_pow {R : Type u} [CommRing R] {r : ℕ} (st : AffineStage R r)
    (c : ℕ) (hc : ∀ n : ℕ, 1 ≤ n → st.J ((n * c) • st.lam) = st.J (c • st.lam) ^ n) (n : ℕ) :
    st.J ((n * c) • st.lam) = st.J (c • st.lam) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [zero_mul, zero_smul, pow_zero, st.J_eq_top 0 le_rfl, Ideal.one_eq_top]
  · exact hc n hn

private theorem genericFibre_g2_tau_mem_iff {R : Type u} [CommRing R] [IsNoetherianRing R] {r : ℕ} (st : AffineStage R r)
    (hS2 : st.S2) (c : ℕ) (hc1 : 1 ≤ c)
    (hc : ∀ n : ℕ, 1 ≤ n → st.J ((n * c) • st.lam) = st.J (c • st.lam) ^ n)
    {g : R} (hg : g ∈ st.J (c • st.lam)) (q : Ideal st.algebra) [q.IsPrime] (hq : st.IsPoint q)
    (hg' : st.stageChartMonomial (c • st.lam) hg ∉ q) (hfree : degreeGroup q = ⊤)
    (P : Ideal (BlowUp.blowUpChart (st.J (c • st.lam)) g)) (hqP : st.StageChartLiesOver c g q P)
    (j : Fin r) :
    st.tauElem j ∈ q ↔ ∀ (n : ℕ) (a : R), a ∈ st.J ((n * c) • st.lam - Pi.single j 1) →
      ∀ y : BlowUp.blowUpChart (st.J (c • st.lam)) g, (y : Localization.Away g) =
        IsLocalization.mk' (Localization.Away g) a (⟨g ^ n, n, rfl⟩ : Submonoid.powers g) →
          y ∈ P := by
  have hprod : ∀ (n : ℕ) (a : R) (ha : a ∈ st.J ((n * c) • st.lam - Pi.single j 1)),
      st.stageChartMonomial ((n * c) • st.lam) (genericFibre_g2_J_le st _ j ha) =
        st.tauElem j * st.stageChartMonomial ((n * c) • st.lam - Pi.single j 1) ha := by
    intro n a ha
    apply Subtype.ext
    simp only [AffineStage.stageChartMonomial, AffineStage.tauElem, Subalgebra.coe_mul, Laurent.tau,
      Laurent.monomial, AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1
    abel
  constructor
  · intro hτ n a ha y hy
    refine (hqP n a (genericFibre_g2_J_le st _ j ha) y hy).1 ?_
    rw [hprod n a ha]
    exact Ideal.mul_mem_right _ _ hτ
  · intro H
    by_contra hτ
    obtain ⟨n, s, hs, hsq⟩ :=
      st.stageChart_exists_homogeneous_not_mem hS2 c hc1 hg q hq hg' hfree (-Pi.single j 1)
    have hdeg : -Pi.single j 1 + (n * c) • st.lam = (n * c) • st.lam - Pi.single j 1 := by abel
    rw [hdeg] at hs
    have hs' := st.stageChart_eq_monomial s hs
    have ha : (s : Laurent R r).coeff ((n * c) • st.lam - Pi.single j 1) ∈
        st.J ((n * c) • st.lam - Pi.single j 1) := s.2 _
    have ha' : (s : Laurent R r).coeff ((n * c) • st.lam - Pi.single j 1) ∈
        st.J (c • st.lam) ^ n := by
      rw [← genericFibre_g2_J_pow st c hc n]
      exact genericFibre_g2_J_le st _ j ha
    obtain ⟨y, hy1, -⟩ := genericFibre_g2_frac_exists (st.J (c • st.lam)) hg n ha'
    have hyP := H n _ ha y hy1
    have hmem := (hqP n _ (genericFibre_g2_J_le st _ j ha) y hy1).2 hyP
    rw [hprod n _ ha] at hmem
    rcases Ideal.IsPrime.mem_or_mem ‹_› hmem with h | h
    · exact hτ h
    · exact hsq (hs' ▸ h)

set_option maxHeartbeats 1000000 in
private theorem genericFibre_g2_stalk_crit {Y W : Scheme.{u}} {π : W ⟶ Y} {U : Y.Opens}
    (hU : IsAffineOpen U) (Jt K : Y.IdealSheafData) {g : Γ(Y, U)} (hg : g ∈ Jt.ideal ⟨U, hU⟩)
    (n : ℕ) (hK : K.ideal ⟨U, hU⟩ ≤ Jt.ideal ⟨U, hU⟩ ^ n)
    (ιg : Spec (CommRingCat.of (BlowUp.blowUpChart (Jt.ideal ⟨U, hU⟩) g)) ⟶ W) [IsOpenImmersion ιg]
    (hιπ : ιg ≫ π = Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U)
      (BlowUp.blowUpChart (Jt.ideal ⟨U, hU⟩) g))) ≫ hU.fromSpec)
    (P : PrimeSpectrum (BlowUp.blowUpChart (Jt.ideal ⟨U, hU⟩) g)) :
    genericFibre_g2_stalkIdeal (inverseImageIdeal K π) (ιg.base (P : Spec (CommRingCat.of (BlowUp.blowUpChart (Jt.ideal ⟨U, hU⟩) g)))) =
        genericFibre_g2_stalkIdeal (inverseImageIdeal Jt π) (ιg.base (P : Spec (CommRingCat.of (BlowUp.blowUpChart (Jt.ideal ⟨U, hU⟩) g)))) ^ n ↔
      ∃ a ∈ K.ideal ⟨U, hU⟩, ∃ y : BlowUp.blowUpChart (Jt.ideal ⟨U, hU⟩) g,
        (y : Localization.Away g) =
          IsLocalization.mk' (Localization.Away g) a (⟨g ^ n, n, rfl⟩ : Submonoid.powers g) ∧
        y ∉ P.asIdeal := by
  obtain ⟨E, hE⟩ : ∃ E, E = (Spec.stalkIso (CommRingCat.of (BlowUp.blowUpChart (Jt.ideal ⟨U, hU⟩) g)) P).hom.hom.comp
      (ιg.stalkMap (P : Spec (CommRingCat.of (BlowUp.blowUpChart (Jt.ideal ⟨U, hU⟩) g)))).hom := ⟨_, rfl⟩
  have hiso : IsIso (ιg.stalkMap (P : Spec (CommRingCat.of (BlowUp.blowUpChart (Jt.ideal ⟨U, hU⟩) g)))) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 _
  have hbij : Function.Bijective E := hE ▸
    (ConcreteCategory.bijective_of_isIso (Spec.stalkIso (CommRingCat.of (BlowUp.blowUpChart (Jt.ideal ⟨U, hU⟩) g)) P).hom).comp
      (ConcreteCategory.bijective_of_isIso (ιg.stalkMap (P : Spec (CommRingCat.of (BlowUp.blowUpChart (Jt.ideal ⟨U, hU⟩) g)))))
  have hinj : ∀ I I' : Ideal (W.presheaf.stalk (ιg.base (P : Spec (CommRingCat.of (BlowUp.blowUpChart (Jt.ideal ⟨U, hU⟩) g))))),
      Ideal.map E I = Ideal.map E I' → I = I' := by
    intro I I' h
    calc I = Ideal.comap E (Ideal.map E I) := (Ideal.comap_map_of_bijective E hbij).symm
      _ = Ideal.comap E (Ideal.map E I') := congrArg (Ideal.comap E) h
      _ = I' := Ideal.comap_map_of_bijective E hbij
  have hc := @genericFibre_g2_chart_crit _ _ (Jt.ideal ⟨U, hU⟩) (K.ideal ⟨U, hU⟩) g hg n hK P.asIdeal
    P.isPrime
  refine Iff.trans ?_ hc
  have h1 := genericFibre_g2_chart_stalkIdeal hU _ ιg hιπ P K
  have h2 := genericFibre_g2_chart_stalkIdeal hU _ ιg hιπ P Jt
  rw [← hE] at h1 h2
  constructor
  · intro h
    refine h1.symm.trans ?_
    rw [h, Ideal.map_pow]
    exact congrArg (· ^ n) h2
  · intro h
    apply hinj
    rw [Ideal.map_pow]
    exact h1.trans (h.trans (congrArg (· ^ n) h2.symm))

private theorem genericFibre_g2_map_vanishingIdeal {S T : Type u} [CommRing S] [CommRing T]
    (E : S →+* T) (hE : Function.Bijective E) (s : Set (PrimeSpectrum S)) :
    Ideal.map E (PrimeSpectrum.vanishingIdeal s) =
      PrimeSpectrum.vanishingIdeal (PrimeSpectrum.comap E ⁻¹' s) := by
  let e := RingEquiv.ofBijective E hE
  have he : ∀ x, e x = E x := fun _ => rfl
  ext x
  rw [PrimeSpectrum.mem_vanishingIdeal]
  constructor
  · intro hx p hp
    have h1 : Ideal.map E (PrimeSpectrum.vanishingIdeal s) ≤ p.asIdeal := by
      rw [Ideal.map_le_iff_le_comap]
      intro y hy
      exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp hy _ hp
    exact h1 hx
  · intro hx
    have hsurj := hE.2
    have hx' : e.symm x ∈ PrimeSpectrum.vanishingIdeal s := by
      rw [PrimeSpectrum.mem_vanishingIdeal]
      intro p hp
      let p' : PrimeSpectrum T := PrimeSpectrum.comap e.symm.toRingHom p
      have hp' : PrimeSpectrum.comap E p' ∈ s := by
        have : PrimeSpectrum.comap E p' = p := by
          ext y
          change E y ∈ Ideal.comap e.symm.toRingHom p.asIdeal ↔ y ∈ p.asIdeal
          rw [Ideal.mem_comap]
          change e.symm (E y) ∈ p.asIdeal ↔ _
          rw [← he, e.symm_apply_apply]
        rw [this]
        exact hp
      have := hx p' hp'
      exact this
    have := Ideal.mem_map_of_mem E hx'
    rwa [← he, e.apply_symm_apply] at this

private theorem genericFibre_g2_span_isPrime {B : Type u} [CommRing B] [IsRegularLocalRing B]
    (t : B) (ht : t ∈ maximalIdeal B)
    (hind : ∀ a : B, a * t ∈ maximalIdeal B ^ 2 → a ∈ maximalIdeal B) :
    (Ideal.span {t}).IsPrime := by
  have h := (regularQuotient_of_independent (ι := Unit) (fun _ => t) (fun _ => ht)
    (fun a ha _ => hind (a ()) (by simpa using ha))).1
  have hrange : Set.range (fun _ : Unit => t) = {t} := Set.range_const
  rw [hrange] at h
  have := IsRegularLocalRing.isDomain (B ⧸ Ideal.span {t})
  exact (Ideal.Quotient.isDomain_iff_prime _).mp this

set_option backward.isDefEq.respectTransparency false in
private theorem genericFibre_g2_clause1 {W : Scheme.{u}} {A : CommRingCat.{u}} (ιg : Spec A ⟶ W)
    [IsOpenImmersion ιg] (P : PrimeSpectrum A) (Cj : Set W) (hCj : IsClosed Cj) (z : A)
    (hcrit : ∀ P' : PrimeSpectrum A, P' ≤ P → (ιg.base (P' : Spec A) ∈ Cj ↔ z ∈ P'.asIdeal))
    (hprime : (Ideal.span {algebraMap A (Localization.AtPrime P.asIdeal) z}).IsPrime)
    (V : W.affineOpens) (hV : ιg.base (P : Spec A) ∈ (V : W.Opens)) :
    Ideal.map ((Spec.stalkIso A P).hom.hom.comp (ιg.stalkMap (P : Spec A)).hom)
        (Ideal.map (W.presheaf.germ V _ hV).hom
          ((Scheme.IdealSheafData.vanishingIdeal ⟨Cj, hCj⟩).ideal V)) =
      Ideal.span {algebraMap A (Localization.AtPrime P.asIdeal) z} := by
  have : IsIso (ιg.stalkMap (P : Spec A)) := (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 _
  have hbij : Function.Bijective ((Spec.stalkIso A P).hom.hom.comp (ιg.stalkMap (P : Spec A)).hom) :=
    (ConcreteCategory.bijective_of_isIso (Spec.stalkIso A P).hom).comp
      (ConcreteCategory.bijective_of_isIso (ιg.stalkMap (P : Spec A)))
  rw [genericFibre_g2_map_germ_vanishingIdeal, genericFibre_g2_map_vanishingIdeal _ hbij]
  have hset : PrimeSpectrum.comap ((Spec.stalkIso A P).hom.hom.comp (ιg.stalkMap (P : Spec A)).hom) ⁻¹'
      ((W.fromSpecStalk (ιg.base (P : Spec A))).base ⁻¹' Cj) =
      PrimeSpectrum.zeroLocus {algebraMap A (Localization.AtPrime P.asIdeal) z} := by
    ext p'
    rw [Set.mem_preimage, Set.mem_preimage, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
    have hD := congrArg (fun f => f.base p') (genericFibre_g2_chart_fromSpecStalk ιg P)
    refine (Iff.of_eq (congrArg (· ∈ Cj) hD)).trans ?_
    have hle : PrimeSpectrum.comap (algebraMap A (Localization.AtPrime P.asIdeal)) p' ≤ P := by
      change Ideal.comap _ p'.asIdeal ≤ P.asIdeal
      calc Ideal.comap _ p'.asIdeal ≤ Ideal.comap (algebraMap A (Localization.AtPrime P.asIdeal))
            (maximalIdeal (Localization.AtPrime P.asIdeal)) :=
            Ideal.comap_mono (IsLocalRing.le_maximalIdeal p'.isPrime.ne_top)
        _ = P.asIdeal := Localization.AtPrime.under_maximalIdeal
    exact hcrit _ hle
  refine (congrArg PrimeSpectrum.vanishingIdeal hset).trans ?_
  rw [← PrimeSpectrum.zeroLocus_span, PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical,
    hprime.radical]

private theorem genericFibre_g2_clause2 {O B Q : Type u} [CommRing O] [CommRing B] [CommRing Q]
    [IsLocalRing O] [IsLocalRing B] [IsLocalRing Q] (E : O ≃+* B) (φ : B →+* Q) [IsLocalHom φ]
    {r : ℕ} (F G : Finset (Fin r)) (hFG : ∀ k, k ∈ F ↔ k ∈ G) (zB : Fin r → B) (τ : Fin r → Q)
    (u : Fin r → Qˣ) (hzu : ∀ k, τ k = φ (zB k) * u k)
    (hind : ∀ b : Fin r → Q, ∑ k ∈ G, b k * τ k ∈ maximalIdeal Q ^ 2 → ∀ k ∈ G, b k ∈ maximalIdeal Q)
    (a : Fin r → O) (ha : ∑ k ∈ F, a k * E.symm (zB k) ∈ maximalIdeal O ^ 2) (j : Fin r) (hj : j ∈ G) :
    a j ∈ maximalIdeal O := by
  have hFG' : F = G := Finset.ext hFG
  subst hFG'
  have hψm : ∀ x, φ (E x) ∈ maximalIdeal Q ↔ x ∈ maximalIdeal O := by
    intro x
    simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rw [not_iff_not, isUnit_map_iff φ, isUnit_map_iff E]
  have hle2 : Ideal.map (φ.comp E.toRingHom) (maximalIdeal O ^ 2) ≤ maximalIdeal Q ^ 2 := by
    rw [Ideal.map_pow, pow_two, pow_two]
    have hm : Ideal.map (φ.comp E.toRingHom) (maximalIdeal O) ≤ maximalIdeal Q :=
      Ideal.map_le_iff_le_comap.mpr fun x hx => (hψm x).2 hx
    exact Ideal.mul_mono hm hm
  have hsum := hle2 (Ideal.mem_map_of_mem (φ.comp E.toRingHom) ha)
  rw [map_sum] at hsum
  have hterm : ∀ k, (φ.comp E.toRingHom) (a k * E.symm (zB k)) =
      (φ (E (a k)) * ↑(u k)⁻¹) * τ k := by
    intro k
    rw [RingHom.comp_apply, map_mul, map_mul, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply, hzu k, mul_comm (φ (zB k)) (↑(u k) : Q), ← mul_assoc,
      mul_assoc (φ (E (a k))), Units.inv_mul, mul_one]
  simp only [hterm] at hsum
  have h3 := hind (fun k => φ (E (a k)) * ↑(u k)⁻¹) hsum j hj
  have h4 : φ (E (a j)) ∈ maximalIdeal Q := by
    have := Ideal.mul_mem_right (↑(u j) : Q) _ h3
    rwa [mul_assoc, Units.inv_mul, mul_one] at this
  exact (hψm _).1 h4

private theorem genericFibre_g2_mem_primesIn_iff {Y : Scheme.{u}} (U₀ : Set Y) {U : Y.Opens}
    (hU : IsAffineOpen U) (Q : PrimeSpectrum Γ(Y, U)) :
    Q.asIdeal ∈ primesIn U₀ ⟨U, hU⟩ ↔ hU.fromSpec.base (Q : Spec Γ(Y, U)) ∈ U₀ := by
  have hmem : hU.fromSpec.base (Q : Spec Γ(Y, U)) ∈ (U : Set Y) :=
    (IsAffineOpen.range_fromSpec hU).le ⟨_, rfl⟩
  have hQ : hU.primeIdealOf ⟨_, hmem⟩ = Q :=
    hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf ⟨_, hmem⟩)
  constructor
  · rintro ⟨x, hx, hxQ⟩
    have : hU.primeIdealOf x = Q := PrimeSpectrum.ext hxQ
    rw [← this]
    convert hx using 1
    exact IsAffineOpen.fromSpec_primeIdealOf _ x
  · intro h
    exact ⟨⟨_, hmem⟩, h, congrArg PrimeSpectrum.asIdeal hQ⟩

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
private theorem genericFibre_g2_boundary_chart {Y W : Scheme.{u}} {π : W ⟶ Y} (UY : Y.Opens)
    (U : Y.affineOpens) [IsNoetherianRing Γ(Y, U)] {r : ℕ} (st : AffineStage Γ(Y, U) r)
    (hS1 : st.S1) (hS2 : st.S2) (hS3 : st.S3) (hS4 : st.S4 (primesIn (UY : Set Y) U))
    (hS6 : st.S6) (II : Ideal Γ(Y, U)) (hS7 : st.S7 II) (hfree : st.IsFree)
    (hZ : ∀ (x : Ideal Γ(Y, U)) [x.IsPrime],
      (x ∈ primesIn (UY : Set Y) U ↔ IsRegularLocalRing (Localization.AtPrime x) ∧ ¬ II ≤ x))
    (c : ℕ) (hc1 : 1 ≤ c)
    (hc : ∀ n : ℕ, 1 ≤ n → st.J ((n * c) • st.lam) = st.J (c • st.lam) ^ n)
    {g : Γ(Y, U)} (hg : g ∈ st.J (c • st.lam))
    (ιg : Spec (CommRingCat.of (BlowUp.blowUpChart (st.J (c • st.lam)) g)) ⟶ W) [IsOpenImmersion ιg]
    (hιπ : ιg ≫ π = Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U)
      (BlowUp.blowUpChart (st.J (c • st.lam)) g))) ≫ U.2.fromSpec)
    (C : Fin r → Set W) (hCc : ∀ j, IsClosed (C j))
    (hC : ∀ (j : Fin r) (P'' : PrimeSpectrum (BlowUp.blowUpChart (st.J (c • st.lam)) g)),
      ιg.base (P'' : Spec (CommRingCat.of (BlowUp.blowUpChart (st.J (c • st.lam)) g))) ∈ C j ↔
        ∀ (n : ℕ) (a : Γ(Y, U)), a ∈ st.J ((n * c) • st.lam - Pi.single j 1) →
          ∀ y : BlowUp.blowUpChart (st.J (c • st.lam)) g, (y : Localization.Away g) =
            IsLocalization.mk' (Localization.Away g) a (⟨g ^ n, n, rfl⟩ : Submonoid.powers g) →
              y ∈ P''.asIdeal)
    (P : PrimeSpectrum (BlowUp.blowUpChart (st.J (c • st.lam)) g))
    (hreg : IsRegularLocalRing (W.presheaf.stalk
      (ιg.base (P : Spec (CommRingCat.of (BlowUp.blowUpChart (st.J (c • st.lam)) g)))))) :
    boundaryGoodAt (π ⁻¹ᵁ UY) (fun j => Scheme.IdealSheafData.vanishingIdeal ⟨C j, hCc j⟩)
      (ιg.base (P : Spec (CommRingCat.of (BlowUp.blowUpChart (st.J (c • st.lam)) g)))) := by
  have := stageChart_isNoetherianRing (st.J (c • st.lam)) g
  have := st.stageChart_isNoetherianRing_algebra hS1
  have hPp : P.asIdeal.IsPrime := P.isPrime
  obtain ⟨q, hq, hg', hqP⟩ := st.stageChart_exists_liesOver hS1 hS2 hS3 c hc1 hc hg P.asIdeal
  have : q.IsPrime := hq.1
  obtain ⟨φ, hφl, hφf, hφm, hφz⟩ :=
    st.stageChart_localHom hS1 hS2 hS3 hfree c hc1 hc hg P.asIdeal q hq hg' hqP
  choose zc u hzu hzmem using fun j => hφz (Pi.single j 1) (st.tauElem j)
    (Laurent.monomial_isHomogeneousOfDegree _ _)

  have crit : ∀ (j : Fin r) (P' : PrimeSpectrum (BlowUp.blowUpChart (st.J (c • st.lam)) g)),
      P' ≤ P → (ιg.base (P' : Spec (CommRingCat.of (BlowUp.blowUpChart (st.J (c • st.lam)) g))) ∈ C j ↔
        zc j ∈ P'.asIdeal) := by
    intro j P' hle
    have hP'p : P'.asIdeal.IsPrime := P'.isPrime
    obtain ⟨q', hq', hq'q, hg'', hq'P', -⟩ :=
      st.stageChart_generization hS1 hS2 hS3 hfree c hc1 hc hg P.asIdeal q hq hg' hqP P'.asIdeal hle
    have : q'.IsPrime := hq'.1
    exact (hC j P').trans ((genericFibre_g2_tau_mem_iff st hS2 c hc1 hc hg q' hq' hg''
      (hfree q' hq') P'.asIdeal hq'P' j).symm.trans
      (hzmem j q' P'.asIdeal hq' hq'q hg'' hP'p hle hq'P'))
  have hsupp : ∀ (j : Fin r) (x : W),
      x ∈ (Scheme.IdealSheafData.vanishingIdeal ⟨C j, hCc j⟩).support ↔ x ∈ C j := fun j x => by
    change x ∈ ((Scheme.IdealSheafData.vanishingIdeal ⟨C j, hCc j⟩).support : Set W) ↔ _
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hmemU : ∀ P' : PrimeSpectrum (BlowUp.blowUpChart (st.J (c • st.lam)) g),
      ιg.base (P' : Spec (CommRingCat.of (BlowUp.blowUpChart (st.J (c • st.lam)) g))) ∈ π ⁻¹ᵁ UY ↔
        P'.asIdeal.comap (algebraMap Γ(Y, U) (BlowUp.blowUpChart (st.J (c • st.lam)) g)) ∈
          primesIn (UY : Set Y) U := by
    intro P'
    have h1 : π.base (ιg.base (P' : Spec (CommRingCat.of (BlowUp.blowUpChart (st.J (c • st.lam)) g)))) =
        U.2.fromSpec.base ((Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U)
          (BlowUp.blowUpChart (st.J (c • st.lam)) g)))).base P') :=
      congrArg (fun f => f.base P') hιπ
    change π.base _ ∈ UY ↔ _
    rw [h1]
    exact (genericFibre_g2_mem_primesIn_iff (UY : Set Y) U.2 _).symm
  refine ⟨hreg, ?_, fun w' hw' => ?_⟩
  · have hiso : IsIso (ιg.stalkMap (P : Spec (CommRingCat.of (BlowUp.blowUpChart (st.J (c • st.lam)) g)))) :=
      (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 _
    obtain ⟨E, hE⟩ : ∃ E, E = (Spec.stalkIso (CommRingCat.of (BlowUp.blowUpChart (st.J (c • st.lam)) g))
        P).hom.hom.comp (ιg.stalkMap (P : Spec (CommRingCat.of
          (BlowUp.blowUpChart (st.J (c • st.lam)) g)))).hom := ⟨_, rfl⟩
    have hbij : Function.Bijective E := hE ▸
      (ConcreteCategory.bijective_of_isIso (Spec.stalkIso (CommRingCat.of
        (BlowUp.blowUpChart (st.J (c • st.lam)) g)) P).hom).comp
        (ConcreteCategory.bijective_of_isIso (ιg.stalkMap (P : Spec (CommRingCat.of
          (BlowUp.blowUpChart (st.J (c • st.lam)) g)))))
    let e := RingEquiv.ofBijective E hbij
    have he : ∀ x, e x = E x := fun _ => rfl
    have hinj : ∀ I I' : Ideal (W.presheaf.stalk (ιg.base (P : Spec (CommRingCat.of
        (BlowUp.blowUpChart (st.J (c • st.lam)) g))))), Ideal.map E I = Ideal.map E I' → I = I' := by
      intro I I' h
      calc I = Ideal.comap E (Ideal.map E I) := (Ideal.comap_map_of_bijective E hbij).symm
        _ = Ideal.comap E (Ideal.map E I') := congrArg (Ideal.comap E) h
        _ = I' := Ideal.comap_map_of_bijective E hbij
    have hτq : ∀ j, ιg.base (P : Spec (CommRingCat.of (BlowUp.blowUpChart (st.J (c • st.lam)) g))) ∈
        C j ↔ st.tauElem j ∈ q := fun j => (hC j P).trans (genericFibre_g2_tau_mem_iff st hS2 c hc1 hc
          hg q hq hg' (hfree q hq) P.asIdeal hqP j).symm
    obtain ⟨hregq, hindq⟩ := hS6 q hq
    have hprime : ∀ j, st.tauElem j ∈ q → (Ideal.span {(algebraMap (BlowUp.blowUpChart (st.J (c • st.lam)) g)
        (Localization.AtPrime P.asIdeal) (zc j))}).IsPrime := by
      intro j hτ
      let := φ.toAlgebra
      have : Module.Flat (Localization.AtPrime P.asIdeal) (Localization.AtPrime q) := hφf
      have : IsLocalHom (algebraMap (Localization.AtPrime P.asIdeal) (Localization.AtPrime q)) := hφl
      have : Module.FaithfullyFlat (Localization.AtPrime P.asIdeal) (Localization.AtPrime q) :=
        Module.FaithfullyFlat.of_flat_of_isLocalHom
      have h1 : Ideal.map φ (Ideal.span {(algebraMap (BlowUp.blowUpChart (st.J (c • st.lam)) g)
          (Localization.AtPrime P.asIdeal) (zc j))}) =
          Ideal.span {algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)} := by
        rw [Ideal.map_span, Set.image_singleton, hzu j, Ideal.span_singleton_mul_right_unit (u j).isUnit]
      have h2 := Ideal.comap_map_eq_self_of_faithfullyFlat (B := Localization.AtPrime q)
        (Ideal.span {(algebraMap (BlowUp.blowUpChart (st.J (c • st.lam)) g)
          (Localization.AtPrime P.asIdeal) (zc j))})
      have hτm : algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) ∈
          maximalIdeal (Localization.AtPrime q) :=
        (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q _).mpr hτ
      have hp : (Ideal.span {algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)}).IsPrime := by
        refine genericFibre_g2_span_isPrime _ hτm fun a ha => ?_
        have h3 := hindq (fun k => if k = j then a else 0) ?_ j hτ
        · simpa using h3
        · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ,
            true_and, if_pos hτ]
          exact ha
      rw [← h2]
      exact Ideal.IsPrime.comap (hK := h1 ▸ hp) _
    refine ⟨fun j => e.symm (algebraMap (BlowUp.blowUpChart (st.J (c • st.lam)) g)
      (Localization.AtPrime P.asIdeal) (zc j)), fun j hj V hV => ?_, fun a ha j hj => ?_⟩
    · have hjC : ιg.base (P : Spec (CommRingCat.of (BlowUp.blowUpChart (st.J (c • st.lam)) g))) ∈ C j :=
        (hsupp j _).1 hj
      have k := genericFibre_g2_clause1 ιg P (C j) (hCc j) (zc j) (fun P' hle => crit j P' hle)
        (hprime j ((hτq j).1 hjC)) V hV
      rw [← hE] at k
      apply hinj
      refine k.trans ?_
      rw [Ideal.map_span, Set.image_singleton]
      exact congrArg (fun t => Ideal.span {t}) ((he _).symm.trans (e.apply_symm_apply _)).symm
    · have hτj : st.tauElem j ∈ q := (hτq j).1 ((hsupp j _).1 hj)
      have := hφl
      refine genericFibre_g2_clause2 e φ _ (Finset.univ.filter (fun k => st.tauElem k ∈ q)) ?_
        (fun k => algebraMap (BlowUp.blowUpChart (st.J (c • st.lam)) g)
          (Localization.AtPrime P.asIdeal) (zc k))
        (fun k => algebraMap st.algebra (Localization.AtPrime q) (st.tauElem k)) u hzu ?_ a ha j ?_
      · intro k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hsupp k _).trans (hτq k)
      · intro b hb k hk
        exact hindq b hb k (Finset.mem_filter.mp hk).2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτj⟩
  · obtain ⟨P', hP'le, rfl⟩ := BlowUp.exists_le_of_specializes_isOpenImmersion ιg P w' hw'
    have hP'p : P'.asIdeal.IsPrime := P'.isPrime
    obtain ⟨q', hq', hq'q, hg'', hq'P', hcomap⟩ :=
      st.stageChart_generization hS1 hS2 hS3 hfree c hc1 hc hg P.asIdeal q hq hg' hqP P'.asIdeal hP'le
    have : q'.IsPrime := hq'.1
    have hτ : ∀ j, ιg.base (P' : Spec (CommRingCat.of (BlowUp.blowUpChart (st.J (c • st.lam)) g))) ∈ C j ↔
        st.tauElem j ∈ q' := fun j => (hC j P').trans (genericFibre_g2_tau_mem_iff st hS2 c hc1 hc hg
          q' hq' hg'' (hfree q' hq') P'.asIdeal hq'P' j).symm
    rw [hmemU P', ← hcomap]
    constructor
    · intro hZq j hj
      exact st.stageChart_tau_not_mem _ hS4 q' hZq j ((hτ j).1 ((hsupp j _).1 hj))
    · intro h
      exact st.stageChart_comap_mem_of_tau_not_mem hS1 hS6 II hS7 _ hZ q' hq'
        fun j hj => h j ((hsupp j _).2 ((hτ j).2 hj))

set_option maxHeartbeats 4000000 in

theorem genericFibre_boundary_of_isLast {d : ℕ} {Y : Scheme.{u}} (hY : ExcellentHypotheses d Y)
    (UY : Y.Opens) (IY : Y.IdealSheafData)
    (hUY : ∀ y, y ∈ UY ↔ IsRegularLocalRing (Y.presheaf.stalk y) ∧ y ∉ IY.support)
    (st : Stage Y) (hst : st.IsLast (UY : Set Y) IY) (c : ℕ) (hc1 : 1 ≤ c)
    (hc : ∀ n : ℕ, 1 ≤ n → st.J ((n * c) • st.lam) = st.J (c • st.lam) ^ n)
    {W : Scheme.{u}} {π : W ⟶ Y} (hπ : IsBlowUp (st.J (c • st.lam) * IY) π) :
    ∃ (m : ℕ) (H : Fin m → W.IdealSheafData), ∀ w : W, boundaryGoodAt (π ⁻¹ᵁ UY) H w := by
  have hnoeth : ∀ U : Y.affineOpens, IsNoetherianRing Γ(Y, U) := fun U =>
    Excellent.isNoetherianRing_affineOpen_of_excellent hY.2.2.1 U
  have hc' : ∀ U : Y.affineOpens, ∀ n : ℕ, 1 ≤ n →
      (st.affine U).J ((n * c) • (st.affine U).lam) =
        (st.affine U).J (c • (st.affine U).lam) ^ n := fun U n hn => by
    change (st.J ((n * c) • st.lam)).ideal U = (st.J (c • st.lam)).ideal U ^ n
    rw [hc n hn, Scheme.IdealSheafData.ideal_pow]
    rfl
  have hπJ : IsBlowUp (st.J (c • st.lam)) π := by
    obtain ⟨W', π', hπ'⟩ := BlowUp.exists_isBlowUp (st.J (c • st.lam))
    have hI' : IsEffectiveCartier (inverseImageIdeal IY π') :=
      BlowUp.isEffectiveCartier_of_charts hπ' IY fun U g P hP => by
        have := hnoeth U
        obtain ⟨h1, h2, h3, h4, h6, h7, h8⟩ := hst.1 U
        exact BlowUp.AffineStage.chart_principal (st.affine U) h1 h2 h3 _ h4 h6 (IY.ideal U) h7 h8
          (hst.2 U) c hc1 (hc' U) g.2 P (hP := hP)
    obtain ⟨e, he⟩ := BlowUp.isBlowUp_unique hπ (genericFibre_isBlowUp_mul hπ' hI')
    rw [← he]
    exact BlowUp.isBlowUp_iso_comp hπ' e
  have hreg : IsRegularScheme W := (BlowUp.regular_snc_of_charts hπJ UY fun U g P hP => by
      have := hnoeth U
      obtain ⟨h1, h2, h3, h4, h6, h7, -⟩ := hst.1 U
      exact BlowUp.AffineStage.chart_regular_snc (st.affine U) h1 h2 h3 _ h4 h6 (IY.ideal U) h7
        (hst.2 U) (fun x _ => BlowUp.mem_primesIn_iff IY UY hUY U x) c hc1 (hc' U) g.2 P
        (hP := hP)).1
  let C : Fin st.r → Set W := fun j => {w | ∀ n : ℕ,
    genericFibre_g2_stalkIdeal (inverseImageIdeal (st.J ((n * c) • st.lam - Pi.single j 1)) π) w ≠
      genericFibre_g2_stalkIdeal (inverseImageIdeal (st.J (c • st.lam)) π) w ^ n}
  have hchart : ∀ w : W, ∃ (U : Y.affineOpens) (g : (st.J (c • st.lam)).ideal U)
      (ιg : Spec (CommRingCat.of (BlowUp.blowUpChart ((st.J (c • st.lam)).ideal U) (g : Γ(Y, U)))) ⟶ W),
      IsOpenImmersion ιg ∧ ιg ≫ π = Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U)
        (BlowUp.blowUpChart ((st.J (c • st.lam)).ideal U) (g : Γ(Y, U))))) ≫ U.2.fromSpec ∧
      ∃ P : PrimeSpectrum (BlowUp.blowUpChart ((st.J (c • st.lam)).ideal U) (g : Γ(Y, U))),
        ιg.base (P : Spec (CommRingCat.of (BlowUp.blowUpChart ((st.J (c • st.lam)).ideal U)
          (g : Γ(Y, U))))) = w := by
    intro w
    obtain ⟨V, hV, hxV, -⟩ :=
      exists_isAffineOpen_mem_and_subset (x := π.base w) (U := (⊤ : Y.Opens)) trivial
    let U : Y.affineOpens := ⟨V, hV⟩
    obtain ⟨ι, hι, hιπ, hcov⟩ := BlowUp.isBlowUp_charts hπJ U
    have hw : w ∈ π ⁻¹ᵁ (U : Y.Opens) := hxV
    rw [← hcov Set.univ (by rw [Set.image_univ, Subtype.range_coe, Ideal.span_eq])] at hw
    simp only [TopologicalSpace.Opens.mem_iSup] at hw
    obtain ⟨g, -, P, hP⟩ := hw
    exact ⟨U, g, ι g, hι g, hιπ g, P, hP⟩
  have hCcrit : ∀ (U : Y.affineOpens) (g : (st.J (c • st.lam)).ideal U)
      (ιg : Spec (CommRingCat.of (BlowUp.blowUpChart ((st.J (c • st.lam)).ideal U) (g : Γ(Y, U)))) ⟶ W)
      [IsOpenImmersion ιg], ιg ≫ π = Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U)
        (BlowUp.blowUpChart ((st.J (c • st.lam)).ideal U) (g : Γ(Y, U))))) ≫ U.2.fromSpec →
      ∀ (j : Fin st.r) (P'' : PrimeSpectrum (BlowUp.blowUpChart ((st.J (c • st.lam)).ideal U) (g : Γ(Y, U)))),
        ιg.base (P'' : Spec (CommRingCat.of (BlowUp.blowUpChart ((st.J (c • st.lam)).ideal U)
          (g : Γ(Y, U))))) ∈ C j ↔
        ∀ (n : ℕ) (a : Γ(Y, U)), a ∈ (st.affine U).J ((n * c) • (st.affine U).lam - Pi.single j 1) →
          ∀ y : BlowUp.blowUpChart ((st.J (c • st.lam)).ideal U) (g : Γ(Y, U)),
            (y : Localization.Away (g : Γ(Y, U))) =
              IsLocalization.mk' (Localization.Away (g : Γ(Y, U))) a
                (⟨(g : Γ(Y, U)) ^ n, n, rfl⟩ : Submonoid.powers (g : Γ(Y, U))) →
            y ∈ P''.asIdeal := by
    intro U g ιg _ hιπ j P''
    refine forall_congr' fun n => ?_
    have hK : (st.J ((n * c) • st.lam - Pi.single j 1)).ideal U ≤ (st.J (c • st.lam)).ideal U ^ n :=
      (genericFibre_g2_J_le (st.affine U) _ j).trans (genericFibre_g2_J_pow (st.affine U) c (hc' U) n).le
    have key := genericFibre_g2_stalk_crit U.2 (st.J (c • st.lam)) (st.J ((n * c) • st.lam - Pi.single j 1))
      g.2 n hK ιg hιπ P''
    rw [Ne, key]
    simp only [not_exists, not_and, not_not]
    exact Iff.rfl
  have hCc : ∀ j, IsClosed (C j) := by
    intro j
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro w hw
    obtain ⟨U, g, ιg, hιg, hιπ, P, rfl⟩ := hchart w
    have := hιg
    have hcrit := hCcrit U g ιg hιπ j
    have hw' := (not_congr (hcrit P)).1 hw
    push Not at hw'
    obtain ⟨n, a, ha, y, hy, hyP⟩ := hw'
    let S : Set (Spec (CommRingCat.of (BlowUp.blowUpChart ((st.J (c • st.lam)).ideal U)
      (g : Γ(Y, U))))) := {x | y ∉ PrimeSpectrum.asIdeal x}
    have hSo : IsOpen S := (PrimeSpectrum.basicOpen y).isOpen
    have hPS : (P : Spec (CommRingCat.of (BlowUp.blowUpChart ((st.J (c • st.lam)).ideal U)
      (g : Γ(Y, U))))) ∈ S := hyP
    refine ⟨ιg.base '' S, ?_, ιg.isOpenEmbedding.isOpenMap _ hSo, ⟨_, hPS, rfl⟩⟩
    rintro _ ⟨P'', hP'', rfl⟩ hC''
    exact hP'' ((hcrit P'').1 hC'' n a ha y hy)
  refine ⟨st.r, fun j => Scheme.IdealSheafData.vanishingIdeal ⟨C j, hCc j⟩, fun w => ?_⟩
  obtain ⟨U, g, ιg, hιg, hιπ, P, rfl⟩ := hchart w
  have := hιg
  have : IsOpenImmersion (ιg : Spec (CommRingCat.of (BlowUp.blowUpChart
    ((st.affine U).J (c • (st.affine U).lam)) (g : Γ(Y, U)))) ⟶ W) := hιg
  have := hnoeth U
  obtain ⟨h1, h2, h3, h4, h6, h7, -⟩ := hst.1 U
  exact @genericFibre_g2_boundary_chart Y W π UY U _ st.r (st.affine U) h1 h2 h3 h4 h6 (IY.ideal U) h7
    (hst.2 U) (fun x _ => BlowUp.mem_primesIn_iff IY UY hUY U x) c hc1 (hc' U) g g.2 ιg hιg hιπ C hCc
    (hCcrit U g ιg hιπ) P (hreg _)

private theorem genericFibre_g2_lift {Y Z : Scheme.{u}} (ι : Z ⟶ Y) (y : Z)
    [IsIso (ι.stalkMap y)] (x' : Y) (h : x' ⤳ ι.base y) :
    ∃ y' : Z, ι.base y' = x' ∧ y' ⤳ y := by
  have hx' : x' ∈ Set.range (Y.fromSpecStalk (ι.base y)) := by
    rw [Scheme.range_fromSpecStalk]
    exact h
  obtain ⟨p, rfl⟩ := hx'
  refine ⟨Z.fromSpecStalk y ((inv (Spec.map (ι.stalkMap y))) p), ?_, ?_⟩
  · change (Z.fromSpecStalk y ≫ ι) ((inv (Spec.map (ι.stalkMap y))) p) = _
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Scheme.Hom.comp_apply (inv _),
      IsIso.inv_hom_id_assoc]
  · have : Z.fromSpecStalk y ((inv (Spec.map (ι.stalkMap y))) p) ∈
        Set.range (Z.fromSpecStalk y) := ⟨_, rfl⟩
    rw [Scheme.range_fromSpecStalk] at this
    exact this

private theorem genericFibre_g2_mem_support {Y Z : Scheme.{u}} (ι : Z ⟶ Y) (I : Y.IdealSheafData)
    (y : Z) : y ∈ (inverseImageIdeal I ι).support ↔ ι.base y ∈ I.support := by
  rw [inverseImageIdeal, Scheme.IdealSheafData.support_comap]
  rfl

private theorem genericFibre_g2_boundary_of_iso {Y Z : Scheme.{u}} (ι : Z ⟶ Y) (U₀ : Y.Opens)
    {m : ℕ} (H : Fin m → Y.IdealSheafData) (hloc : ∀ V : Y.affineOpens, IsAffineOpen (ι ⁻¹ᵁ V.1))
    (y : Z) (hstalk : IsIso (ι.stalkMap y))
    (hy : boundaryGoodAt (ι ⁻¹ᵁ U₀) (fun j => inverseImageIdeal (H j) ι) y) :
    boundaryGoodAt U₀ H (ι.base y) := by
  obtain ⟨hreg, ⟨zQ, hz1, hz2⟩, hgen⟩ := hy
  have hbij : Function.Bijective (ι.stalkMap y).hom :=
    ConcreteCategory.bijective_of_isIso (ι.stalkMap y)
  set φ := (ι.stalkMap y).hom with hφ
  let e := RingEquiv.ofBijective φ hbij
  have he : ∀ a, e a = φ a := fun _ => rfl
  have hφe : ∀ z, φ (e.symm z) = z := fun z => (he _).symm.trans (e.apply_symm_apply z)
  have hmapV : ∀ (V : Y.affineOpens) (hV : ι.base y ∈ (V : Y.Opens)) (j : Fin m),
      Ideal.map φ (Ideal.map (Y.presheaf.germ V (ι.base y) hV).hom ((H j).ideal V)) =
        Ideal.map (Z.presheaf.germ (ι ⁻¹ᵁ V.1) y hV).hom
          ((inverseImageIdeal (H j) ι).ideal ⟨ι ⁻¹ᵁ V.1, hloc V⟩) := by
    intro V hV j
    rw [inverseImageIdeal_ideal (H j) ι V ⟨ι ⁻¹ᵁ V.1, hloc V⟩ le_rfl, Ideal.map_map,
      Ideal.map_map, hφ, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp,
      Scheme.Hom.germ_stalkMap, ← Scheme.Hom.app_eq_appLE]
  have hmem : ∀ a, φ a ∈ maximalIdeal (Z.presheaf.stalk y) ↔
      a ∈ maximalIdeal (Y.presheaf.stalk (ι.base y)) := by
    intro a
    simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro h hu
      exact h (hu.map φ)
    · intro h hu
      apply h
      have := hu.map e.symm
      rwa [← he, e.symm_apply_apply] at this
  refine ⟨IsRegularLocalRing.of_ringEquiv e.symm,
    ⟨fun j => e.symm (zQ j), fun j hj V hV => ?_, fun a ha j hj => ?_⟩, fun x' hx' => ?_⟩
  · have h1 := (hmapV V hV j).trans
      (hz1 j ((genericFibre_g2_mem_support ι (H j) y).2 hj) ⟨ι ⁻¹ᵁ V.1, hloc V⟩ hV)
    rw [← Ideal.comap_map_of_bijective φ hbij
        (I := Ideal.map (Y.presheaf.germ V (ι.base y) hV).hom ((H j).ideal V)), h1,
      ← Ideal.comap_map_of_bijective φ hbij (I := Ideal.span {e.symm (zQ j)}), Ideal.map_span,
      Set.image_singleton, hφe]
  · have hfilter : Finset.univ.filter (fun j => y ∈ (inverseImageIdeal (H j) ι).support) =
        Finset.univ.filter (fun j => ι.base y ∈ (H j).support) :=
      Finset.filter_congr fun j _ => genericFibre_g2_mem_support ι (H j) y
    refine (hmem _).1 (hz2 (fun j => φ (a j)) ?_ j ((genericFibre_g2_mem_support ι (H j) y).2 hj))
    rw [hfilter]
    have h2 := Ideal.mem_map_of_mem φ ha
    rw [map_sum] at h2
    simp only [map_mul, hφe] at h2
    have hle : Ideal.map φ (maximalIdeal (Y.presheaf.stalk (ι.base y)) ^ 2) ≤
        maximalIdeal (Z.presheaf.stalk y) ^ 2 := by
      rw [Ideal.map_pow, pow_two, pow_two]
      have hm : Ideal.map φ (maximalIdeal (Y.presheaf.stalk (ι.base y))) ≤
          maximalIdeal (Z.presheaf.stalk y) :=
        Ideal.map_le_iff_le_comap.mpr fun a ha => (hmem a).2 ha
      exact Ideal.mul_mono hm hm
    exact hle h2
  · obtain ⟨y', rfl, hy'⟩ := genericFibre_g2_lift ι y x' hx'
    exact (hgen y' hy').trans
      (forall_congr' fun j => not_congr (genericFibre_g2_mem_support ι (H j) y'))

theorem genericFibre_boundary_transfer {d : ℕ} {X₁ : Scheme.{u}} (hX₁ : ExcellentHypotheses d X₁)
    (U₀ : X₁.Opens) (hU₀ : ∀ x ∈ U₀, IsRegularLocalRing (X₁.presheaf.stalk x))
    {XQ₁ : Scheme.{u}} (ι₁ : XQ₁ ⟶ X₁) (hinj : Function.Injective ι₁.base)
    (hrange : ∀ x : X₁, x ∈ Set.range ι₁.base ↔ ringChar (X₁.residueField x) = 0)
    (hstalk : ∀ y : XQ₁, IsIso (ι₁.stalkMap y))
    (hloc : ∀ V : X₁.affineOpens, IsAffineOpen (ι₁ ⁻¹ᵁ V.1) ∧
      (letI := (ι₁.app V.1).hom.toAlgebra
       IsLocalization (Submonoid.map (Nat.castRingHom Γ(X₁, V.1)) (nonZeroDivisors ℕ))
         Γ(XQ₁, ι₁ ⁻¹ᵁ V.1)))
    {m : ℕ} (HQ : Fin m → XQ₁.IdealSheafData)
    (hHQ : ∀ y : XQ₁, boundaryGoodAt (ι₁ ⁻¹ᵁ U₀) HQ y) :
    ∃ H : Fin m → X₁.IdealSheafData, (∀ j, inverseImageIdeal (H j) ι₁ = HQ j) ∧
      (∀ x : X₁, ringChar (X₁.residueField x) = 0 → boundaryGoodAt U₀ H x) ∧
      ∀ x ∈ U₀, boundaryGoodAt U₀ H x := by
  have hdisj : ∀ j, ((HQ j).support : Set XQ₁) ⊆ ((ι₁ ⁻¹ᵁ U₀ : XQ₁.Opens) : Set XQ₁)ᶜ :=
    fun j y hy hyU => ((hHQ y).2.2 y (specializes_refl y)).1 hyU j hy
  choose H hH hHU using fun j => genericFibre_exists_contraction ι₁ hloc U₀ (HQ j) (hdisj j)
  have hHQ' : ∀ y, boundaryGoodAt (ι₁ ⁻¹ᵁ U₀) (fun j => inverseImageIdeal (H j) ι₁) y := by
    have : HQ = fun j => inverseImageIdeal (H j) ι₁ := funext fun j => (hH j).symm
    rw [← this]
    exact hHQ
  refine ⟨H, hH, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, rfl⟩ := (hrange x).2 hx
    exact genericFibre_g2_boundary_of_iso ι₁ U₀ H (fun V => (hloc V).1) y (hstalk y) (hHQ' y)
  · refine ⟨hU₀ x hx, ⟨fun _ => 0, fun j hj => absurd hx (hHU j hj),
      fun a _ j hj => absurd hx (hHU j hj)⟩, fun x' hx' => ?_⟩
    have hx'U : x' ∈ U₀ := hx'.mem_open U₀.isOpen hx
    exact ⟨fun _ j hj => hHU j hj hx'U, fun _ => hx'U⟩

private theorem genericFibre_g2_comap_mul {T Y : Scheme.{u}} (g : T ⟶ Y) (J I : Y.IdealSheafData) :
    inverseImageIdeal (J * I) g = inverseImageIdeal J g * inverseImageIdeal I g := by
  have hcov : ∀ t : T, ∃ (V : Y.affineOpens) (V' : T.affineOpens), t ∈ (V' : T.Opens) ∧
      (V' : T.Opens) ≤ g ⁻¹ᵁ (V : Y.Opens) := by
    intro t
    obtain ⟨V, hV, htV, -⟩ :=
      exists_isAffineOpen_mem_and_subset (x := g.base t) (U := (⊤ : Y.Opens)) trivial
    obtain ⟨V', hV', htV', hV'le⟩ :=
      exists_isAffineOpen_mem_and_subset (x := t) (U := g ⁻¹ᵁ V) htV
    exact ⟨⟨V, hV⟩, ⟨V', hV'⟩, htV', hV'le⟩
  choose V V' hV' hle using hcov
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (fun t => V' t) ?_ fun t => ?_
  · rw [eq_top_iff]
    intro t _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨t, hV' t⟩
  · rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply,
      inverseImageIdeal_ideal _ g (V t) (V' t) (hle t),
      inverseImageIdeal_ideal _ g (V t) (V' t) (hle t),
      inverseImageIdeal_ideal _ g (V t) (V' t) (hle t),
      Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, Ideal.map_mul]

private theorem genericFibre_g2_map_ne_bot {Y : Scheme.{u}} (I : Y.IdealSheafData) (x : Y)
    (hx : x ∉ I.support) (V : Y.affineOpens) (hxV : x ∈ (V : Y.Opens)) :
    Ideal.map (Y.presheaf.germ V x hxV).hom (I.ideal V) ≠ ⊥ := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hxV, Scheme.mem_zeroLocus_iff] at hx
  push Not at hx
  obtain ⟨s, hs, hxs⟩ := hx
  intro h
  have hu : IsUnit ((Y.presheaf.germ V x hxV).hom s) := (Scheme.mem_basicOpen Y s x hxV).mp hxs
  have h0 : (Y.presheaf.germ V x hxV).hom s = 0 := by
    rw [← Ideal.mem_bot, ← h]
    exact Ideal.mem_map_of_mem _ hs
  rw [h0] at hu
  exact not_isUnit_zero hu

private theorem genericFibre_g2_eq_of_specializes {Y : Scheme.{u}} (x : Y)
    (hx : closure {x} ∈ irreducibleComponents Y) (y : Y) (h : y ⤳ x) : y = x := by
  have h1 : closure {x} ⊆ closure {y} := specializes_iff_closure_subset.mp h
  have h2 : closure {y} ⊆ closure {x} := hx.2 isIrreducible_singleton.closure h1
  exact (h.antisymm (specializes_iff_closure_subset.mpr h2)).eq

private theorem genericFibre_g2_closure_mem {Y : Scheme.{u}} (x : Y)
    (hx : ∀ y : Y, y ⤳ x → y = x) : closure {x} ∈ irreducibleComponents Y := by
  have hZ := irreducibleComponent_mem_irreducibleComponents x
  have hZc : IsClosed (irreducibleComponent x) := isClosed_of_mem_irreducibleComponents _ hZ
  have hg := hZ.1.isGenericPoint_genericPoint_closure
  rw [hZc.closure_eq] at hg
  have hηx : hZ.1.genericPoint ⤳ x := by
    rw [specializes_iff_mem_closure, hg.def]
    exact mem_irreducibleComponent
  have heq := hx _ hηx
  rw [← heq, hg.def]
  exact hZ

private theorem genericFibre_g2_generic_mem {d : ℕ} (hX : ExcellentHypotheses d X)
    (I : X.IdealSheafData) (hI : IsNonzeroAtGenericPoints I) (U : X.Opens)
    (hU : ∀ x, x ∈ U ↔ IsRegularLocalRing (X.presheaf.stalk x) ∧ x ∉ I.support)
    (x : X) (hx : ∀ y : X, y ⤳ x → y = x) : x ∈ U := by
  refine (hU x).2 ⟨?_,
    Excellent.excellent_not_mem_support_of_isNonzeroAtGenericPoints hX I hI x hx⟩
  have : IsReduced X := hX.2.1
  let := (isField_stalk_of_closure_mem_irreducibleComponents X x
    (genericFibre_g2_closure_mem x hx)).toField
  infer_instance

theorem genericFibre_exists_firstBlowUp {p₀ d : ℕ} (hX : ExcellentHypotheses d X)
    (hres : ResidueCharacteristicsZeroOrAtLeast p₀ X) (I : X.IdealSheafData)
    (hI : IsNonzeroAtGenericPoints I) (U : X.Opens)
    (hU : ∀ x, x ∈ U ↔ IsRegularLocalRing (X.presheaf.stalk x) ∧ x ∉ I.support) :
    ∃ (J₁ : X.IdealSheafData) (X₁ : Scheme.{u}) (π₁ : X₁ ⟶ X) (m : ℕ)
      (H : Fin m → X₁.IdealSheafData),
      IsBlowUp J₁ π₁ ∧ (J₁.support : Set X) ⊆ (U : Set X)ᶜ ∧ ExcellentHypotheses d X₁ ∧
      ResidueCharacteristicsZeroOrAtLeast p₀ X₁ ∧ IsEffectiveCartier (inverseImageIdeal I π₁) ∧
      (∀ x : X₁, ringChar (X₁.residueField x) = 0 → boundaryGoodAt (π₁ ⁻¹ᵁ U) H x) ∧
      (∀ x ∈ π₁ ⁻¹ᵁ U, boundaryGoodAt (π₁ ⁻¹ᵁ U) H x) ∧
      ∀ x : X₁, (∀ y : X₁, y ⤳ x → y = x) → x ∈ π₁ ⁻¹ᵁ U := by
  obtain ⟨XQ, ι, hQ, hXQ, hinj, hrange, hstalk, huniv, hloc⟩ := genericFibre_exists hX
  have hSH := genericFibre_stageHypotheses hX I hI U hU ι hinj hrange hstalk
  obtain ⟨f⟩ := CharZero.exists_toSpecRationals XQ hQ
  have : CharZero (ULift.{u} ℚ) := CharP.charP_to_charZero _
  obtain ⟨SI⟩ := CharZero.nonempty_excStageInvariant d (ULift.{u} ℚ)
  obtain ⟨st, hst⟩ :=
    Excellent.exists_lastStage_excellent SI CharZero.excellentFiniteTypeStable f hXQ _ _ hSH
  obtain ⟨c, hc1, hc⟩ := genericFibre_exists_pow_eq hXQ st fun V => (hst.1 V).1
  have hJQ : ((st.J (c • st.lam)).support : Set XQ) ⊆ ((ι ⁻¹ᵁ U : XQ.Opens) : Set XQ)ᶜ :=
    fun y hy hyU => BlowUp.Stage.not_mem_support_of_S4 st _ (fun V => (hst.1 V).2.2.2.1) _ y hyU hy
  obtain ⟨J₀, hJ₀, hJ₀U⟩ := genericFibre_exists_contraction ι hloc U (st.J (c • st.lam)) hJQ
  obtain ⟨X₁, π₁, hπ₁⟩ := BlowUp.exists_isBlowUp (J₀ * I)
  have hgen := genericFibre_g2_generic_mem hX I hI U hU
  have hsupp : ∀ x : X, x ∈ (J₀ * I).support → x ∉ U := by
    intro x hx hxU
    rw [Scheme.IdealSheafData.support_mul] at hx
    rcases hx with h | h
    · exact hJ₀U h hxU
    · exact ((hU x).1 hxU).2 h
  have hJI : IsNonzeroAtGenericPoints (J₀ * I) := by
    intro η hη
    have hηU : η ∈ U := hgen η (genericFibre_g2_eq_of_specializes η hη)
    obtain ⟨V, hV, hηV, -⟩ :=
      exists_isAffineOpen_mem_and_subset (x := η) (U := (⊤ : X.Opens)) trivial
    exact ⟨⟨V, hV⟩, hηV, genericFibre_g2_map_ne_bot _ η (fun h => hsupp η h hηU) ⟨V, hV⟩ hηV⟩
  obtain ⟨hX₁, hres₁, hgen₁⟩ :=
    genericFibre_excellentHypotheses_of_isBlowUp hX hres (J₀ * I) hJI hπ₁
  have hCart : IsEffectiveCartier (inverseImageIdeal I π₁) :=
    genericFibre_isEffectiveCartier_of_isBlowUp_mul hπ₁
  obtain ⟨XQ₁, ι₁, π₁Q, hcomm, hπ₁Q, hinj₁, hrange₁, hstalk₁, hloc₁⟩ :=
    genericFibre_blowUp_baseChange ι hinj hrange hstalk hloc hQ huniv (J₀ * I) hπ₁ hX₁
  rw [genericFibre_g2_comap_mul, hJ₀] at hπ₁Q
  have hUQ : ∀ y, y ∈ ι ⁻¹ᵁ U ↔ IsRegularLocalRing (XQ.presheaf.stalk y) ∧
      y ∉ (inverseImageIdeal I ι).support := by
    intro y
    have e := (asIso (ι.stalkMap y)).commRingCatIsoToRingEquiv
    rw [Scheme.Hom.mem_preimage, hU, inverseImageIdeal, Scheme.IdealSheafData.support_comap]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨IsRegularLocalRing.of_ringEquiv e, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨IsRegularLocalRing.of_ringEquiv e.symm, h2⟩
  obtain ⟨m, HQ, hHQ⟩ := genericFibre_boundary_of_isLast hXQ (ι ⁻¹ᵁ U) (inverseImageIdeal I ι)
    hUQ st hst c hc1 hc hπ₁Q
  have hpre : ι₁ ⁻¹ᵁ (π₁ ⁻¹ᵁ U) = π₁Q ⁻¹ᵁ (ι ⁻¹ᵁ U) := by
    ext y
    change (ι₁ ≫ π₁).base y ∈ U ↔ (π₁Q ≫ ι).base y ∈ U
    rw [hcomm]
  have hHQ' : ∀ y, boundaryGoodAt (ι₁ ⁻¹ᵁ (π₁ ⁻¹ᵁ U)) HQ y := by
    rw [hpre]
    exact hHQ
  have hreg₁ : ∀ w ∈ π₁ ⁻¹ᵁ U, IsRegularLocalRing (X₁.presheaf.stalk w) := by
    intro w hw
    have hV : π₁.base w ∈ (J₀ * I).support.compl := fun h => hsupp _ h hw
    have hiso := BlowUp.isIso_restrict_compl_support hπ₁
    have hV' : w ∈ π₁ ⁻¹ᵁ (J₀ * I).support.compl := hV
    have : IsOpenImmersion (π₁ ∣_ (J₀ * I).support.compl) := inferInstance
    have h1 : IsIso ((π₁ ∣_ (J₀ * I).support.compl).stalkMap ⟨w, hV'⟩) :=
      (IsOpenImmersion.iff_isIso_stalkMap.mp this).2 ⟨w, hV'⟩
    have : IsIso (π₁.stalkMap w) :=
      ((MorphismProperty.isomorphisms CommRingCat).arrow_mk_iso_iff
        (morphismRestrictStalkMap π₁ _ ⟨w, hV'⟩)).mp h1
    have := ((hU _).1 hw).1
    exact IsRegularLocalRing.of_ringEquiv (asIso (π₁.stalkMap w)).commRingCatIsoToRingEquiv
  obtain ⟨H, -, hH0, hHU⟩ := genericFibre_boundary_transfer hX₁ (π₁ ⁻¹ᵁ U) hreg₁ ι₁ hinj₁
    hrange₁ hstalk₁ hloc₁ HQ hHQ'
  refine ⟨J₀ * I, X₁, π₁, m, H, hπ₁, fun x hx hxU => hsupp x hx hxU, hX₁, hres₁, hCart, hH0, hHU,
    fun w hw => ?_⟩
  exact hgen _ (hgen₁ w hw).1

end LargeCharacteristic.Mixed

end
