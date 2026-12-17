import Foliation.AllRanks.Global.Assembly.TopLayerStatements
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodTransport

open AlgebraicGeometry CategoryTheory Foliation.Statement RationalCharts Foliation.AllRanks.Local.GoodLocus

universe u

namespace Foliation.AllRanks.Global.Assembly

section Transfer

variable {k O O' : Type u} [Field k] [CommRing O] [Algebra k O] [IsLocalRing O] [CommRing O'] [Algebra k O']
  [IsLocalRing O']

instance instRingHomInvPairAlgEquiv (φ : O ≃ₐ[k] O') :
    RingHomInvPair (φ.toRingEquiv : O →+* O') (φ.toRingEquiv.symm : O' →+* O) :=
  RingHomInvPair.of_ringEquiv _

instance instRingHomInvPairAlgEquivSymm (φ : O ≃ₐ[k] O') :
    RingHomInvPair (φ.toRingEquiv.symm : O' →+* O) (φ.toRingEquiv : O →+* O') :=
  RingHomInvPair.of_ringEquiv_symm _

noncomputable def tangentConjEquiv (φ : O ≃ₐ[k] O') (TT : Submodule O (Derivation k O O))
    (TT' : Submodule O' (Derivation k O' O')) (h1 : ∀ δ ∈ TT, conjDerivation φ δ ∈ TT')
    (h2 : ∀ δ' ∈ TT', conjDerivation φ.symm δ' ∈ TT) :
    TT ≃ₛₗ[(φ.toRingEquiv : O →+* O')] TT' where
  toFun δ := ⟨conjDerivation φ δ.1, h1 _ δ.2⟩
  invFun δ' := ⟨conjDerivation φ.symm δ'.1, h2 _ δ'.2⟩
  map_add' δ η := Subtype.ext (conjDerivation_add φ _ _)
  map_smul' c δ := Subtype.ext (conjDerivation_smul φ c _)
  left_inv δ := Subtype.ext (conjDerivation_symm_conjDerivation φ _)
  right_inv δ' := Subtype.ext (by
    have := conjDerivation_symm_conjDerivation φ.symm δ'.1
    simpa using this)

theorem free_finite_of_conjDerivation (φ : O ≃ₐ[k] O') {TT : Submodule O (Derivation k O O)}
    {TT' : Submodule O' (Derivation k O' O')} (h1 : ∀ δ ∈ TT, conjDerivation φ δ ∈ TT')
    (h2 : ∀ δ' ∈ TT', conjDerivation φ.symm δ' ∈ TT) :
    (Module.Free O TT → Module.Free O' TT') ∧ (Module.Finite O TT → Module.Finite O' TT') := by
  let e := tangentConjEquiv φ TT TT' h1 h2
  refine ⟨fun _ => Module.Free.of_equiv e, fun hf => ?_⟩
  classical
  obtain ⟨s, hs⟩ := hf.fg_top
  refine ⟨⟨s.image e, ?_⟩⟩
  rw [Finset.coe_image]
  have h := Submodule.map_span e.toLinearMap (s : Set TT)
  rw [hs, Submodule.map_top, LinearMap.range_eq_top.2 e.surjective] at h
  exact h.symm

theorem isStronglyGood_of_conjDerivation (φ : O ≃ₐ[k] O') {TT : Submodule O (Derivation k O O)}
    {TT' : Submodule O' (Derivation k O' O')} (h1 : ∀ δ ∈ TT, conjDerivation φ δ ∈ TT')
    (h2 : ∀ δ' ∈ TT', conjDerivation φ.symm δ' ∈ TT) : IsStronglyGood TT → IsStronglyGood TT' := by
  refine (isStronglyGood_transport_algEquiv k O O' φ TT TT' ?_ ?_).1
  · intro δ hδ
    exact ⟨conjDerivation φ δ, h1 δ hδ, fun a => conjDerivation_apply_map φ δ a⟩
  · intro δ' hδ'
    refine ⟨conjDerivation φ.symm δ', h2 δ' hδ', fun a => ?_⟩
    rw [conjDerivation_apply]
    simp

end Transfer

theorem freeStronglyGoodTransferFromStalk : FreeStronglyGoodTransferFromStalk.{u} := by
  intro k _ _ X f _
  letI := functionFieldAlgebra f
  intro F x hGG
  letI := stalkAlgebra f x
  have hcomm : ∀ c : k, algebraMap (X.presheaf.stalk x) X.functionField (algebraMap k _ c) =
      algebraMap k X.functionField c := by
    intro c
    have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
    exact Scheme.algebraMap_germ_eq_germToFunctionField (X := X) (U := ⊤) trivial _
  let g : X.presheaf.stalk x →ₐ[k] X.functionField :=
    { (algebraMap (X.presheaf.stalk x) X.functionField) with commutes' := hcomm }
  let g' : X.presheaf.stalk x →ₐ[k] Curves.GaloisCharts.stalkSubalgebra f x :=
    g.codRestrict (Curves.GaloisCharts.stalkSubalgebra f x) (fun a => ⟨a, rfl⟩)
  have hinj : Function.Injective g' := fun a b h =>
    IsFractionRing.injective (X.presheaf.stalk x) X.functionField (congrArg Subtype.val h)
  have hsurj : Function.Surjective g' := by
    rintro ⟨_, a, rfl⟩
    exact ⟨a, rfl⟩
  let φ : X.presheaf.stalk x ≃ₐ[k] Curves.GaloisCharts.stalkSubalgebra f x := AlgEquiv.ofBijective g' ⟨hinj, hsurj⟩
  have hφ : ∀ a, ((φ a : Curves.GaloisCharts.stalkSubalgebra f x) : X.functionField) =
      algebraMap (X.presheaf.stalk x) X.functionField a := fun a => rfl
  haveI : IsLocalRing (Curves.GaloisCharts.stalkSubalgebra f x) :=
    IsLocalRing.of_surjective' (φ : X.presheaf.stalk x →+* Curves.GaloisCharts.stalkSubalgebra f x) φ.surjective
  have h1 : ∀ δ ∈ foliationStalk f F x, conjDerivation φ δ ∈ foliationTangentSubmodule F (Curves.GaloisCharts.stalkSubalgebra f x) := by
    rintro δ ⟨D, hD, hδ⟩
    refine ⟨D, hD, fun a => ?_⟩
    obtain ⟨b, rfl⟩ := φ.surjective a
    rw [conjDerivation_apply_map, hφ, hφ]
    exact hδ b
  have h2 : ∀ δ' ∈ foliationTangentSubmodule F (Curves.GaloisCharts.stalkSubalgebra f x), conjDerivation φ.symm δ' ∈ foliationStalk f F x := by
    rintro δ' ⟨D, hD, hδ'⟩
    refine ⟨D, hD, fun b => ?_⟩
    rw [conjDerivation_apply, AlgEquiv.symm_symm, ← hφ, AlgEquiv.apply_symm_apply, ← hφ]
    exact hδ' (φ b)
  obtain ⟨hfr, hfi, hsg⟩ := hGG
  exact ⟨inferInstance, (free_finite_of_conjDerivation φ h1 h2).1 hfr, (free_finite_of_conjDerivation φ h1 h2).2 hfi,
    isStronglyGood_of_conjDerivation φ h1 h2 hsg⟩

end Foliation.AllRanks.Global.Assembly
