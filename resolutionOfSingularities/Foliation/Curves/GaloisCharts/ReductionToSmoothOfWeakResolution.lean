import Foliation.Curves.GaloisCharts.ChartsAndBridges
import Foliation.Curves.GaloisCharts.FunctionFieldOfBirationalMap
import ResolutionCharZero.StatementExtra

open AlgebraicGeometry CategoryTheory Topology

universe u

namespace Foliation.Curves.GaloisCharts

open Statement

theorem functionFieldEquiv_algebraMap_of_germ_compat {k : Type u} [Field k] {X Y : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (f : X ⟶ Spec (.of k)) (π : Y ⟶ X) (e : X.functionField ≃+* Y.functionField)
    (he : ∀ (U : X.Opens) [Nonempty U] [Nonempty (π ⁻¹ᵁ U)] (s : Γ(X, U)),
        e (X.germToFunctionField U s) = Y.germToFunctionField (π ⁻¹ᵁ U) (π.app U s)) (c : k) :
    e (@algebraMap k X.functionField _ _ (functionFieldAlgebra f) c) =
      @algebraMap k Y.functionField _ _ (functionFieldAlgebra (π ≫ f)) c := by
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  have : Nonempty (π ⁻¹ᵁ (⊤ : X.Opens)) := ⟨⟨genericPoint Y, trivial⟩⟩
  have h := he ⊤ (globalSectionsHom f c)
  exact h

theorem functionField_germ_compat_comp {X Y Z : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y] [IrreducibleSpace Z]
    (π1 : Y ⟶ X) (φ' : Z ⟶ Y) (φ : Z ⟶ X) (h : φ = φ' ≫ π1)
    (e : X.functionField ≃+* Y.functionField)
    (he : ∀ (U : X.Opens) [Nonempty U] [Nonempty (π1 ⁻¹ᵁ U)] (s : Γ(X, U)),
        e (X.germToFunctionField U s) = Y.germToFunctionField (π1 ⁻¹ᵁ U) (π1.app U s))
    (ιK : Y.functionField →+* Z.functionField)
    (hg : ∀ (U : Y.Opens) [Nonempty U] [Nonempty (φ' ⁻¹ᵁ U)] (s : Γ(Y, U)),
        ιK (Y.germToFunctionField U s) = Z.germToFunctionField (φ' ⁻¹ᵁ U) (φ'.app U s)) :
    ∀ (U : X.Opens) [Nonempty U] [Nonempty (φ ⁻¹ᵁ U)] (s : Γ(X, U)),
      (ιK.comp e.toRingHom) (X.germToFunctionField U s) =
        Z.germToFunctionField (φ ⁻¹ᵁ U) (φ.app U s) := by
  subst h
  intro U _ hn s
  have : Nonempty (π1 ⁻¹ᵁ U) := by
    obtain ⟨⟨z, hz⟩⟩ := hn
    exact ⟨⟨φ' z, hz⟩⟩
  have : Nonempty (φ' ⁻¹ᵁ (π1 ⁻¹ᵁ U)) := hn
  have h1 : (ιK.comp e.toRingHom) (X.germToFunctionField U s) = ιK (e (X.germToFunctionField U s)) := rfl
  rw [h1, he U s, hg (π1 ⁻¹ᵁ U) (π1.app U s)]
  rfl

theorem dense_preimage_inter_of_isIso_restrict {W Y : Scheme.{u}} (π' : W ⟶ Y) (V' : Y.Opens) (O : Set Y) (hO : Dense O)
    (hiso : IsIso (π' ∣_ V')) (hdV : Dense ((⇑π') ⁻¹' (V' : Set Y))) :
    Dense ((⇑π') ⁻¹' ((V' : Set Y) ∩ O)) := by
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨w0, hw0U, hw0V⟩ := hdV.inter_open_nonempty U hU hne
  let h := (π' ∣_ V').homeomorph
  let U1 : Set (π' ⁻¹ᵁ V').toScheme := {p | p.1 ∈ U}
  have hU1 : IsOpen U1 := hU.preimage continuous_subtype_val
  let T : Set Y := Subtype.val '' (h '' U1)
  have hT : IsOpen T := V'.isOpen.isOpenMap_subtype_val _ (h.isOpenMap _ hU1)
  have hTne : T.Nonempty := ⟨_, ⟨h ⟨w0, hw0V⟩, ⟨⟨w0, hw0V⟩, hw0U, rfl⟩, rfl⟩⟩
  obtain ⟨y, hyT, hyO⟩ := hO.inter_open_nonempty T hT hTne
  obtain ⟨_, ⟨p, hpU, rfl⟩, rfl⟩ := hyT
  refine ⟨p.1, hpU, ?_⟩
  have hp : (h p).1 = π' p.1 := morphismRestrict_base_coe π' V' p
  refine ⟨?_, ?_⟩
  · show π' p.1 ∈ (V' : Set Y)
    rw [← hp]
    exact (h p).2
  · show π' p.1 ∈ O
    rw [← hp]
    exact hyO

theorem reductionToSmoothSuffices_of_weakResolution (hW : Hironaka.WeakResolutionOfSingularitiesCharZero.{u}) :
    ReductionToSmoothSuffices.{u} := by
  intro hT k _ _ X f _ _ D hD
  by_cases hs : Smooth f
  · obtain ⟨W, π, V, h1, h2, h3, h4, h5, h6⟩ := hT k X f hs D hD
    exact ⟨W, π, V, h1, h2, h3, h4, fun _ => h5, h6⟩
  obtain ⟨Y, π1, hsmY, hprop, hiso, hdense⟩ := hW k X f
  have := hprop
  let S := f.smoothLocus
  have hne : (S : Set X).Nonempty := ⟨genericPoint X, f.genericPoint_mem_smoothLocus_of_perfectField⟩
  have : AlgebraicGeometry.IsReduced Y := Hironaka.isReduced_of_smooth' (π1 ≫ f) hsmY
  have : AlgebraicGeometry.IsIntegral Y := isIntegral_of_isIso_restrict_of_dense π1 S hiso hne hdense
  obtain ⟨e, he⟩ := exists_functionFieldEquiv_germ_of_isIso_restrict π1 S hne hiso
  let iX := functionFieldAlgebra f
  let iY := functionFieldAlgebra (π1 ≫ f)
  have hek : ∀ c : k, e (algebraMap k X.functionField c) = algebraMap k Y.functionField c :=
    functionFieldEquiv_algebraMap_of_germ_compat f π1 e he
  let D' := transportDerivation' e hek D
  have hD' : D' ≠ 0 := transportDerivation_ne_zero e hek D hD
  obtain ⟨W, π', V', hprop', hV'ne, hiso', hdense', -, hch⟩ := hT k Y (π1 ≫ f) hsmY D' hD'
  have := hprop'

  have hVopen : IsOpen ((S : Set X) ∩ ((⇑π1) '' (V' : Set Y)ᶜ)ᶜ) :=
    S.isOpen.inter (π1.isClosedMap _ V'.isOpen.isClosed_compl).isOpen_compl
  let V : X.Opens := ⟨(S : Set X) ∩ ((⇑π1) '' (V' : Set Y)ᶜ)ᶜ, hVopen⟩
  have hA : ∀ y, y ∈ V' → π1 y ∈ S → π1 y ∈ V := by
    intro y hy hyS
    refine ⟨hyS, ?_⟩
    rintro ⟨y', hy', hyy'⟩
    exact hy' (eq_of_map_eq_of_isIso_restrict π1 S hiso hyS hyy'.symm ▸ hy)
  have hB : ∀ y, π1 y ∈ V → y ∈ V' := by
    intro y hy
    by_contra hn
    exact hy.2 ⟨y, hn, rfl⟩
  have hVS : V ≤ S := fun x hx => hx.1
  have hle : π1 ⁻¹ᵁ V ≤ V' := fun y hy => hB y hy
  refine ⟨W, π' ≫ π1, V, inferInstance, ?_, ?_, ?_, fun h => absurd h hs, ?_⟩
  ·
    have hS' : ((π1 ⁻¹ᵁ S : Y.Opens) : Set Y).Nonempty := ⟨genericPoint Y, genericPoint_mem_preimage_of_isIso_restrict π1 S hne hiso⟩
    obtain ⟨y, hyV', hyS⟩ := nonempty_preirreducible_inter V'.isOpen (π1 ⁻¹ᵁ S).isOpen hV'ne hS'
    exact ⟨π1 y, hA y hyV' hyS⟩
  ·
    rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' (isIso_morphismRestrict_of_le π' hle hiso') (isIso_morphismRestrict_of_le π1 hVS hiso)
  ·
    refine (dense_preimage_inter_of_isIso_restrict π' V' ((⇑π1) ⁻¹' (S : Set X)) hdense hiso' hdense').mono ?_
    rintro w ⟨hw1, hw2⟩
    exact hA (π' w) hw1 hw2
  ·
    obtain ⟨ι, hι, B, i1, i2, i3, G, i4, i5, i6, i7, ee, hee, hcov, hBc⟩ := hch
    refine ⟨ι, hι, B, i1, i2, i3, G, i4, i5, i6, i7, ee, hee, hcov, fun i => ?_⟩
    obtain ⟨hsm, hft, hφ, ιK, Dt, θ, hgerm, hDt, hgen, hlc⟩ := hBc i
    refine ⟨hsm, hft, ?_⟩
    intro φ
    refine ⟨?_, ιK.comp e.toRingHom, Dt, θ, ?_, ?_, hgen, hlc⟩
    · simpa [φ, Category.assoc] using hφ
    · exact functionField_germ_compat_comp π1 _ φ (by simp [φ, Category.assoc]) e he ιK hgerm
    · intro a
      have h1 := hDt (e a)
      have h2 : D' (e a) = e (D a) := transportDerivation_apply' e hek D a
      rw [h2] at h1
      exact h1

end Foliation.Curves.GaloisCharts
