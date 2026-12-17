import Mathlib
import Foliation.Curves.GaloisCharts.GluingMapPropernessIsoLocus
import Foliation.Curves.GaloisCharts.StalksAndFunctionFields

open AlgebraicGeometry CategoryTheory

universe u

namespace Foliation.AllRanks.Global.Assembly

open Statement CompleteModels Curves.GaloisCharts

theorem spec_specFunctionFieldMap_eq_fromSpecStalk_genericPoint (A : Type u) [CommRing A] [IsDomain A] :
    Spec.map (CommRingCat.ofHom (specFunctionFieldMap A)) = (Spec (.of A)).fromSpecStalk (genericPoint (Spec (.of A))) := by
  rw [Spec.fromSpecStalk_eq]
  rfl

private theorem specFF_eq_algebraMap (R : CommRingCat.{u}) [IsDomain R] :
    specFunctionFieldMap R = algebraMap R (Spec R).functionField := by
  have h := (spec_specFunctionFieldMap_eq_fromSpecStalk_genericPoint R).trans (Spec.fromSpecStalk_eq' R _)
  have h2 := Spec.map_injective h
  ext a
  exact congrArg (fun g => g.hom a) h2

private theorem spec_map_comp_eq_fromSpecStalk_genericPoint (R : CommRingCat.{u}) [IsDomain R] {K : Type u} [Field K] (inc : R →+* K)
    (W : Scheme.{u}) [AlgebraicGeometry.IsIntegral W] (ι : Spec R ⟶ W) [IsOpenImmersion ι] (φ : W.functionField →+* K)
    (ε : K →+* (Spec R).functionField) (hε1 : ∀ a : R, ε (inc a) = specFunctionFieldMap R a)
    (hε2 : ∀ (U : W.Opens) [Nonempty U] [Nonempty (ι ⁻¹ᵁ U)] (t : Γ(W, U)),
      ε (φ (W.germToFunctionField U t)) = (Spec R).germToFunctionField (ι ⁻¹ᵁ U) (ι.app U t)) :
    Spec.map (CommRingCat.ofHom inc) ≫ ι =
      Spec.map (CommRingCat.ofHom φ) ≫ W.fromSpecStalk (genericPoint W) := by
  have hgen : ι (genericPoint (Spec R)) = genericPoint W := genericPoint_eq_of_isOpenImmersion ι
  have hs : ι (genericPoint (Spec R)) ⤳ genericPoint W := by rw [hgen]
  let lc := W.presheaf.stalkSpecializes hs ≫ ι.stalkMap (genericPoint (Spec R))
  have hl : Spec.map lc ≫ W.fromSpecStalk (genericPoint W) =
      (Spec R).fromSpecStalk (genericPoint (Spec R)) ≫ ι := by
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Scheme.SpecMap_stalkSpecializes_fromSpecStalk hs,
      ← Spec.map_comp_assoc]
  have hext : CommRingCat.ofHom (ε.comp φ) = lc := by
    apply TopCat.Presheaf.stalk_hom_ext
    intro U hU
    haveI : Nonempty U := ⟨⟨_, hU⟩⟩
    haveI : Nonempty (ι ⁻¹ᵁ U) := ⟨⟨genericPoint (Spec R), show ι _ ∈ U by rw [hgen]; exact hU⟩⟩
    ext t
    have h1 := hε2 U t
    have h2 : lc.hom (W.germToFunctionField U t) =
        (Spec R).germToFunctionField (ι ⁻¹ᵁ U) (ι.app U t) := by
      show (W.presheaf.germ U (genericPoint W) hU ≫ W.presheaf.stalkSpecializes hs ≫
        ι.stalkMap (genericPoint (Spec R))).hom t = _
      rw [TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap]
      rfl
    exact h1.trans h2.symm
  have hl' : Spec.map (CommRingCat.ofHom (ε.comp φ)) ≫ W.fromSpecStalk (genericPoint W) =
      (Spec R).fromSpecStalk (genericPoint (Spec R)) ≫ ι := by
    first
    | (rw [hext]; exact hl)
    | exact hext ▸ hl
    | (convert hl using 3)
  have hinj : Function.Injective inc := by
    intro a b hab
    have h := congrArg ε hab
    rw [hε1, hε1, specFF_eq_algebraMap] at h
    exact IsFractionRing.injective R (Spec R).functionField h
  let μ : (Spec R).functionField →+* K := IsFractionRing.lift (A := R) (g := inc) hinj
  have hμ : ∀ a : R, μ (specFunctionFieldMap R a) = inc a := by
    intro a
    rw [specFF_eq_algebraMap]
    exact IsFractionRing.lift_algebraMap (A := R) (g := inc) hinj a
  have hεμ : ε.comp μ = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors R)
    ext a
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [← specFF_eq_algebraMap, hμ, hε1]
  have hμε : ∀ x : K, μ (ε x) = x := by
    intro x
    apply ε.injective
    exact congrArg (fun g => g (ε x)) hεμ
  have hinc : CommRingCat.ofHom inc = CommRingCat.ofHom (specFunctionFieldMap R) ≫ CommRingCat.ofHom μ := by
    ext a
    exact (hμ a).symm
  have hφ : CommRingCat.ofHom φ = CommRingCat.ofHom (ε.comp φ) ≫ CommRingCat.ofHom μ := by
    ext x
    exact (hμε (φ x)).symm
  rw [hinc, hφ, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, spec_specFunctionFieldMap_eq_fromSpecStalk_genericPoint, hl']
  rfl

theorem genericPoint_comp_eq_of_compatible {A K : Type u} [CommRing A] [IsDomain A] [Field K] (inc : A →+* K)
    (W : Scheme.{u}) [AlgebraicGeometry.IsIntegral W] (ι : Spec (.of A) ⟶ W) [IsOpenImmersion ι] (φ : W.functionField →+* K)
    (ε : K →+* (Spec (.of A)).functionField) (hε1 : ∀ a : A, ε (inc a) = specFunctionFieldMap A a)
    (hε2 : ∀ (U : W.Opens) [Nonempty U] [Nonempty (ι ⁻¹ᵁ U)] (t : Γ(W, U)),
      ε (φ (W.germToFunctionField U t)) = (Spec (.of A)).germToFunctionField (ι ⁻¹ᵁ U) (ι.app U t)) :
    Spec.map (CommRingCat.ofHom inc) ≫ ι =
      Spec.map (CommRingCat.ofHom φ) ≫ W.fromSpecStalk (genericPoint W) := by
  haveI : IsDomain (CommRingCat.of A) := ‹IsDomain A›
  exact spec_map_comp_eq_fromSpecStalk_genericPoint (CommRingCat.of A) inc W ι φ ε hε1 hε2

theorem glued_genericPoint_comp_eq (k : Type u) {K : Type u} [Field k] [Field K] [Algebra k K] {s : ℕ} (A : Fin s → Subalgebra k K)
    (W : Scheme.{u}) [AlgebraicGeometry.IsIntegral W] (ι : ∀ j, Spec (.of (A j)) ⟶ W) (pW : W ⟶ Spec (.of k))
    (φ : W.functionField →+* K) (hgl : IsGluedSchemeOfModel k A W ι pW φ) (j : Fin s) :
    Spec.map (CommRingCat.ofHom (algebraMap (A j) K)) ≫ ι j =
      Spec.map (CommRingCat.ofHom φ) ≫ W.fromSpecStalk (genericPoint W) := by
  obtain ⟨hoi, -, -, -, -, -, -, -, hε⟩ := hgl
  haveI := hoi j
  obtain ⟨ε, hε1, hε2⟩ := hε j
  exact genericPoint_comp_eq_of_compatible (algebraMap (A j) K) W (ι j) φ ε (fun a => hε1 a) hε2

theorem glued_maps_agree_of_injective (k : Type u) {K : Type u} [Field k] [Field K] [Algebra k K] {s : ℕ} (A : Fin s → Subalgebra k K)
    (W : Scheme.{u}) [AlgebraicGeometry.IsIntegral W] (ι : ∀ j, Spec (.of (A j)) ⟶ W) (pW : W ⟶ Spec (.of k))
    (φ : W.functionField →+* K) (hgl : IsGluedSchemeOfModel k A W ι pW φ) (j j' : Fin s)
    {C Om : Type u} [CommRing C] [Field Om] (b : A j →+* C) (b' : A j' →+* C) (ρ : K →+* Om) (γ : C →+* Om)
    (hγ : Function.Injective γ) (hb : ∀ z : A j, γ (b z) = ρ (z : K)) (hb' : ∀ z : A j', γ (b' z) = ρ (z : K)) :
    Spec.map (CommRingCat.ofHom b) ≫ ι j = Spec.map (CommRingCat.ofHom b') ≫ ι j' := by
  haveI : IsDomain C := hγ.isDomain γ
  haveI : IsDomain (CommRingCat.of C) := ‹IsDomain C›
  have hsep : IsSeparated pW := hgl.2.2.2.2.2.2.1
  have hk := hgl.2.2.2.1
  have key : ∀ (i : Fin s) (c : A i →+* C), (∀ z : A i, γ (c z) = ρ (z : K)) →
      Spec.map (CommRingCat.ofHom γ) ≫ Spec.map (CommRingCat.ofHom c) ≫ ι i =
        Spec.map (CommRingCat.ofHom ρ) ≫ Spec.map (CommRingCat.ofHom φ) ≫ W.fromSpecStalk (genericPoint W) := by
    intro i c hc
    have h : CommRingCat.ofHom c ≫ CommRingCat.ofHom γ =
        CommRingCat.ofHom (algebraMap (A i) K) ≫ CommRingCat.ofHom ρ := by
      ext z
      exact hc z
    rw [← Category.assoc, ← Spec.map_comp, h, Spec.map_comp, Category.assoc, glued_genericPoint_comp_eq k A W ι pW φ hgl i]
  haveI : IsDominant (Spec.map (CommRingCat.ofHom γ)) := by
    constructor
    change DenseRange (PrimeSpectrum.comap γ)
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical, (RingHom.injective_iff_ker_eq_bot γ).1 hγ]
    exact bot_le
  refine ext_of_isDominant_of_isSeparated pW ?_ (Spec.map (CommRingCat.ofHom γ)) ?_
  · rw [Category.assoc, Category.assoc, hk j, hk j', ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext c
    apply hγ
    show γ (b (algebraMap k (A j) c)) = γ (b' (algebraMap k (A j') c))
    rw [hb, hb']
    rfl
  · rw [key j b hb, key j' b' hb']

end Foliation.AllRanks.Global.Assembly
