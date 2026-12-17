import Desingularization.FunctorialResolution.ChartChainConditions
import Desingularization.FunctorialResolution.GenericBasePoints.BaseAtGenericPoint
import Desingularization.FunctorialResolution.SingularLocusIdeal.Canonicity
import Desingularization.FunctorialResolution.SmoothBaseChangeOfTower.TowerProperties
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Desingularization.Functorial Desingularization.FunctorialResolution

universe u

namespace Desingularization.FunctorialResolution.SetupOverBase

variable {k : Type u} [Field k]

noncomputable def specVariety (B : Type u) [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsReduced B] : Desingularization.Functorial.Variety k where
  scheme := Spec (CommRingCat.of B)
  structureMap := Spec.map (CommRingCat.ofHom (algebraMap k B))
  reduced := inferInstance
  separated := inferInstance
  locally_of_finite_type := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  quasi_compact := inferInstance

instance specVariety_isAffine (B : Type u) [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsReduced B] :
    IsAffine (specVariety (k := k) B).scheme := by
  unfold specVariety; infer_instance

attribute [local instance] globalSectionsAlgebra

noncomputable def specSmoothHom (W : Desingularization.Functorial.Variety k) [IsAffine W.scheme] (B : Type u) [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    [IsReduced B] [Algebra Γ(W.scheme, ⊤) B] [IsScalarTower k Γ(W.scheme, ⊤) B] (hB : (algebraMap Γ(W.scheme, ⊤) B).Smooth) :
    SmoothMorphism (specVariety (k := k) B) W where
  f := Spec.map (CommRingCat.ofHom (algebraMap Γ(W.scheme, ⊤) B)) ≫ W.scheme.isoSpec.inv
  smooth := by
    have h1 : Smooth (Spec.map (CommRingCat.ofHom (algebraMap Γ(W.scheme, ⊤) B))) := HasRingHomProperty.Spec_iff.mpr hB
    exact MorphismProperty.comp_mem _ _ _ h1 (inferInstance : Smooth W.scheme.isoSpec.inv)
  overK := by
    show (Spec.map (CommRingCat.ofHom (algebraMap Γ(W.scheme, ⊤) B)) ≫ W.scheme.isoSpec.inv) ≫ W.structureMap =
      Spec.map (CommRingCat.ofHom (algebraMap k B))
    rw [Category.assoc, ← Scheme.isoSpec_inv_naturality, Scheme.isoSpec_Spec_inv, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext x
    show algebraMap Γ(W.scheme, ⊤) B (W.structureMap.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom x)) = algebraMap k B x
    rw [IsScalarTower.algebraMap_apply k Γ(W.scheme, ⊤) B]
    rfl

lemma isoSpec_inv_globalSections_eq (X : Scheme.{u}) [IsAffine X] :
    X.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(X, ⊤)).inv := by
  have e : X.isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(X, ⊤)).hom := Scheme.toSpecΓ_appTop X
  rw [← cancel_mono (Scheme.ΓSpecIso Γ(X, ⊤)).hom, Iso.inv_hom_id, ← e, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id]
  simp

lemma specSmoothHom_globalSections (W : Desingularization.Functorial.Variety k) [IsAffine W.scheme] (B : Type u) [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    [IsReduced B] [Algebra Γ(W.scheme, ⊤) B] [IsScalarTower k Γ(W.scheme, ⊤) B] (hB : (algebraMap Γ(W.scheme, ⊤) B).Smooth) :
    (specSmoothHom W B hB).f.appTop = CommRingCat.ofHom (algebraMap Γ(W.scheme, ⊤) B) ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).inv := by
  show (Spec.map (CommRingCat.ofHom (algebraMap Γ(W.scheme, ⊤) B)) ≫ W.scheme.isoSpec.inv).appTop = _
  rw [Scheme.Hom.comp_appTop, isoSpec_inv_globalSections_eq, Scheme.ΓSpecIso_inv_naturality]
  rfl

lemma isoSpec_inv_pointPrime (W : Desingularization.Functorial.Variety k) [IsAffine W.scheme] (w : W.scheme) :
    W.scheme.isoSpec.inv (primeOfPoint W inferInstance w) = w := by
  have h := (isAffineOpen_top W.scheme).fromSpec_primeIdealOf ⟨w, trivial⟩
  rw [IsAffineOpen.fromSpec_top] at h
  exact h

lemma mem_primeIdealOf_top_iff (R : CommRingCat.{u}) (x : Spec R) (g : Γ(Spec R, ⊤)) :
    g ∈ ((isAffineOpen_top (Spec R)).primeIdealOf ⟨x, trivial⟩).asIdeal ↔
      (Scheme.ΓSpecIso R).hom g ∈ (x : PrimeSpectrum R).asIdeal := by
  have h := (isAffineOpen_top (Spec R)).fromSpec_primeIdealOf ⟨x, trivial⟩
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at h
  have h2 := congrArg (fun y : Spec R => (y : PrimeSpectrum R).asIdeal) h
  simp only at h2
  rw [← h2]
  change _ ↔ _ ∈ (PrimeSpectrum.comap (Scheme.ΓSpecIso R).inv.hom _).asIdeal
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, ← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]

lemma mem_pointPrime_specVariety_iff (B : Type u) [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsReduced B]
    (x : (specVariety (k := k) B).scheme) (g : Γ((specVariety (k := k) B).scheme, ⊤)) :
    g ∈ (primeOfPoint (specVariety (k := k) B) inferInstance x).asIdeal ↔
      (Scheme.ΓSpecIso (CommRingCat.of B)).hom g ∈ (x : PrimeSpectrum B).asIdeal := by
  exact mem_primeIdealOf_top_iff (CommRingCat.of B) x g

lemma isoSpec_inv_injective (X : Scheme.{u}) [IsAffine X] {a b : Spec Γ(X, ⊤)} (h : X.isoSpec.inv a = X.isoSpec.inv b) :
    a = b := by
  have h' := congrArg X.isoSpec.hom h
  simpa [← Scheme.Hom.comp_apply] using h'

lemma mem_map_iff_of_equiv_comp {A C D : Type u} [CommRing A] [CommRing C] [CommRing D] (φ : A →+* C) (e : D ≃+* C)
    (I : Ideal A) (ψ : A →+* D) (h : ∀ a, ψ a = e.symm (φ a)) (g : D) : g ∈ I.map ψ ↔ e g ∈ I.map φ := by
  have hψ : ψ = (e.symm : C →+* D).comp φ := RingHom.ext h
  rw [hψ, ← Ideal.map_map, Ideal.map_comap_of_equiv, Ideal.mem_comap]
  rfl

theorem exists_generic_point_on_smooth_cover [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] {j : ℕ} (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k)
    [IsAffine W.scheme] (w : W.scheme) (hgen : R.IsGenericSingularPoint W w) (hIS : singularLocusIdeal R W = (primeOfPoint W inferInstance w).asIdeal)
    (B : Type u) [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsReduced B] [Algebra Γ(W.scheme, ⊤) B]
    [IsScalarTower k Γ(W.scheme, ⊤) B] (hB : (algebraMap Γ(W.scheme, ⊤) B).Smooth)
    (hP : ((singularLocusIdeal R W).map (algebraMap Γ(W.scheme, ⊤) B)).IsPrime)
    (hc : ((singularLocusIdeal R W).map (algebraMap Γ(W.scheme, ⊤) B)).comap (algebraMap Γ(W.scheme, ⊤) B) = singularLocusIdeal R W) :
    ∃ w' : (specVariety (k := k) B).scheme, (specSmoothHom W B hB).f w' = w ∧ R.IsGenericSingularPoint (specVariety (k := k) B) w' ∧
      singularLocusIdeal R (specVariety (k := k) B) = (primeOfPoint (specVariety (k := k) B) inferInstance w').asIdeal ∧
      singularLocusIdeal R (specVariety (k := k) B) = (singularLocusIdeal R W).map (specSmoothHom W B hB).f.appTop.hom := by
  have hmap : ∀ y : (specVariety (k := k) B).scheme,
      (specSmoothHom W B hB).f y =
        W.scheme.isoSpec.inv (PrimeSpectrum.comap (algebraMap Γ(W.scheme, ⊤) B) y) := fun _ => rfl
  let x₀ : PrimeSpectrum B := ⟨(singularLocusIdeal R W).map (algebraMap Γ(W.scheme, ⊤) B), hP⟩
  have hcomap_x : PrimeSpectrum.comap (algebraMap Γ(W.scheme, ⊤) B) x₀ = primeOfPoint W inferInstance w := by
    apply PrimeSpectrum.ext
    rw [PrimeSpectrum.comap_asIdeal]
    exact hc.trans hIS
  let x : (specVariety (k := k) B).scheme := x₀
  have hfw : (specSmoothHom W B hB).f x = w :=
    (hmap x).trans ((congrArg W.scheme.isoSpec.inv hcomap_x).trans (isoSpec_inv_pointPrime W w))
  have hcan := singular_locus_ideal_canonical k p j R W (specVariety (k := k) B) inferInstance inferInstance
    (specSmoothHom W B hB)
  refine ⟨x, hfw, ?_, ?_, hcan.symm⟩
  · refine (SmoothBaseChangeOfTower.isGenericSingular_iff R (specSmoothHom W B hB) x).mpr ⟨?_, ?_⟩
    · rw [hfw]; exact hgen
    · intro y hy hsp
      have hy₁ := isoSpec_inv_injective W.scheme ((hmap y).symm.trans (hy.trans (hmap x)))
      have hy₂ : Ideal.comap (algebraMap Γ(W.scheme, ⊤) B) (PrimeSpectrum.asIdeal (R := B) y) =
          (primeOfPoint W inferInstance w).asIdeal := congrArg PrimeSpectrum.asIdeal (hy₁.trans hcomap_x)
      have hle : PrimeSpectrum.asIdeal (R := B) y ≤ x₀.asIdeal :=
        (PrimeSpectrum.le_iff_specializes (R := B) y x₀).mpr hsp
      have hge : x₀.asIdeal ≤ PrimeSpectrum.asIdeal (R := B) y := by
        change (singularLocusIdeal R W).map (algebraMap Γ(W.scheme, ⊤) B) ≤ _
        rw [Ideal.map_le_iff_le_comap, hy₂]
        exact hIS.le
      exact PrimeSpectrum.ext (le_antisymm hle hge)
  · ext g
    rw [← hcan, mem_pointPrime_specVariety_iff]
    have hg := specSmoothHom_globalSections W B hB
    refine mem_map_iff_of_equiv_comp (algebraMap Γ(W.scheme, ⊤) B)
      (Scheme.ΓSpecIso (CommRingCat.of B)).commRingCatIsoToRingEquiv (singularLocusIdeal R W)
      (specSmoothHom W B hB).f.appTop.hom ?_ g
    intro a
    rw [hg]
    rfl

end Desingularization.FunctorialResolution.SetupOverBase
