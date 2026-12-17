import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.HenselianSections
import Mathlib.RingTheory.Unramified.LocalStructure
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.StandardEtaleSections
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.structureMapOnOpen {L : Type u} [CommRing L] {P : Scheme.{u}} (f : P ⟶ Spec (CommRingCat.of L)) (W : P.Opens) :
    L →+* Γ(P, W) :=
  (f.appLE ⊤ W (fun _ _ => trivial)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.fromSpec_comp_eq_spec_structureMapOnOpen {L : Type u} [CommRing L] {P : Scheme.{u}} (f : P ⟶ Spec (CommRingCat.of L)) {W : P.Opens}
    (hW : IsAffineOpen W) : hW.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.structureMapOnOpen f W)) := by
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hW (fun _ _ => trivial),
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.structureMapOnOpen_etale {L : Type u} [CommRing L] {P : Scheme.{u}} (f : P ⟶ Spec (CommRingCat.of L)) [Etale f]
    {W : P.Opens} (hW : IsAffineOpen W) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.structureMapOnOpen f W).Etale := by
  have h1 := HasRingHomProperty.appLE (P := @Etale) f inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨W, hW⟩
    (fun _ _ => trivial)
  exact RingHom.Etale.respectsIso.2 (f.appLE ⊤ W (fun _ _ => trivial)).hom
    (Scheme.ΓSpecIso (CommRingCat.of L)).commRingCatIsoToRingEquiv.symm h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.etale_lift_of_standard_etale_sections {L T : Type u} [CommRing L] [CommRing T] (m : PrimeSpectrum L)
    (hsec : ∀ (C : Type u) [CommRing C] [Algebra L C] [Algebra.IsStandardEtale L C] (Q : Ideal C) [Q.IsPrime],
      m.asIdeal ≤ Q.comap (algebraMap L C) → Nonempty (C →ₐ[L] L))
    {V : Scheme.{u}} (c : Spec (CommRingCat.of T) ⟶ V) [Etale c] (ψ : Spec (CommRingCat.of L) ⟶ V)
    (hm : ψ.base m ∈ Set.range c.base) :
    ∃ η : T →+* L, Spec.map (CommRingCat.ofHom η) ≫ c = ψ := by
  obtain ⟨t, ht⟩ := hm
  obtain ⟨z, hz1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := ψ) (g := c) m t ht.symm
  obtain ⟨_, ⟨W, hW, rfl⟩, hzW, -⟩ :=
    (pullback ψ c).isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  have hW : IsAffineOpen W := hW
  let B := Γ(pullback ψ c, W)
  let φ : L →+* B := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.structureMapOnOpen (pullback.fst ψ c) W
  letI : Algebra L B := φ.toAlgebra
  haveI : Algebra.Etale L B := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.structureMapOnOpen_etale (pullback.fst ψ c) hW
  let Qp := hW.primeIdealOf ⟨z, hzW⟩
  haveI : Qp.asIdeal.IsPrime := Qp.2
  haveI : Algebra.IsEtaleAt L Qp.asIdeal := Algebra.FormallyEtale.comp L B _
  obtain ⟨f, hfQ, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := L) Qp.asIdeal
  let C := Localization.Away f
  have hdisj : Disjoint (Submonoid.powers f : Set B) (Qp.asIdeal : Set B) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact hfQ (Qp.2.mem_of_pow_mem n hn)
  haveI hQ' : (Qp.asIdeal.map (algebraMap B C)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f) C _ Qp.2 hdisj
  have hcomap : (Qp.asIdeal.map (algebraMap B C)).comap (algebraMap B C) = Qp.asIdeal :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers f) C Qp.2 hdisj
  have hmQ : m.asIdeal = Qp.asIdeal.comap φ := by
    have h1 : (hW.fromSpec ≫ pullback.fst ψ c).base Qp = m := by
      change (pullback.fst ψ c).base (hW.fromSpec.base Qp) = m
      rw [hW.fromSpec_primeIdealOf]; exact hz1
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.fromSpec_comp_eq_spec_structureMapOnOpen (pullback.fst ψ c) hW] at h1
    rw [← h1]; rfl
  obtain ⟨σ⟩ := hsec C (Qp.asIdeal.map (algebraMap B C)) (by
    rw [hmQ, IsScalarTower.algebraMap_eq L B C, ← Ideal.comap_comap, hcomap]; rfl)
  let sec : Spec (CommRingCat.of L) ⟶ pullback ψ c :=
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫ hW.fromSpec
  have hsec1 : sec ≫ pullback.fst ψ c = 𝟙 _ := by
    simp only [sec, Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.fromSpec_comp_eq_spec_structureMapOnOpen (pullback.fst ψ c) hW, ← Spec.map_comp]
    rw [← Spec.map_id]
    congr 1
    ext a
    show σ (algebraMap B C (φ a)) = a
    have : algebraMap B C (φ a) = algebraMap L C a := (IsScalarTower.algebraMap_apply L B C a).symm
    rw [this, σ.commutes]; rfl
  refine ⟨(Spec.preimage (sec ≫ pullback.snd ψ c)).hom, ?_⟩
  rw [CommRingCat.ofHom_hom, Spec.map_preimage, Category.assoc, ← pullback.condition, ← Category.assoc, hsec1,
    Category.id_comp]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.StandardEtaleSections
