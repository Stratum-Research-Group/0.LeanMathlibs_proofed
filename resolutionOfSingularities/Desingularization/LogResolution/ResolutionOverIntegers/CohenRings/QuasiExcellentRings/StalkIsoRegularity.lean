import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalResolutionReduction

open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ResolvesByBlowupOfLocalResolution

theorem isIso_stalkMap_of_flat_of_isPreimmersion {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] [IsPreimmersion f]
    (x : X) : IsIso (f.stalkMap x) := by
  have hsurj : Function.Surjective (f.stalkMap x).hom := f.stalkMap_surjective x
  letI : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  have : Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := Flat.stalkMap f x
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  have hff : Module.FaithfullyFlat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hinj : Function.Injective (f.stalkMap x).hom :=
    RingHom.FaithfullyFlat.injective (f := (f.stalkMap x).hom) hff
  exact (ConcreteCategory.isIso_iff_bijective _).2 ⟨hinj, hsurj⟩

theorem instFlatFromSpecStalkOfScheme (X : Scheme.{u}) (x : X) : Flat (X.fromSpecStalk x) := by
  obtain ⟨⟨U, hU⟩, hxU⟩ := X.exists_affineOpens_mem x
  replace hU : IsAffineOpen U := hU
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hxU]
  unfold IsAffineOpen.fromSpecStalk
  have hfl : Flat (Spec.map (X.presheaf.germ U x hxU)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    letI : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hxU).hom.toAlgebra
    have hloc := hU.isLocalization_stalk ⟨x, hxU⟩
    exact IsLocalization.flat (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
  have h2 : Flat hU.fromSpec := inferInstance
  exact MorphismProperty.comp_mem _ _ _ hfl h2

theorem quasiCompact_fromSpecStalk (X : Scheme.{u}) [IsNoetherian X] (x : X) : QuasiCompact (X.fromSpecStalk x) := by
  infer_instance

theorem isRegularLocalRing_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) [IsIso (f.stalkMap x)]
    (h : IsRegularLocalRing (Y.presheaf.stalk (f x))) : IsRegularLocalRing (X.presheaf.stalk x) := by
  exact IsRegularLocalRing.of_ringEquiv (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv

theorem isRegularLocalRing_image_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) [IsIso (f.stalkMap x)]
    (h : IsRegularLocalRing (X.presheaf.stalk x)) : IsRegularLocalRing (Y.presheaf.stalk (f x)) := by
  exact IsRegularLocalRing.of_ringEquiv (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv.symm

theorem exists_mem_forall_specializes_eq {X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X] (Z : Set X)
    (hZ : IsClosed Z) (hne : Z.Nonempty) : ∃ x ∈ Z, ∀ y ∈ Z, y ⤳ x → y = x := by
  obtain ⟨S, hS, hZS⟩ := TopologicalSpace.NoetherianSpace.exists_finset_irreducible ⟨Z, hZ⟩
  have hZS' : Z = ⋃ k ∈ S, (k : Set X) := by
    have := congrArg (fun c : TopologicalSpace.Closeds X => (c : Set X)) hZS
    simpa [Finset.sup_id_eq_sSup, (TopologicalSpace.Closeds.isClosed _).closure_eq] using this
  have hSne : S.Nonempty := by
    obtain ⟨z, hz⟩ := hne
    rw [hZS'] at hz
    obtain ⟨k, hk, -⟩ := Set.mem_iUnion₂.1 hz
    exact ⟨k, hk⟩
  obtain ⟨C, hCmax⟩ := S.exists_maximal hSne
  have hCirr : IsIrreducible (C : Set X) := hS ⟨C, hCmax.prop⟩
  have hgen := hCirr.isGenericPoint_genericPoint C.isClosed
  have hCZ : (C : Set X) ⊆ Z := by
    rw [hZS']
    exact Set.subset_biUnion_of_mem (u := fun k : TopologicalSpace.Closeds X => (k : Set X)) hCmax.prop
  refine ⟨hCirr.genericPoint, hCZ hgen.mem, fun y hy hyx => ?_⟩
  rw [hZS'] at hy
  obtain ⟨D, hD, hyD⟩ := Set.mem_iUnion₂.1 hy
  have hCle : C ≤ D := by
    intro c hc
    have h1 : hCirr.genericPoint ⤳ c := hgen.specializes_iff_mem.2 hc
    exact (hyx.trans h1).mem_closed D.isClosed hyD
  have hDle : D ≤ C := hCmax.2 hD hCle
  have hxy : hCirr.genericPoint ⤳ y := hgen.specializes_iff_mem.2 (hDle hyD)
  exact (hyx.antisymm hxy).eq

theorem isReduced_of_iso {A B : CommRingCat.{u}} (i : A ≅ B) [_root_.IsReduced B] : _root_.IsReduced A := by
  exact isReduced_of_injective i.hom.hom i.commRingCatIsoToRingEquiv.injective

theorem isReduced_sections_of_le_preimage_of_isIso {X X₁ : Scheme.{u}} [AlgebraicGeometry.IsReduced X] (π : X₁ ⟶ X) (U : X.Opens)
    [IsIso (π ∣_ U)] (W : X₁.Opens) (hW : W ≤ π ⁻¹ᵁ U) : _root_.IsReduced Γ(X₁, W) := by
  have : AlgebraicGeometry.IsReduced (π ⁻¹ᵁ U).toScheme := isReduced_of_isOpenImmersion (π ∣_ U)
  have : AlgebraicGeometry.IsReduced (Scheme.Opens.toScheme (X := X₁) W) :=
    isReduced_of_isOpenImmersion (X₁.homOfLE hW)
  exact isReduced_of_iso (Scheme.Opens.topIso (X := X₁) W).symm

theorem isReduced_of_isBlowupAlongIdealSheaf {X X₁ : Scheme.{u}} [AlgebraicGeometry.IsReduced X] {π : X₁ ⟶ X}
    {Z : X.IdealSheafData} (h : Desingularization.Blowup.IsBlowupAlongIdealSheaf π Z) : AlgebraicGeometry.IsReduced X₁ := by
  have hiso : IsIso (π ∣_ Z.support.compl) := Desingularization.Blowup.blowupIsIsoOffCenter X X₁ π Z h
  have hsec : ∀ y : X₁, ∃ V : X₁.affineOpens, y ∈ (V : X₁.Opens) ∧ _root_.IsReduced Γ(X₁, V) := by
    intro y
    obtain ⟨V, g, hyV, hg, hJ⟩ := h.1 y
    refine ⟨V, hyV, ⟨fun s hs => ?_⟩⟩
    have hle : X₁.basicOpen g ≤ (TopologicalSpace.Opens.map π.base).obj Z.support.compl := by
      intro z hz
      show π z ∈ (Z.support.compl : Set X)
      intro hzZ
      have hzJ : z ∈ (Z.comap π).support :=
        Scheme.IdealSheafData.mem_support_comap.2 hzZ
      have hzV : z ∈ (V : X₁.Opens) := X₁.basicOpen_le g hz
      have := (Scheme.IdealSheafData.mem_support_iff_of_mem hzV).1 hzJ
      rw [Scheme.mem_zeroLocus_iff] at this
      exact this g (by rw [hJ]; exact Ideal.subset_span rfl) hz
    have hred := isReduced_sections_of_le_preimage_of_isIso π Z.support.compl (X₁.basicOpen g) hle
    have h0 : algebraMap Γ(X₁, V) Γ(X₁, X₁.basicOpen g) s = 0 :=
      hred.eq_zero _ (hs.map (algebraMap Γ(X₁, V) Γ(X₁, X₁.basicOpen g)))
    have hloc := V.2.isLocalization_basicOpen g
    obtain ⟨⟨m, n, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers g) _ s).1 h0
    exact (pow_mem hg n).2 s (by rw [mul_comm]; exact hm)
  have : ∀ y : X₁, _root_.IsReduced (X₁.presheaf.stalk y) := by
    intro y
    obtain ⟨V, hyV, hV⟩ := hsec y
    letI : Algebra Γ(X₁, V) (X₁.presheaf.stalk y) := (X₁.presheaf.germ V y hyV).hom.toAlgebra
    have hloc := V.2.isLocalization_stalk ⟨y, hyV⟩
    exact isReduced_localizationPreserves (V.2.primeIdealOf ⟨y, hyV⟩).asIdeal.primeCompl _ hV
  exact isReduced_of_isReduced_stalk X₁

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ResolvesByBlowupOfLocalResolution
