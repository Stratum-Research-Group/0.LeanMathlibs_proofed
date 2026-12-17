import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.IntegralClosurePowers
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.AffineIdealSheaves
open AlgebraicGeometry CategoryTheory

universe u

section

variable {R : Type u} [CommRing R]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.specGlobalSectionsIso_hom_inv_apply (a : R) :
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom a) = a := by
  rw [← CommRingCat.comp_apply, Iso.inv_hom_id]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.globalIdealOfSpec_specIdealSheaf (I : Ideal R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (_root_.Desingularization.Blowup.specIdealSheaf I) = (I : Set R) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen
  rw [_root_.Desingularization.Blowup.specIdealSheaf_ideal_top]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hle : Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom I ≤
        Ideal.comap (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom I :=
      Ideal.map_le_iff_le_comap.2 fun a ha => by
        show (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom a) ∈ I
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.specGlobalSectionsIso_hom_inv_apply]; exact ha
    exact hle hy
  · intro hx
    exact ⟨_, Ideal.mem_map_of_mem _ hx, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.specGlobalSectionsIso_hom_inv_apply x⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.mem_support_specIdealSheaf_iff (I : Ideal R) (x : Spec (CommRingCat.of R)) :
    x ∈ (_root_.Desingularization.Blowup.specIdealSheaf I).support ↔ x ∈ (Spec (CommRingCat.of R)).zeroLocus (U := ⊤)
      (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom I : Set Γ(Spec (CommRingCat.of R), ⊤)) := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨⊤, isAffineOpen_top _⟩) (by trivial),
    _root_.Desingularization.Blowup.specIdealSheaf_ideal_top]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.zeroLocus_prod {ι : Type*} (L : Finset ι) (f : ι → Γ(Spec (CommRingCat.of R), ⊤)) :
    (Spec (CommRingCat.of R)).zeroLocus (U := ⊤) {∏ l ∈ L, f l} =
      ⋃ l ∈ L, (Spec (CommRingCat.of R)).zeroLocus (U := ⊤) {f l} := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    rw [Scheme.zeroLocus_singleton, Scheme.basicOpen_of_isUnit _ isUnit_one]
    simp
  | insert a L ha ih =>
    rw [Finset.prod_insert ha, ← Set.singleton_mul_singleton, Scheme.zeroLocus_setMul, ih,
      Finset.set_biUnion_insert]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.mem_radical_of_support_subset (I : Ideal R) (g : R)
    (h : ((_root_.Desingularization.Blowup.specIdealSheaf I).support : Set (Spec (CommRingCat.of R))) ⊆
      (Spec (CommRingCat.of R)).zeroLocus (U := ⊤) {(Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom g}) :
    g ∈ I.radical := by
  set X := Spec (CommRingCat.of R)
  set J := Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom I
  have h1 : X.zeroLocus (U := ⊤) (J : Set Γ(X, ⊤)) ⊆
      X.zeroLocus (U := ⊤) {(Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom g} := by
    intro x hx
    exact h ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.mem_support_specIdealSheaf_iff I x).2 hx)
  have h2 := Set.preimage_mono (f := X.isoSpec.inv.base) h1
  rw [Scheme.isoSpec_inv_preimage_zeroLocus, Scheme.isoSpec_inv_preimage_zeroLocus,
    ← PrimeSpectrum.zeroLocus_span ({_} : Set Γ(X, ⊤))] at h2
  obtain ⟨n, hn⟩ := (PrimeSpectrum.zeroLocus_subset_zeroLocus_iff _ _).1 h2 (Ideal.subset_span rfl)
  refine ⟨n, ?_⟩
  rw [← map_pow] at hn
  have hle : J ≤ Ideal.comap (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom I :=
    Ideal.map_le_iff_le_comap.2 fun a ha => by
      show (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom a) ∈ I
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.specGlobalSectionsIso_hom_inv_apply]; exact ha
  have := hle hn
  simpa [Ideal.mem_comap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.specGlobalSectionsIso_hom_inv_apply] using this

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.AffineIdealSheaves
