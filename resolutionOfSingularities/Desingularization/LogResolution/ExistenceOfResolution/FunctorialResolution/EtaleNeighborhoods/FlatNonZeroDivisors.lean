import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.EmbeddedSetup
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.RegularStalksAndZeroLoci
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.DerivativeIdeal.IdealSheafOrder
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.DerivativeIdeal.OrderPullback
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.FlatNonZeroDivisors
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.mem_map_of_mul_mem_map_of_flat {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B]
    (𝔞 : Ideal A) (t : A) (ht : ∀ s, t * s ∈ 𝔞 → s ∈ 𝔞) (s : B)
    (hs : algebraMap A B t * s ∈ 𝔞.map (algebraMap A B)) : s ∈ 𝔞.map (algebraMap A B) := by
  set 𝔟 := 𝔞.map (algebraMap A B)
  let f : (A ⧸ 𝔞) →ₗ[A] (B ⧸ 𝔟) :=
    (Ideal.quotientMapₐ 𝔟 (Algebra.ofId A B) Ideal.le_comap_map).toLinearMap
  let e : B ⊗[A] (A ⧸ 𝔞) ≃ₗ[B] B ⧸ 𝔟 :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B 𝔞).symm.toLinearEquiv
  have hf : IsBaseChange B f := by
    refine IsBaseChange.of_equiv e (fun x => ?_)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp [e, f, Algebra.TensorProduct.quotIdealMapEquivTensorQuot_symm_tmul, Algebra.smul_def]
    rfl
  have hreg : IsSMulRegular (A ⧸ 𝔞) t := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk 𝔞 (t * a) = Ideal.Quotient.mk 𝔞 (t * b) at hxy
    rw [Ideal.Quotient.eq] at hxy ⊢
    exact ht _ (by rw [mul_sub]; exact hxy)
  have hreg' := hreg.of_flat_of_isBaseChange hf
  have h0 : algebraMap A B t • (Ideal.Quotient.mk 𝔟 s) = algebraMap A B t • (0 : B ⧸ 𝔟) := by
    rw [smul_zero]
    change Ideal.Quotient.mk 𝔟 (algebraMap A B t * s) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact hs
  have := hreg' h0
  rwa [Ideal.Quotient.eq_zero_iff_mem] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.exists_affineOpen_mem {X : Scheme.{u}} (x : X) : ∃ U : X.affineOpens, x ∈ U.1 := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩, hxU⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.mem_ideal_of_forall_germ_mem_stalkIdeal {X : Scheme.{u}} (J : X.IdealSheafData) (U : X.affineOpens) (g : Γ(X, U.1))
    (h : ∀ (x : X) (hx : x ∈ U.1), (X.presheaf.germ U.1 x hx).hom g ∈ _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal J x) :
    g ∈ J.ideal U := by
  have hU : IsAffineOpen U.1 := U.2
  have key : ∀ (x : X) (hx : x ∈ U.1), ∃ t : Γ(X, U.1), t * g ∈ J.ideal U ∧ x ∈ X.basicOpen t := by
    intro x hx
    let _ : Algebra Γ(X, U.1) (X.presheaf.stalk x) := (X.presheaf.germ U.1 x hx).hom.toAlgebra
    have hloc : IsLocalization (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (X.presheaf.stalk x) :=
      IsAffineOpen.isLocalization_stalk hU ⟨x, hx⟩
    have hmem : algebraMap Γ(X, U.1) (X.presheaf.stalk x) g ∈
        (J.ideal U).map (algebraMap Γ(X, U.1) (X.presheaf.stalk x)) := by
      have hh := h x hx
      rwa [_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_eq_map_germ J x U hx] at hh
    obtain ⟨t, htM, htg⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (X.presheaf.stalk x) (J.ideal U) g).mp hmem
    refine ⟨t, htg, (Scheme.mem_basicOpen X t x hx).mpr ?_⟩
    exact IsLocalization.map_units (X.presheaf.stalk x)
      (⟨t, htM⟩ : (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)
  have hUeq : (⨆ t : {t : Γ(X, U.1) // t * g ∈ J.ideal U}, X.basicOpen t.1) = U.1 := by
    refine le_antisymm (iSup_le fun t => X.basicOpen_le t.1) (fun x hx => ?_)
    obtain ⟨t, htg, hxt⟩ := key x hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨t, htg⟩, hxt⟩
  have hspan : Ideal.span {t : Γ(X, U.1) | t * g ∈ J.ideal U} = ⊤ := by
    apply (IsAffineOpen.iSup_basicOpen_eq_self_iff hU (s := {t : Γ(X, U.1) | t * g ∈ J.ideal U})).mp
    exact hUeq
  have hC : ∀ c ∈ Ideal.span {t : Γ(X, U.1) | t * g ∈ J.ideal U}, c * g ∈ J.ideal U := by
    intro c hc
    induction hc using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => simp
    | add x y _ _ ihx ihy => simpa [add_mul] using (J.ideal U).add_mem ihx ihy
    | smul a x _ ih => simpa [smul_eq_mul, mul_assoc] using (J.ideal U).mul_mem_left a ih
  simpa using hC 1 (by rw [hspan]; exact Submodule.mem_top)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.mem_stalkIdeal_of_mul_nonZeroDivisor {X : Scheme.{u}} (I : X.IdealSheafData) (T : Γ(X, ⊤))
    (H : ∀ (U : X.affineOpens) (g : Γ(X, U.1)), X.presheaf.map (homOfLE le_top).op T * g ∈ I.ideal U →
      g ∈ I.ideal U)
    (x : X) (s : X.presheaf.stalk x) (hs : X.presheaf.germ ⊤ x trivial T * s ∈ _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal I x) :
    s ∈ _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal I x := by
  obtain ⟨U, hxU⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.exists_affineOpen_mem x
  have hU : IsAffineOpen U.1 := U.2
  let _ : Algebra Γ(X, U.1) (X.presheaf.stalk x) := (X.presheaf.germ U.1 x hxU).hom.toAlgebra
  have hloc : IsLocalization (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl (X.presheaf.stalk x) :=
    IsAffineOpen.isLocalization_stalk hU ⟨x, hxU⟩
  obtain ⟨⟨h, d⟩, rfl⟩ := IsLocalization.mk'_surjective (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl s
  have hT : X.presheaf.germ ⊤ x trivial T =
      algebraMap Γ(X, U.1) (X.presheaf.stalk x) (X.presheaf.map (homOfLE le_top).op T) := by
    change _ = (X.presheaf.germ U.1 x hxU).hom (X.presheaf.map (homOfLE le_top).op T)
    rw [TopCat.Presheaf.germ_res_apply]
  rw [_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_eq_map_germ I x U hxU] at hs ⊢
  change _ ∈ (I.ideal U).map (algebraMap Γ(X, U.1) (X.presheaf.stalk x)) at hs ⊢
  rw [hT, ← IsLocalization.mk'_one (M := (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl)
    (X.presheaf.stalk x), ← IsLocalization.mk'_mul, one_mul,
    IsLocalization.mk'_mem_map_algebraMap_iff] at hs
  obtain ⟨c, hcM, hc⟩ := hs
  rw [IsLocalization.mk'_mem_map_algebraMap_iff]
  exact ⟨c, hcM, H U (c * h) (by rw [mul_left_comm]; exact hc)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.nonZeroDivisor_modulo_ideal_of_flat : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.NonZeroDivisorModuloIdealOfFlat.{u} := by
  intro X Y f _ I T H U g hg
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.mem_ideal_of_forall_germ_mem_stalkIdeal
  intro y hy
  have h1 := _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.germ_mem_stalkIdeal (I.comap f) y U hy hg
  rw [map_mul] at h1
  have hT : (Y.presheaf.germ U.1 y hy).hom (Y.presheaf.map (homOfLE le_top).op (f.appTop T)) =
      f.stalkMap y (X.presheaf.germ ⊤ (f y) trivial T) := by
    rw [TopCat.Presheaf.germ_res_apply, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.germ_pullback_global_section]
  rw [hT, _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_comap] at h1
  rw [_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_comap]
  let _ : Algebra (X.presheaf.stalk (f y)) (Y.presheaf.stalk y) := (f.stalkMap y).hom.toAlgebra
  have : Module.Flat (X.presheaf.stalk (f y)) (Y.presheaf.stalk y) := Flat.stalkMap f y
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.mem_map_of_mul_mem_map_of_flat (_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal I (f y)) _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.mem_stalkIdeal_of_mul_nonZeroDivisor I T H (f y)) _ h1

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.FlatNonZeroDivisors
