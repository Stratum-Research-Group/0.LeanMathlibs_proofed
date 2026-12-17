import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FrobeniusPushforward.FrobeniusFiniteness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalResolutionDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompletionTensorIdealMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompletionNoetherianComplete
open IsLocalRing Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness TensorProduct CategoryTheory
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.KunzTheorem.FrobeniusPushforwardFiniteness

def FrobeniusPushforward (_p : ℕ) (R : Type u) : Type u := R

instance instCommRingFr (p : ℕ) (R : Type u) [CommRing R] : CommRing (FrobeniusPushforward p R) := inferInstanceAs (CommRing R)

def equivFrobeniusPushforward (p : ℕ) (R : Type u) [CommRing R] : R ≃+* FrobeniusPushforward p R := RingEquiv.refl R

variable {p : ℕ} [hp : Fact p.Prime]

noncomputable instance instAlgebraFrobeniusPushforward (A C : Type u) [CommRing A] [CommRing C] [CharP C p] [Algebra A C] : Algebra A (FrobeniusPushforward p C) :=
  (((equivFrobeniusPushforward p C).toRingHom.comp (frobenius C p)).comp (algebraMap A C)).toAlgebra

theorem algebraMap_frobeniusPushforward {A C : Type u} [CommRing A] [CommRing C] [CharP C p] [Algebra A C] (a : A) :
    algebraMap A (FrobeniusPushforward p C) a = equivFrobeniusPushforward p C (algebraMap A C a ^ p) := rfl

instance instIsScalarTowerFr (A C : Type u) [CommRing A] [CommRing C] [CharP C p] [Algebra A C] :
    IsScalarTower A C (FrobeniusPushforward p C) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

variable (p) (A C : Type u) [CommRing A] [CommRing C] [CharP A p] [CharP C p] [Algebra A C]

noncomputable def frobeniusPushforwardMap : FrobeniusPushforward p A →ₐ[A] FrobeniusPushforward p C :=
  { ((equivFrobeniusPushforward p C).toRingHom.comp (algebraMap A C)).comp (equivFrobeniusPushforward p A).symm.toRingHom with
    commutes' := fun a => congrArg (equivFrobeniusPushforward p C) (map_pow (algebraMap A C) a p) }

noncomputable def relativeFrobenius : C ⊗[A] FrobeniusPushforward p A →ₐ[C] FrobeniusPushforward p C :=
  Algebra.TensorProduct.lift (Algebra.ofId C (FrobeniusPushforward p C)) (frobeniusPushforwardMap p A C) fun _ _ => Commute.all _ _

variable {p A C}
theorem relativeFrobenius_tmul (c : C) (a : A) : relativeFrobenius p A C (c ⊗ₜ equivFrobeniusPushforward p A a) = equivFrobeniusPushforward p C (c ^ p * algebraMap A C a) := by
  simp only [relativeFrobenius, Algebra.TensorProduct.lift_tmul]; rfl

variable (p A C)

abbrev IsFrobeniusPushout : Prop := IsPushout (CommRingCat.ofHom (frobenius A p)) (CommRingCat.ofHom (algebraMap A C))
  (CommRingCat.ofHom (algebraMap A C)) (CommRingCat.ofHom (frobenius C p))

theorem isPushout_frobenius_tensorProduct : IsPushout (CommRingCat.ofHom (frobenius A p)) (CommRingCat.ofHom (algebraMap A C))
    (CommRingCat.ofHom (S := C ⊗[A] FrobeniusPushforward p A) (Algebra.TensorProduct.includeRight.toRingHom.comp (equivFrobeniusPushforward p A).toRingHom))
    (CommRingCat.ofHom (S := C ⊗[A] FrobeniusPushforward p A) Algebra.TensorProduct.includeLeftRingHom) :=
  (CommRingCat.isPushout_tensorProduct A C (FrobeniusPushforward p A)).flip

theorem isFrobeniusPushout_iff_bijective_relativeFrobenius : IsFrobeniusPushout p A C ↔ Function.Bijective (relativeFrobenius p A C) := by
  let Φ : C ⊗[A] FrobeniusPushforward p A →+* C := (equivFrobeniusPushforward p C).symm.toRingHom.comp (relativeFrobenius p A C).toRingHom
  have h1 : CommRingCat.ofHom (S := C ⊗[A] FrobeniusPushforward p A) (Algebra.TensorProduct.includeRight.toRingHom.comp (equivFrobeniusPushforward p A).toRingHom) ≫
      CommRingCat.ofHom Φ = CommRingCat.ofHom (algebraMap A C) := by
    ext a
    exact (congrArg (equivFrobeniusPushforward p C).symm (relativeFrobenius_tmul (p := p) (1 : C) a)).trans (by simp)
  have h2 : CommRingCat.ofHom (S := C ⊗[A] FrobeniusPushforward p A) Algebra.TensorProduct.includeLeftRingHom ≫ CommRingCat.ofHom Φ =
      CommRingCat.ofHom (frobenius C p) := by
    ext c
    exact (congrArg (equivFrobeniusPushforward p C).symm (relativeFrobenius_tmul (p := p) c (1 : A))).trans (by simp [frobenius_def])
  constructor
  · intro h
    have e : CommRingCat.ofHom Φ = ((isPushout_frobenius_tensorProduct p A C).isoIsPushout _ _ h).hom :=
      (isPushout_frobenius_tensorProduct p A C).hom_ext (by rw [h1, IsPushout.inl_isoIsPushout_hom]) (by rw [h2, IsPushout.inr_isoIsPushout_hom])
    have : IsIso (CommRingCat.ofHom Φ) := e ▸ inferInstance
    exact ConcreteCategory.bijective_of_isIso (CommRingCat.ofHom Φ)
  · intro h
    let e := (RingEquiv.ofBijective Φ h).toCommRingCatIso
    exact (isPushout_frobenius_tensorProduct p A C).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e (by simp) (by simp)
      (by rw [Iso.refl_hom, Category.id_comp]; exact h1) (by rw [Iso.refl_hom, Category.id_comp]; exact h2)

variable {p A C}

theorem isPBasis_algebraMap_of_isFrobeniusPushout (h : IsFrobeniusPushout p A C) {ι : Type} [Fintype ι] [DecidableEq ι] {t : ι → A} (ht : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p t) :
    Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (algebraMap A C ∘ t) := by
  classical
  have hb := (isFrobeniusPushout_iff_bijective_relativeFrobenius p A C).1 h
  let v : (ι → Fin p) → FrobeniusPushforward p A := fun I => equivFrobeniusPushforward p A (pMonomial p t I)
  have hv : ∀ a : (ι → Fin p) → A, ∑ I, a I • v I = equivFrobeniusPushforward p A (∑ I, pMonomial p t I * a I ^ p) := fun a => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun I _ => by rw [Algebra.smul_def, algebraMap_frobeniusPushforward, ← map_mul, mul_comm]; rfl
  let b : Module.Basis (ι → Fin p) A (FrobeniusPushforward p A) := Module.Basis.mk (v := v)
    (Fintype.linearIndependent_iff.2 fun a ha => PBasisComponents.isPIndependent_of_isPBasis p ht a ((equivFrobeniusPushforward p A).injective (by rw [← hv, ha, map_zero])))
    (fun x _ => by
      obtain ⟨a, ha, -⟩ := ht ((equivFrobeniusPushforward p A).symm x)
      rw [← (equivFrobeniusPushforward p A).apply_symm_apply x, ha, ← hv]
      exact Submodule.sum_mem _ fun I _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨I, rfl⟩))
  let b' := b.baseChange C
  have hΦ : ∀ x : (ι → Fin p) → C, relativeFrobenius p A C (∑ I, x I • b' I) = equivFrobeniusPushforward p C (∑ I, pMonomial p (algebraMap A C ∘ t) I * x I ^ p) :=
    fun x => by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Module.Basis.baseChange_apply, Module.Basis.mk_apply, smul_tmul', smul_eq_mul, mul_one, relativeFrobenius_tmul, ResiduePIndependence.map_pMonomial, mul_comm]
  refine ResiduePIndependence.isPBasis_of_isPIndependent_of_forall_exists_sum _ (fun x hx I => ?_) fun f => ?_
  · have h0 : ∑ I, x I • b' I = 0 := hb.1 (by rw [hΦ, hx, map_zero, map_zero])
    exact Fintype.linearIndependent_iff.1 b'.linearIndependent x h0 I
  · obtain ⟨y, hy⟩ := hb.2 (equivFrobeniusPushforward p C f)
    exact ⟨b'.repr y, (equivFrobeniusPushforward p C).injective (by rw [← hΦ, b'.sum_repr, hy])⟩

theorem isFrobeniusPushout_tensorProduct (h : IsFrobeniusPushout p A C) (K : Type u) [CommRing K] [CharP K p] [Algebra A K] [CharP (C ⊗[A] K) p] :
    letI := Algebra.TensorProduct.rightAlgebra (R := A) (A := C) (B := K); IsFrobeniusPushout p K (C ⊗[A] K) := by
  letI := Algebra.TensorProduct.rightAlgebra (R := A) (A := C) (B := K)
  have s := (CommRingCat.isPushout_tensorProduct A C K).flip
  have big := h.paste_horiz s
  have e1 : CommRingCat.ofHom (frobenius A p) ≫ CommRingCat.ofHom (algebraMap A K) =
      CommRingCat.ofHom (algebraMap A K) ≫ CommRingCat.ofHom (frobenius K p) := by
    ext a; simp [frobenius_def]
  have e2 : CommRingCat.ofHom (frobenius C p) ≫ CommRingCat.ofHom (S := C ⊗[A] K) Algebra.TensorProduct.includeLeftRingHom =
      CommRingCat.ofHom (S := C ⊗[A] K) Algebra.TensorProduct.includeLeftRingHom ≫ CommRingCat.ofHom (frobenius (C ⊗[A] K) p) := by
    ext a; simp [frobenius_def]
  rw [e1, e2] at big
  refine IsPushout.of_left big ?_ s
  ext a; simp [frobenius_def]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.KunzTheorem.FrobeniusPushforwardFiniteness
