import Foliation.Curves.Local.Derivations.DerivationKernelSubfield
import Foliation.Algebra.DerivationAlgebraicExtensionStatement

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

@[reducible] noncomputable def algebraOfIntermediateFieldLE {E L : IntermediateField k Ω} (h : E ≤ L) : Algebra E L :=
  (IntermediateField.inclusion h).toRingHom.toAlgebra

theorem exists_derivation_adjoin_algebraicIndependent {ι : Type*} {z : ι → Ω} (hz : AlgebraicIndependent k z)
    (L : IntermediateField k Ω) (hEL : IntermediateField.adjoin k (Set.range z) ≤ L) (v : ι → L) :
    letI := algebraOfIntermediateFieldLE hEL
    ∃ D : Derivation k (IntermediateField.adjoin k (Set.range z)) L,
      ∀ e, D ⟨z e, IntermediateField.subset_adjoin k _ ⟨e, rfl⟩⟩ = v e := by
  letI := algebraOfIntermediateFieldLE hEL
  have hzL : ∀ e, z e ∈ L := fun e => hEL (IntermediateField.subset_adjoin k _ ⟨e, rfl⟩)
  let zL : ι → L := fun e => ⟨z e, hzL e⟩
  let g : MvPolynomial ι k →ₐ[k] TrivSqZeroExt L L :=
    MvPolynomial.aeval (fun e => TrivSqZeroExt.inl (zL e) + TrivSqZeroExt.inr (v e))
  let fstR : TrivSqZeroExt L L →ₐ[k] L := TrivSqZeroExt.fstHom k L L
  have hfst : ∀ p : MvPolynomial ι k, (g p).fst = MvPolynomial.aeval zL p := by
    intro p
    have : fstR.comp g = MvPolynomial.aeval zL := by
      apply MvPolynomial.algHom_ext
      intro e
      simp [g, fstR]
    exact congrArg (fun φ : MvPolynomial ι k →ₐ[k] L => φ p) this
  have hcoe : ∀ p : MvPolynomial ι k, ((MvPolynomial.aeval zL p : L) : Ω) = MvPolynomial.aeval z p := by
    intro p
    have := MvPolynomial.comp_aeval_apply (R := k) (f := zL) (L.val) p
    simpa [zL] using this
  have hunit : ∀ y : nonZeroDivisors (MvPolynomial ι k), IsUnit (g.toRingHom (y : MvPolynomial ι k)) := by
    intro y
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]
    intro h0
    have h1 := hfst (y : MvPolynomial ι k)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h0
    rw [h1] at h0
    have h2 := hcoe (y : MvPolynomial ι k)
    rw [h0] at h2
    have h3 : MvPolynomial.aeval z (y : MvPolynomial ι k) = 0 := by rw [← h2]; rfl
    have := (algebraicIndependent_iff_injective_aeval.mp hz)
    have h4 : (y : MvPolynomial ι k) = 0 := this (by rw [_root_.map_zero]; exact h3)
    exact nonZeroDivisors.coe_ne_zero y h4
  let Ψ0 : FractionRing (MvPolynomial ι k) →+* TrivSqZeroExt L L := IsLocalization.lift hunit
  let eqv := hz.aevalEquivField
  let Ψ : IntermediateField.adjoin k (Set.range z) →+* TrivSqZeroExt L L := Ψ0.comp eqv.symm.toRingEquiv.toRingHom
  have hΨpoly : ∀ p : MvPolynomial ι k, Ψ (eqv (algebraMap _ _ p)) = g p := by
    intro p
    simp only [Ψ, RingHom.comp_apply]
    rw [show eqv.symm.toRingEquiv.toRingHom (eqv (algebraMap _ _ p)) = algebraMap _ _ p by simp]
    exact IsLocalization.lift_eq hunit p
  have hfstΨ : ∀ a : IntermediateField.adjoin k (Set.range z), (Ψ a).fst = algebraMap (IntermediateField.adjoin k (Set.range z)) L a := by
    intro a
    have : (fstR.toRingHom.comp Ψ0) = (algebraMap (IntermediateField.adjoin k (Set.range z)) L).comp eqv.toRingEquiv.toRingHom := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial ι k))
      ext p
      · simp only [RingHom.comp_apply]
        rw [show Ψ0 (algebraMap _ _ (MvPolynomial.C p)) = g (MvPolynomial.C p) from
          IsLocalization.lift_eq hunit _]
        change ((g (MvPolynomial.C p)).fst : Ω) = ((eqv (algebraMap _ _ (MvPolynomial.C p)) :
          IntermediateField.adjoin k (Set.range z)) : Ω)
        rw [hfst, hcoe, hz.aevalEquivField_algebraMap_apply_coe]
      · simp only [RingHom.comp_apply]
        rw [show Ψ0 (algebraMap _ _ (MvPolynomial.X p)) = g (MvPolynomial.X p) from
          IsLocalization.lift_eq hunit _]
        change ((g (MvPolynomial.X p)).fst : Ω) = ((eqv (algebraMap _ _ (MvPolynomial.X p)) :
          IntermediateField.adjoin k (Set.range z)) : Ω)
        rw [hfst, hcoe, hz.aevalEquivField_algebraMap_apply_coe]
    have h2 := congrArg (fun φ : FractionRing (MvPolynomial ι k) →+* L => φ (eqv.symm a)) this
    simpa [Ψ, fstR] using h2
  have hΨk : ∀ c : k, Ψ (algebraMap k (IntermediateField.adjoin k (Set.range z)) c) =
      algebraMap k (TrivSqZeroExt L L) c := by
    intro c
    have h1 : algebraMap k (IntermediateField.adjoin k (Set.range z)) c =
        eqv (algebraMap (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)) (MvPolynomial.C c)) := by
      rw [← AlgEquiv.commutes eqv c]
      congr 1
    rw [h1, hΨpoly, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  refine ⟨Derivation.mk' { toFun := fun a => (Ψ a).snd
                           map_add' := fun a b => by rw [RingHom.map_add]; rfl
                           map_smul' := fun c a => ?_ } ?_, ?_⟩
  · simp only [RingHom.id_apply]
    rw [Algebra.smul_def, _root_.map_mul, hΨk, TrivSqZeroExt.snd_mul, TrivSqZeroExt.algebraMap_eq_inl',
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, smul_zero, add_zero, algebraMap_smul]
  · intro a b
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [_root_.map_mul, TrivSqZeroExt.snd_mul, hfstΨ, hfstΨ, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, smul_eq_mul, Algebra.smul_def, Algebra.smul_def, mul_comm _ (Ψ a).snd,
      add_comm]
  · intro e
    simp only [Derivation.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    have : (⟨z e, IntermediateField.subset_adjoin k _ ⟨e, rfl⟩⟩ :
        IntermediateField.adjoin k (Set.range z)) =
        eqv (algebraMap (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)) (MvPolynomial.X e)) := by
      apply Subtype.ext
      rw [hz.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X]
    rw [this, hΨpoly]
    simp [g]

theorem derivation_ext_of_isAlgebraic_adjoin [CharZero k] {ι : Type*} {z : ι → Ω} (L : IntermediateField k Ω)
    (hzL : ∀ e, z e ∈ L) (hLcl : relAlgClosure L ≤ L)
    (hLalg : L ≤ relAlgClosure (IntermediateField.adjoin k (Set.range z)))
    (D1 D2 : Derivation k L L) (h : ∀ e, D1 ⟨z e, hzL e⟩ = D2 ⟨z e, hzL e⟩) : D1 = D2 := by
  have hE : IntermediateField.adjoin k (Set.range z) ≤ derivationKernelField (D1 - D2) := by
    apply adjoin_le_derivationKernelField
    rintro _ ⟨e, rfl⟩
    exact ⟨hzL e, by rw [Derivation.sub_apply, h e, sub_self]⟩
  have hEL : IntermediateField.adjoin k (Set.range z) ≤ L :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨e, rfl⟩; exact hzL e)
  have hAL : relAlgClosure (IntermediateField.adjoin k (Set.range z)) ≤ L :=
    le_trans (relAlgClosure_mono hEL) hLcl
  have hK := relAlgClosure_le_derivationKernelField (D1 - D2) hE hAL
  ext a
  have h0 := apply_eq_zero_of_mem_derivationKernelField (hK (hLalg a.2))
  rw [Derivation.sub_apply, sub_eq_zero] at h0
  rw [h0]

end Foliation.Curves.Local.Derivations
