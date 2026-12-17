import Foliation.Curves.LocalToGlobal.DerivationPreservesHenselisation
import Foliation.Curves.Local.Derivations.DerivationKernelSubfield

open Polynomial

universe u

namespace Foliation.Curves.LocalToGlobal.DerivationExtension

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

section Gen
variable {Ef : Type u} [Field Ef] [Algebra k Ef]

@[reducible] noncomputable def intermediateFieldInclusionAlgebra {E L : IntermediateField k Ef} (h : E ≤ L) : Algebra E L :=
  (IntermediateField.inclusion h).toRingHom.toAlgebra

theorem exists_derivation_adjoin_algebraicIndependent {ι : Type*} {z : ι → Ef} (hz : AlgebraicIndependent k z)
    (L : IntermediateField k Ef) (hEL : IntermediateField.adjoin k (Set.range z) ≤ L) (v : ι → L) :
    letI := intermediateFieldInclusionAlgebra hEL
    ∃ D : Derivation k (IntermediateField.adjoin k (Set.range z)) L,
      ∀ e, D ⟨z e, IntermediateField.subset_adjoin k _ ⟨e, rfl⟩⟩ = v e := by
  letI := intermediateFieldInclusionAlgebra hEL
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
  have hcoe : ∀ p : MvPolynomial ι k, ((MvPolynomial.aeval zL p : L) : Ef) = MvPolynomial.aeval z p := by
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
        change ((g (MvPolynomial.C p)).fst : Ef) = ((eqv (algebraMap _ _ (MvPolynomial.C p)) :
          IntermediateField.adjoin k (Set.range z)) : Ef)
        rw [hfst, hcoe, hz.aevalEquivField_algebraMap_apply_coe]
      · simp only [RingHom.comp_apply]
        rw [show Ψ0 (algebraMap _ _ (MvPolynomial.X p)) = g (MvPolynomial.X p) from
          IsLocalization.lift_eq hunit _]
        change ((g (MvPolynomial.X p)).fst : Ef) = ((eqv (algebraMap _ _ (MvPolynomial.X p)) :
          IntermediateField.adjoin k (Set.range z)) : Ef)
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

end Gen

theorem derivation_eq_zero_of_isAlgebraic [CharZero k] (D : Derivation k E E) {F : IntermediateField k E} (hF : ∀ c ∈ F, D c = 0)
    {a : E} (ha : IsAlgebraic F a) : D a = 0 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have hint : IsIntegral F a := ha.isIntegral
  set q := (minpoly F a).map (algebraMap F E) with hq
  have hqc : ∀ i, D (q.coeff i) = 0 := by
    intro i; rw [hq, Polynomial.coeff_map]; exact hF _ (minpoly F a |>.coeff i).2
  have h0 : q.eval a = 0 := by rw [hq, Polynomial.eval_map_algebraMap, minpoly.aeval]
  have hd : q.derivative.eval a ≠ 0 := by
    rw [hq, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
    exact (minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval F a)
  have := Local.Derivations.derivation_eval_of_coeff_apply_eq_zero D q hqc a
  rw [h0, _root_.map_zero, smul_eq_mul] at this
  exact (mul_eq_zero.1 this.symm).resolve_left hd

end Foliation.Curves.LocalToGlobal.DerivationExtension

namespace Foliation.Curves.LocalToGlobal.DerivationExtension

open LocalToGlobal

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isAlgebraic_adjoin_of_isHenselizationAt {S H : Subalgebra k E} {P : Set E} (hH : IsHenselizationAt S H P) :
    ∀ h ∈ H, IsAlgebraic (IntermediateField.adjoin k (S : Set E)) h := by
  obtain ⟨hSH, ⟨inst, hmax⟩, huniv⟩ := hH
  have : IsLocalRing H := inst.toIsLocalRing
  set F := IntermediateField.adjoin k (S : Set E) with hFdef
  set AC : IntermediateField F E := algebraicClosure F E with hAC
  have hmemAC : ∀ x : E, x ∈ AC ↔ IsAlgebraic F x := fun x => mem_algebraicClosure_iff
  set H1 : Subalgebra k E := H ⊓ (AC.restrictScalars k).toSubalgebra with hH1def
  have hH1H : H1 ≤ H := inf_le_left
  have hH1AC : ∀ x ∈ H1, IsAlgebraic F x := fun x hx => (hmemAC x).1 hx.2
  have hunitH : ∀ a : H, IsUnit a ↔ (a : E) ∉ P := by
    intro a; rw [← hmax a, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
  have hunit1 : ∀ a : H1, IsUnit a ↔ (a : E) ∉ P := by
    intro a
    constructor
    · intro hu
      exact (hunitH _).1 (hu.map (Subalgebra.inclusion hH1H))
    · intro hp
      obtain ⟨u, hu⟩ := (hunitH ⟨a, a.2.1⟩).2 hp
      have hab : (a : E) * (((u⁻¹ : Hˣ) : H) : E) = 1 := by
        have := u.mul_inv; rw [hu] at this; exact congrArg Subtype.val this
      have hbH : (((u⁻¹ : Hˣ) : H) : E) ∈ H := (((u⁻¹ : Hˣ) : H)).2
      have hb : (((u⁻¹ : Hˣ) : H) : E) = (a : E)⁻¹ := eq_inv_of_mul_eq_one_right hab
      have hbA : (((u⁻¹ : Hˣ) : H) : E) ∈ (AC.restrictScalars k).toSubalgebra := by
        rw [hb]
        exact AC.inv_mem (a.2.2 : (a : E) ∈ AC)
      have hab' : a * (⟨_, hbH, hbA⟩ : H1) = 1 := Subtype.ext hab
      exact ⟨⟨a, ⟨_, hbH, hbA⟩, hab', by rw [mul_comm]; exact hab'⟩, rfl⟩
  have hPadd : ∀ a b : E, a ∈ H → b ∈ H → a ∈ P → b ∈ P → a + b ∈ P := by
    intro a b ha hb hpa hpb
    exact (hmax (⟨a, ha⟩ + ⟨b, hb⟩)).1 (add_mem ((hmax ⟨a, ha⟩).2 hpa) ((hmax ⟨b, hb⟩).2 hpb))
  have hnt : Nontrivial H1 := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  have hloc : IsLocalRing H1 := by
    refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
    rw [mem_nonunits_iff, hunit1, not_not] at ha hb ⊢
    exact hPadd _ _ a.2.1 b.2.1 ha hb
  have hmem1 : ∀ a : H1, a ∈ IsLocalRing.maximalIdeal H1 ↔ (a : E) ∈ P := by
    intro a; rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hunit1, not_not]
  let ι : H1 →ₐ[k] H := Subalgebra.inclusion hH1H
  have hhens : HenselianLocalRing H1 := by
    refine { toIsLocalRing := hloc, is_henselian := ?_ }
    intro f hf a₀ h1 h2
    set g : H[X] := f.map (ι : H1 →+* H) with hg
    have hgm : g.Monic := hf.map _
    have hge : ∀ x : H1, g.eval (ι x) = ι (f.eval x) := fun x => by
      rw [hg, Polynomial.eval_map]; exact Polynomial.eval₂_at_apply (ι : H1 →+* H) x
    have hgd : ∀ x : H1, g.derivative.eval (ι x) = ι (f.derivative.eval x) := fun x => by
      rw [hg, Polynomial.derivative_map, Polynomial.eval_map]; exact Polynomial.eval₂_at_apply (ι : H1 →+* H) x
    have h1' : g.eval (ι a₀) ∈ IsLocalRing.maximalIdeal H := by
      rw [hge]; exact (hmax _).2 ((hmem1 _).1 h1)
    have h2' : IsUnit (g.derivative.eval (ι a₀)) := by rw [hgd]; exact h2.map ι
    obtain ⟨a, ha, hda⟩ := HenselianLocalRing.is_henselian g hgm (ι a₀) h1' h2'

    let φ : H1 →+* AC :=
      { toFun := fun x => ⟨x, x.2.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hintAC : IsIntegral AC (a : E) := by
      refine ⟨f.map φ, hf.map _, ?_⟩
      have h0 : ((g.eval a : H) : E) = 0 := by rw [show g.eval a = 0 from ha]; rfl
      rw [← h0, hg, Polynomial.eval₂_map, Polynomial.eval_map]
      rw [show ((Polynomial.eval₂ (ι : H1 →+* H) a f : H) : E) = H.val.toRingHom (Polynomial.eval₂ (ι : H1 →+* H) a f)
        from rfl, Polynomial.hom_eval₂]
      rfl
    have haF : IsAlgebraic F (a : E) := (isIntegral_trans (R := F) (a : E) hintAC).isAlgebraic
    refine ⟨⟨a, a.2, (hmemAC _).2 haF⟩, ?_, ?_⟩
    · have hinj : Function.Injective ι := Subalgebra.inclusion_injective hH1H
      apply hinj
      rw [← hge, _root_.map_zero]
      exact ha
    · rw [hmem1]
      exact (hmax _).1 hda
  have hSH1 : S ≤ H1 := fun s hs =>
    ⟨hSH hs, (hmemAC s).2 (isAlgebraic_algebraMap (⟨s, IntermediateField.subset_adjoin k _ hs⟩ : F))⟩
  let φ : S →ₐ[k] H1 := Subalgebra.inclusion hSH1
  obtain ⟨ψ, ⟨hψl, hψe⟩, -⟩ := huniv H1 φ (fun s => ⟨fun hs => (hmem1 _).2 hs,
    fun hs => (hunit1 _).2 hs⟩)
  let φ' : S →ₐ[k] H := Subalgebra.inclusion hSH
  obtain ⟨χ, -, huniq⟩ := huniv H φ' (fun s => ⟨fun hs => (hmax _).2 hs, fun hs => (hunitH _).2 hs⟩)
  have hid : AlgHom.id k H = χ := huniq _ ⟨fun h hh => (hmax _).2 hh, fun s h hsh => Subtype.ext hsh.symm⟩
  have hcomp : ι.comp ψ = χ := huniq _ ⟨fun h hh => (hmax _).2 ((hmem1 _).1 (hψl h hh)),
    fun s h hsh => by
      show ι (ψ h) = φ' s
      rw [hψe s h hsh]; rfl⟩
  intro h hh
  have := congrArg (fun χ' : H →ₐ[k] H => ((χ' ⟨h, hh⟩ : H) : E)) (hcomp.trans hid.symm)
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at this
  rw [← this]
  exact hH1AC _ (ψ ⟨h, hh⟩).2

end Foliation.Curves.LocalToGlobal.DerivationExtension
