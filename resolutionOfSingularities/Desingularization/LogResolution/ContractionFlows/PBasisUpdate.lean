import Desingularization.LogResolution.ContractionFlows.DerivationOn
import Desingularization.LogResolution.ContractionFlows.PBasisExpChar
import Desingularization.LogResolution.FFiniteResolution.PBasis.KaehlerBasisOfPBasis
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisDerivationDeterminant
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
open Polynomial IntermediateField Matrix

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.PBasisUpdate

section
variable {p : ℕ} [hp : Fact p.Prime] {R : Type u} [Field R] [CharP R p] {D : ℕ}

theorem isPBasisPowUnique_of_isPBasis {t : Fin D → R} (h : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) : Desingularization.LogResolution.PBasisDerivation.IsPBasisPowUnique p t := by
  refine ⟨fun f => ?_, fun a ha I => ?_⟩
  · obtain ⟨a, ha, -⟩ := h f; exact ⟨a, ha⟩
  · obtain ⟨c, -, hu⟩ := h 0
    have h1 := hu a ha.symm
    have h2 := hu (fun _ => 0) (by simp [zero_pow hp.out.ne_zero])
    have : a = fun _ => 0 := h1.trans h2.symm
    rw [this]; simp [zero_pow hp.out.ne_zero]

theorem isPBasis_of_isPBasisPowUnique {t : Fin D → R} (h : Desingularization.LogResolution.PBasisDerivation.IsPBasisPowUnique p t) : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t := by
  intro f
  obtain ⟨a, ha⟩ := h.1 f
  refine ⟨a, ha, fun b hb => ?_⟩
  funext I
  have h0 : ∑ I, (∏ i, t i ^ (I i : ℕ)) * (b I - a I) ^ p = 0 := by
    simp_rw [sub_pow_char, mul_sub, Finset.sum_sub_distrib]; rw [← hb, ← ha, sub_self]
  have := h.2 _ h0 I
  exact sub_eq_zero.1 ((pow_eq_zero_iff hp.out.ne_zero).1 this)
end

section
variable {p : ℕ} [hp : Fact p.Prime] {R : Type u} [CommRing R] [Algebra (ZMod p) R]

noncomputable def zmodDerivationOfIntDerivation (d : Derivation ℤ R R) : Derivation (ZMod p) R R :=
  Derivation.mk'
    { toFun := d
      map_add' := d.map_add
      map_smul' := fun c x => by
        haveI : NeZero p := ⟨hp.out.ne_zero⟩
        have hc : algebraMap (ZMod p) R c = ((c.val : ℕ) : R) := by
          rw [← map_natCast (algebraMap (ZMod p) R), ZMod.natCast_zmod_val]
        simp only [RingHom.id_apply, Algebra.smul_def, hc, Derivation.leibniz, Derivation.map_natCast,
          smul_eq_mul, mul_zero, add_zero, Algebra.algebraMap_self, RingHom.id_apply] }
    (fun a b => by simp [Derivation.leibniz])

theorem zmodDerivationOfIntDerivation_apply (d : Derivation ℤ R R) (x : R) : zmodDerivationOfIntDerivation (p := p) d x = d x := rfl
end

section
variable {p : ℕ} [hp : Fact p.Prime] {M : Type u} [Field M] [CharP M p]

theorem det_updateRow_one {n : Type} [Fintype n] [DecidableEq n] (r : n) (v : n → M) :
    ((1 : Matrix n n M).updateRow r v).det = v r := by
  have : v = ∑ b, v b • (1 : Matrix n n M) b := by
    ext j; simp [Finset.sum_apply, Matrix.one_apply]
  rw [this, det_updateRow_sum, smul_eq_mul, det_one, mul_one]
  simp [Finset.sum_apply, Matrix.one_apply]

theorem isPBasis_update_of_dualDerivation_ne_zero {α : Type} [Fintype α] [DecidableEq α] {τ : α → M} (hτ : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p τ) (a : α) (f : M)
    (hf : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.KaehlerDifferentialPBasis.dualDerivation (p := p) (t := τ) hτ a f ≠ 0) :
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Function.update τ a f) := by
  classical
  letI : Algebra (ZMod p) M := ZMod.algebra M p
  set e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  have ht : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (fun i => τ (e i)) := Desingularization.LogResolution.ArtinSchreierFlows.PBasisRingExpChar.isPBasis_comp_equiv e hτ
  let d : Fin (Fintype.card α) → Derivation (ZMod p) M M := fun j =>
    zmodDerivationOfIntDerivation (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.KaehlerDifferentialPBasis.dualDerivation (p := p) (t := τ) hτ (e j))
  have hdt : ∀ i j, d j ((fun i => τ (e i)) i) = if i = j then 1 else 0 := by
    intro i j
    simp only [d, zmodDerivationOfIntDerivation_apply]
    rw [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.KaehlerDifferentialPBasis.dualDerivation_apply_basis (p := p) (t := τ) hτ (e i) (e j)]
    simp only [e.injective.eq_iff]
  have hJ : IsUnit (Matrix.of fun i j => d j ((fun i => Function.update τ a f (e i)) i)).det := by
    have hM : (Matrix.of fun i j => d j ((fun i => Function.update τ a f (e i)) i)) =
        (1 : Matrix _ _ M).updateRow (e.symm a) (fun j => d j f) := by
      ext i j
      by_cases hi : i = e.symm a
      · subst hi; simp [Matrix.updateRow_self]
      · have hne : e i ≠ a := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
        have := hdt i j
        simp only at this
        simp [Matrix.updateRow_ne hi, Function.update_of_ne hne, this, Matrix.one_apply]
    rw [hM, det_updateRow_one]
    refine isUnit_iff_ne_zero.2 ?_
    simpa [d, zmodDerivationOfIntDerivation_apply] using hf
  have h1 := Desingularization.LogResolution.PBasisDerivation.isPBasisPowUnique_of_isUnit_det (isPBasisPowUnique_of_isPBasis ht) d hdt hJ
  have h2 := isPBasis_of_isPBasisPowUnique h1
  have h3 := Desingularization.LogResolution.ArtinSchreierFlows.PBasisRingExpChar.isPBasis_comp_equiv e.symm h2
  simpa using h3
end

section
variable {k M P : Type u} [Field k] [Field M] [Algebra k M] [Field P]

theorem derivation_apply_eq_zero_of_mem_adjoin [PerfectField k] (p : ℕ) [hp : Fact p.Prime] [CharP M p] (D : Derivation ℤ M M) {l : ℕ} (tb : Fin l → M) (h : ∀ i, D (tb i) = 0) :
    ∀ x ∈ IntermediateField.adjoin k (Set.range tb), D x = 0 := by
  haveI : CharP k p := (algebraMap k M).charP (algebraMap k M).injective p
  haveI : PerfectRing k p := PerfectField.toPerfectRing p
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
  | algebraMap c =>
    obtain ⟨c', rfl⟩ := surjective_frobenius k p c
    rw [frobenius_def, map_pow, Derivation.leibniz_pow]
    simp [CharP.cast_eq_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | inv x _ hx => rw [Derivation.leibniz_inv, hx, smul_zero]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]

open Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution in
theorem dualDerivation_ne_zero_of_gradientCoords_ne_zero [PerfectField k] {p : ℕ} [hp : Fact p.Prime] [CharP M p] {φ : M →+* P} {B : IntermediateField k M} {l m : ℕ} {tb : Fin l → M}
    {y : Fin m → M} (hBt : B = IntermediateField.adjoin k (Set.range tb))
    (hτ : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim tb y)) {δ : Fin m → M → P} (hδ : ∀ j, IsDerivationOn φ ⊤ (δ j))
    (hδB : ∀ j, ∀ b ∈ B, δ j b = 0) (hA : (derivationMatrix y δ).det ≠ 0) {f : M} {a : Fin m} (hla : gradientCoords y δ f a ≠ 0) :
    Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.KaehlerDifferentialPBasis.dualDerivation (p := p) (t := Sum.elim tb y) hτ (Sum.inr a) f ≠ 0 := by
  classical
  haveI : ExpChar M p := ExpChar.prime hp.out
  set dd := fun i => Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.KaehlerDifferentialPBasis.dualDerivation (p := p) (t := Sum.elim tb y) hτ i with hdd
  have hsep : Desingularization.LogResolution.FiberSystems.IsRelativePBasis B y := ⟨l, tb, hBt, by
    rw [Desingularization.LogResolution.ArtinSchreierFlows.PBasisRingExpChar.isPBasis_iff_isPBasis_ringExpChar, ringExpChar.eq M p]; exact hτ⟩
  have htbB : ∀ i, tb i ∈ B := fun i => by rw [hBt]; exact IntermediateField.subset_adjoin k _ ⟨i, rfl⟩
  have hdt : ∀ i j, dd j (Sum.elim tb y i) = if i = j then 1 else 0 := fun i j =>
    Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.KaehlerDifferentialPBasis.dualDerivation_apply_basis (p := p) (t := Sum.elim tb y) hτ i j
  have hchain : ∀ j x, δ j x = ∑ i, φ (dd i x) * δ j (Sum.elim tb y i) := by
    intro j
    let e : M → P := fun x => δ j x - ∑ i, φ (dd i x) * δ j (Sum.elim tb y i)
    have he : IsDerivationOn φ ⊤ e := by
      constructor
      · intro x _ x' _
        simp only [e, (hδ j).add x trivial x' trivial, map_add, add_mul, Finset.sum_add_distrib]; ring
      · intro x _ x' _
        simp only [e, (hδ j).mul x trivial x' trivial, Derivation.leibniz, smul_eq_mul, map_add, map_mul,
          add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        ring
    have heB : ∀ b ∈ B, e b = 0 := by
      intro b hb
      simp only [e, hδB j b hb, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hδB j _ (htbB _), mul_zero,
        Finset.sum_const_zero, zero_add, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun s _ => ?_
      have : dd (Sum.inr s) b = 0 := by
        refine derivation_apply_eq_zero_of_mem_adjoin p (dd (Sum.inr s)) tb (fun i => ?_) b (by rw [← hBt]; exact hb)
        have := hdt (Sum.inl i) (Sum.inr s)
        simpa using this
      rw [this, map_zero, zero_mul]
    have hey : ∀ s, e (y s) = 0 := by
      intro s
      have hys : y s = Sum.elim tb y (Sum.inr s) := rfl
      simp only [e]
      rw [sub_eq_zero]
      conv_rhs => arg 2; ext i; rw [hys, hdt]
      simp [apply_ite φ, ite_mul]
    have h0 := derivation_eq_zero_of_isRelativePBasis (p := p) hsep (N := ⊤) rfl (fun _ _ => trivial) (fun _ => trivial) he heB hey
    intro x
    exact sub_eq_zero.1 (h0 x trivial)
  set w : Fin m → P := fun s => φ (dd (Sum.inr s) f) with hw
  have hfw : ∀ j, δ j f = ∑ s, w s * δ j (y s) := by
    intro j
    rw [hchain j f, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, hδB j _ (htbB _), mul_zero, Finset.sum_const_zero, zero_add, w]
  have hlw : gradientCoords y δ f = w := by
    have hU : IsUnit (derivationMatrix y δ).transpose.det := by rw [det_transpose]; exact isUnit_iff_ne_zero.2 hA
    have h1 : (derivationMatrix y δ).transpose *ᵥ w = fun j => δ j f := by
      ext j; rw [hfw j]
      simp only [mulVec, dotProduct, transpose_apply, derivationMatrix, of_apply]
      exact Finset.sum_congr rfl fun s _ => mul_comm _ _
    simp only [gradientCoords]
    rw [← h1, mulVec_mulVec, nonsing_inv_mul _ hU, one_mulVec]
  intro h0
  apply hla
  rw [hlw]
  show φ (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.KaehlerDifferentialPBasis.dualDerivation (p := p) (t := Sum.elim tb y) hτ (Sum.inr a) f) = 0
  rw [h0, map_zero]
end

section
variable {p : ℕ} [hp : Fact p.Prime] {M M' : Type u} [Field M] [Field M'] [CharP M' p] (ι : M →+* M')
  {α : Type} [Fintype α] [DecidableEq α]

def zeroExponent : Fin p := ⟨0, hp.out.pos⟩

omit [CharP M' p] in
theorem prod_univ_eq_mul_prod_erase {R : Type u} [CommMonoid R] (g : α → R) (a : α) :
    ∏ i, g i = g a * ∏ i ∈ Finset.univ.erase a, g i := (Finset.mul_prod_erase _ g (Finset.mem_univ a)).symm

omit [CharP M' p] in
theorem prod_pow_eq_prod_update_zeroExponent_mul_pow (τ : α → M) (a : α) (I : α → Fin p) :
    ∏ i, τ i ^ (I i : ℕ) = (∏ i, τ i ^ ((Function.update I a zeroExponent i : Fin p) : ℕ)) * τ a ^ (I a : ℕ) := by
  rw [prod_univ_eq_mul_prod_erase (fun i => τ i ^ (I i : ℕ)) a, prod_univ_eq_mul_prod_erase (fun i => τ i ^ ((Function.update I a zeroExponent i : Fin p) : ℕ)) a]
  have : ∏ i ∈ Finset.univ.erase a, τ i ^ ((Function.update I a zeroExponent i : Fin p) : ℕ) =
      ∏ i ∈ Finset.univ.erase a, τ i ^ (I i : ℕ) :=
    Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [this, Function.update_self]
  simp [zeroExponent]; ring

omit [CharP M' p] in
theorem prod_update_pow_eq_mul_pow (τ : α → M) (a : α) (z : M') (J : α → Fin p) :
    ∏ i, Function.update (fun i => ι (τ i)) a z i ^ (J i : ℕ) =
      ι (∏ i, τ i ^ ((Function.update J a zeroExponent i : Fin p) : ℕ)) * z ^ (J a : ℕ) := by
  rw [prod_univ_eq_mul_prod_erase _ a, map_prod, prod_univ_eq_mul_prod_erase (fun i => ι (τ i ^ ((Function.update J a zeroExponent i : Fin p) : ℕ))) a]
  have : ∏ i ∈ Finset.univ.erase a, ι (τ i ^ ((Function.update J a zeroExponent i : Fin p) : ℕ)) =
      ∏ i ∈ Finset.univ.erase a, Function.update (fun i => ι (τ i)) a z i ^ (J i : ℕ) :=
    Finset.prod_congr rfl fun i hi => by
      have hne := Finset.ne_of_mem_erase hi
      rw [Function.update_of_ne hne, Function.update_of_ne hne, map_pow]
  rw [this, Function.update_self, Function.update_self]
  simp [zeroExponent]; ring

theorem prod_update_pow_mul_pow_char_eq (τ : α → M) (a : α) {z : M'} (hz : z ^ p = ι (τ a)) (J : α → Fin p) (d : Fin p) (w : M) :
    (∏ i, Function.update (fun i => ι (τ i)) a z i ^ (J i : ℕ)) * (z ^ (d : ℕ) * ι w) ^ p =
      z ^ (J a : ℕ) * ι ((∏ i, τ i ^ ((Function.update J a d i : Fin p) : ℕ)) * w ^ p) := by
  rw [prod_update_pow_eq_mul_pow ι τ a z J, prod_pow_eq_prod_update_zeroExponent_mul_pow τ a (Function.update J a d), Function.update_idem, Function.update_self]
  rw [mul_pow, ← pow_mul, mul_comm (d : ℕ) p, pow_mul, hz]
  simp only [map_mul, map_pow]; ring

def evalUpdateEquiv (a : α) : (α → Fin p) × Fin p ≃ Fin p × (α → Fin p) where
  toFun x := (x.1 a, Function.update x.1 a x.2)
  invFun y := (Function.update y.2 a y.1, y.2 a)
  left_inv x := by
    rcases x with ⟨J, d⟩
    simp [Function.update_idem, Function.update_eq_self]
  right_inv y := by
    rcases y with ⟨e, I⟩
    simp [Function.update_idem, Function.update_eq_self]

theorem sum_sum_update_eq_sum_sum {R : Type*} [AddCommMonoid R] (a : α) (F : Fin p → (α → Fin p) → R) :
    ∑ J : α → Fin p, ∑ d : Fin p, F (J a) (Function.update J a d) = ∑ e : Fin p, ∑ I : α → Fin p, F e I := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (evalUpdateEquiv a) _ _ (fun x => rfl)

theorem isPBasis_update_of_pow_eq_of_not_mem {τ : α → M} (hτ : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p τ) (a : α) {z : M'} (hz : z ^ p = ι (τ a))
    (hzn : z ∉ ι.fieldRange) (hgen : ∀ g : M', ∃ c : Fin p → M, g = ∑ e : Fin p, z ^ (e : ℕ) * ι (c e)) :
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Function.update (fun i => ι (τ i)) a z) := by
  classical
  have hzp : z ^ p ∈ ι.fieldRange := RingHom.mem_fieldRange.2 ⟨τ a, hz.symm⟩
  have hind : ∀ D : (α → Fin p) → M',
      ∑ J, (∏ i, Function.update (fun i => ι (τ i)) a z i ^ (J i : ℕ)) * D J ^ p = 0 → D = 0 := by
    intro D hD
    choose b hb using fun J => hgen (D J)
    have h1 : ∑ e : Fin p, z ^ (e : ℕ) *
        ι (∑ I, (∏ i, τ i ^ (I i : ℕ)) * b (Function.update I a e) (I a) ^ p) = 0 := by
      rw [← hD]
      simp_rw [map_sum, Finset.mul_sum]
      rw [← sum_sum_update_eq_sum_sum a (fun e I => z ^ (e : ℕ) * ι ((∏ i, τ i ^ (I i : ℕ)) * b (Function.update I a e) (I a) ^ p))]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [hb J, sum_pow_char, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [prod_update_pow_mul_pow_char_eq ι τ a hz J d]
      simp [Function.update_idem, Function.update_eq_self]
    have h2 := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.eq_zero_of_sum_pow_mul_eq_zero_of_not_mem p ι.fieldRange z hzn hzp _
      (fun e => RingHom.mem_fieldRange.2 ⟨_, rfl⟩) h1
    have h3 : ∀ (e : Fin p) (I : α → Fin p), b (Function.update I a e) (I a) = 0 := by
      intro e
      have hG := (map_eq_zero_iff ι ι.injective).1 (h2 e)
      obtain ⟨c0, -, hu⟩ := hτ 0
      have e1 := hu (fun I => b (Function.update I a e) (I a)) hG.symm
      have e2 := hu (fun _ => 0) (by simp [zero_pow hp.out.ne_zero])
      intro I
      exact congrFun (e1.trans e2.symm) I
    funext J
    rw [hb J]
    refine Finset.sum_eq_zero fun d _ => ?_
    have := h3 (J a) (Function.update J a d)
    rw [Function.update_idem, Function.update_eq_self, Function.update_self] at this
    rw [this, map_zero, mul_zero]
  intro g
  obtain ⟨c, hc⟩ := hgen g
  choose C hC using fun e => (hτ (c e)).exists
  let A : (α → Fin p) → M' := fun J => ∑ d : Fin p, z ^ (d : ℕ) * ι (C (J a) (Function.update J a d))
  have hA : g = ∑ J, (∏ i, Function.update (fun i => ι (τ i)) a z i ^ (J i : ℕ)) * A J ^ p := by
    have : ∑ J, (∏ i, Function.update (fun i => ι (τ i)) a z i ^ (J i : ℕ)) * A J ^ p =
        ∑ e : Fin p, ∑ I, z ^ (e : ℕ) * ι ((∏ i, τ i ^ (I i : ℕ)) * C e I ^ p) := by
      rw [← sum_sum_update_eq_sum_sum a (fun e I => z ^ (e : ℕ) * ι ((∏ i, τ i ^ (I i : ℕ)) * C e I ^ p))]
      refine Finset.sum_congr rfl fun J _ => ?_
      simp only [A]
      rw [sum_pow_char, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => prod_update_pow_mul_pow_char_eq ι τ a hz J d _
    rw [this, hc]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hC e, map_sum, Finset.mul_sum]
  refine ⟨A, hA, fun y hy => ?_⟩
  have h0 := hind (fun J => y J - A J) (by
    simp_rw [sub_pow_char, mul_sub, Finset.sum_sub_distrib]; rw [← hy, ← hA, sub_self])
  funext J
  exact sub_eq_zero.1 (congrFun h0 J)
end

section
variable {k M M' : Type u} [Field k] [Field M] [Field M'] [Algebra k M] [Algebra k M'] {p : ℕ} [hp : Fact p.Prime]

theorem exists_eq_sum_pow_mul_of_pow_mem_fieldRange (ι : M →ₐ[k] M') {z : M'} (hzp : z ^ p ∈ ι.fieldRange)
    (htop : ι.fieldRange ⊔ IntermediateField.adjoin k {z} = ⊤) (g : M') :
    ∃ c : Fin p → M, g = ∑ e : Fin p, z ^ (e : ℕ) * ι (c e) := by
  classical
  set E := ι.fieldRange
  set w : E := ⟨z ^ p, hzp⟩
  have hmon : (X ^ p - C w : E[X]).Monic := monic_X_pow_sub_C _ hp.out.ne_zero
  have hroot : aeval z (X ^ p - C w : E[X]) = 0 := by simp [w]
  have hint : IsIntegral E z := ⟨_, hmon, by rwa [← aeval_def]⟩
  have hle : (⊤ : IntermediateField k M') ≤ (IntermediateField.adjoin E {z}).restrictScalars k := by
    rw [← htop]
    refine sup_le (fun x hx => ?_) ?_
    · exact (IntermediateField.adjoin E {z}).algebraMap_mem ⟨x, hx⟩
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rw [Set.mem_singleton_iff.1 hx]
      exact IntermediateField.mem_adjoin_simple_self E z
  have hg : g ∈ IntermediateField.adjoin E {z} := hle trivial
  rw [← IntermediateField.mem_toSubalgebra, IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hg
  obtain ⟨q, rfl⟩ := hg
  set r := q %ₘ (X ^ p - C w)
  have hqr : aeval z q = aeval z r := (aeval_modByMonic_eq_self_of_root hroot).symm
  have hdeg : r.natDegree < p := by
    have h1 : (X ^ p - C w : E[X]).natDegree = p := natDegree_X_pow_sub_C _
    rcases eq_or_ne r 0 with h0 | h0
    · rw [h0, natDegree_zero]; exact hp.out.pos
    · have := natDegree_modByMonic_lt q hmon (by
        intro h; rw [h, natDegree_one] at h1; exact hp.out.ne_zero h1.symm)
      rwa [h1] at this
  have hcoef : ∀ e, ∃ m : M, ι m = (r.coeff e : M') := fun e => (r.coeff e).2
  choose c hc using hcoef
  refine ⟨fun e => c e, ?_⟩
  show aeval z q = _
  rw [hqr, aeval_eq_sum_range' hdeg, Finset.sum_range]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hc, Algebra.smul_def, mul_comm]; rfl
end

section
variable {k M M' P : Type u} [Field k] [Field M] [Field M'] [Algebra k M] [Algebra k M'] [Field P]
  {p : ℕ} [hp : Fact p.Prime] [CharP M p] [CharP M' p]

open Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution in
theorem isRelativePBasis_map_update_of_pow_eq [PerfectField k] (ι : M →ₐ[k] M') {φ : M →+* P} {B : IntermediateField k M} {m : ℕ}
    {y : Fin m → M} (hsep : Desingularization.LogResolution.FiberSystems.IsRelativePBasis B y) {δ : Fin m → M → P} (hδ : ∀ j, IsDerivationOn φ ⊤ (δ j))
    (hδB : ∀ j, ∀ b ∈ B, δ j b = 0) (hA : (derivationMatrix y δ).det ≠ 0) {f : M} {a : Fin m} (hla : gradientCoords y δ f a ≠ 0)
    {z : M'} (hz : z ^ p = ι f) (hzE : z ∉ ι.fieldRange)
    (htop : ι.fieldRange ⊔ IntermediateField.adjoin k {z} = ⊤) :
    Desingularization.LogResolution.FiberSystems.IsRelativePBasis (B.map ι) (Function.update (fun b => ι (y b)) a z) := by
  classical
  haveI : ExpChar M p := ExpChar.prime hp.out
  haveI : ExpChar M' p := ExpChar.prime hp.out
  obtain ⟨l, tb, hBt, hpb⟩ := hsep
  have hτ : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim tb y) := by
    have := (Desingularization.LogResolution.ArtinSchreierFlows.PBasisRingExpChar.isPBasis_iff_isPBasis_ringExpChar _).1 hpb; rwa [ringExpChar.eq M p] at this
  have hd := dualDerivation_ne_zero_of_gradientCoords_ne_zero hBt hτ hδ hδB hA hla
  have h1 := isPBasis_update_of_dualDerivation_ne_zero hτ (Sum.inr a) f hd
  have hzE' : z ∉ (ι : M →+* M').fieldRange := fun h => hzE (by
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.1 h; exact ⟨x, hx⟩)
  have hzp : z ^ p ∈ ι.fieldRange := ⟨f, hz.symm⟩
  have h2 := isPBasis_update_of_pow_eq_of_not_mem (ι : M →+* M') h1 (Sum.inr a) (z := z) (by simp [hz]) hzE' (fun g => exists_eq_sum_pow_mul_of_pow_mem_fieldRange ι hzp htop g)
  refine ⟨l, fun i => ι (tb i), ?_, ?_⟩
  · rw [hBt, IntermediateField.adjoin_map, ← Set.range_comp]; rfl
  · rw [Desingularization.LogResolution.ArtinSchreierFlows.PBasisRingExpChar.isPBasis_iff_isPBasis_ringExpChar, ringExpChar.eq M' p]
    have e : Function.update (fun i => (ι : M →+* M') (Function.update (Sum.elim tb y) (Sum.inr a) f i)) (Sum.inr a) z =
        Sum.elim (fun i => ι (tb i)) (Function.update (fun b => ι (y b)) a z) := by
      funext i
      rcases i with j | b
      · rw [Function.update_of_ne Sum.inl_ne_inr]
        show ι (Function.update (Sum.elim tb y) (Sum.inr a) f (Sum.inl j)) = ι (tb j)
        rw [Function.update_of_ne Sum.inl_ne_inr]; rfl
      · by_cases hb : b = a
        · subst hb
          show _ = Function.update (fun b => ι (y b)) b z b
          rw [Function.update_self, Function.update_self]
        · have hb' : (Sum.inr b : Fin l ⊕ Fin m) ≠ Sum.inr a := fun h => hb (Sum.inr_injective h)
          rw [Function.update_of_ne hb']
          show ι (Function.update (Sum.elim tb y) (Sum.inr a) f (Sum.inr b)) = Function.update (fun b => ι (y b)) a z b
          rw [Function.update_of_ne hb', Function.update_of_ne hb]; rfl
    rw [← e]; exact h2
end

end Desingularization.LogResolution.ArtinSchreierFlows.PBasisUpdate
