import Foliation.AllRanks.Global.KummerCharts.KummerExtensionGalois

namespace Foliation.AllRanks.Global.KummerCharts
open Polynomial Statement.RationalCharts

universe u

section Gen

theorem isIntegrallyClosed_subalgebra_iff {R E : Type*} [CommRing R] [Field E] [Algebra R E] (C : Subalgebra R E) :
    IsIntegrallyClosed C ↔ ∀ x : E, IsIntegral C x → (∃ a ∈ C, ∃ b ∈ C, b ≠ 0 ∧ x = a / b) → x ∈ C := by
  have hinj : Function.Injective (algebraMap C E) := Subtype.val_injective
  let φ : FractionRing C →ₐ[C] E := IsFractionRing.liftAlgHom (g := Algebra.ofId C E) hinj
  have hφ : Function.Injective φ := φ.toRingHom.injective
  have hφa : ∀ c : C, φ (algebraMap C (FractionRing C) c) = (c : E) := fun c => by
    simp [φ]
  have hφmk : ∀ (a : C) (b : nonZeroDivisors C), φ (IsLocalization.mk' (FractionRing C) a b) = (a : E) / (b : C) := by
    intro a b
    change IsFractionRing.lift hinj (IsLocalization.mk' (FractionRing C) a b) = _
    rw [IsFractionRing.lift_mk']
    rfl
  constructor
  · intro hic x hx ⟨a, ha, b, hb, hb0, hxab⟩
    have hb' : (⟨b, hb⟩ : C) ∈ nonZeroDivisors C :=
      mem_nonZeroDivisors_of_ne_zero (fun h => hb0 (congrArg Subtype.val h))
    let y := IsLocalization.mk' (FractionRing C) (⟨a, ha⟩ : C) ⟨⟨b, hb⟩, hb'⟩
    have hy : φ y = x := by rw [hφmk, hxab]
    have hyi : IsIntegral C y := by
      rw [← isIntegral_algHom_iff φ hφ, hy]; exact hx
    obtain ⟨c, hc⟩ := (IsIntegrallyClosed.isIntegral_iff (R := C) (K := FractionRing C)).1 hyi
    rw [← hy, ← hc, hφa]; exact c.2
  · intro H
    refine (isIntegrallyClosed_iff (FractionRing C)).2 fun {y} hy => ?_
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C) y
    have hb0 : (b : E) ≠ 0 := by
      intro h; apply nonZeroDivisors.ne_zero hb; exact Subtype.ext h
    have hφy : φ (algebraMap C (FractionRing C) a / algebraMap C (FractionRing C) b) = (a : E) / (b : E) := by
      rw [map_div₀, hφa, hφa]
    have hmem : (a : E) / (b : E) ∈ C := by
      refine H _ ?_ ⟨a, a.2, b, b.2, hb0, rfl⟩
      rw [← hφy, isIntegral_algHom_iff φ hφ]; exact hy
    refine ⟨⟨_, hmem⟩, hφ ?_⟩
    rw [hφa, hφy]

theorem isIntegral_trans_subalgebra {k E : Type*} [Field k] [Field E] [Algebra k E] (A C : Subalgebra k E)
    (hC : ∀ c ∈ C, IsIntegral A c) {x : E} (hx : IsIntegral C x) : IsIntegral A x := by
  let ι : C →+* integralClosure A E :=
    { toFun := fun c => ⟨c, hC c c.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨p, hpm, hp⟩ := hx
  have hx' : IsIntegral (integralClosure A E) x := by
    refine ⟨p.map ι, hpm.map ι, ?_⟩
    rw [eval₂_map]
    exact hp
  let B := integralClosure A E
  letI aAB : Algebra A B := B.algebra
  letI aBE : Algebra B E := B.toAlgebra
  letI aAE : Algebra A E := A.toAlgebra
  letI : @IsScalarTower A B E aAB.toSMul aBE.toSMul aAE.toSMul :=
    @IsScalarTower.of_algebraMap_eq A B E A.toCommSemiring B.toCommSemiring inferInstance
      aAB aBE aAE (fun _ => rfl)
  letI : Algebra.IsIntegral A B := integralClosure.algebraIsIntegral
  exact isIntegral_trans (R := A) (A := B) x hx'

def fracSubfield {E : Type*} [Field E] (B : Subring E) : Subfield E where
  carrier := {x | ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ x = a / b}
  zero_mem' := ⟨0, B.zero_mem, 1, B.one_mem, one_ne_zero, by simp⟩
  one_mem' := ⟨1, B.one_mem, 1, B.one_mem, one_ne_zero, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    refine ⟨a * d + b * c, B.add_mem (B.mul_mem ha hd) (B.mul_mem hb hc), b * d, B.mul_mem hb hd,
      mul_ne_zero hb0 hd0, ?_⟩
    field_simp
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    refine ⟨a * c, B.mul_mem ha hc, b * d, B.mul_mem hb hd, mul_ne_zero hb0 hd0, ?_⟩
    field_simp
  neg_mem' := by
    rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
    exact ⟨-a, B.neg_mem ha, b, hb, hb0, by ring⟩
  inv_mem' := by
    rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
    by_cases ha0 : a = 0
    · exact ⟨0, B.zero_mem, 1, B.one_mem, one_ne_zero, by simp [ha0]⟩
    · exact ⟨b, hb, a, ha, ha0, by rw [inv_div]⟩

theorem mem_fracSubfield {E : Type*} [Field E] (B : Subring E) {x : E} :
    x ∈ fracSubfield B ↔ ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ x = a / b := Iff.rfl

end Gen

section KumGen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem exists_eq_div_of_mem_kummerField (K : IntermediateField k E) {r' t : ℕ} (G : Fin r' → E) (m : ℕ) (h : Fin t → E)
    (e : Fin t → ℕ) (B : Subring E) (hKB : ∀ x ∈ K, x ∈ fracSubfield B) (hrB : kummerRoots G m h e ⊆ B) :
    ∀ x ∈ kummerField K G m h e, ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ x = a / b := by
  let F : IntermediateField K E := (fracSubfield B).toIntermediateField (fun c => hKB c c.2)
  have hle : kummerExtension K G m h e ≤ F := by
    unfold kummerExtension
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    exact ⟨x, hrB hx, 1, B.one_mem, one_ne_zero, (div_one x).symm⟩
  intro x hx
  exact hle hx

theorem exists_eq_div_of_mem_localizationAt (A : Subalgebra k E) (p : Ideal A) (hp : p.IsPrime) {z : E} (hz : z ∈ localizationAt A p) :
    ∃ a b : A, b ∉ p ∧ z = (a : E) / (b : E) := by
  let T : Subalgebra k E :=
    { carrier := {z | ∃ a b : A, b ∉ p ∧ z = (a : E) / (b : E)}
      mul_mem' := by
        rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
        refine ⟨a * c, b * d, fun h => (hp.mem_or_mem h).elim hb hd, ?_⟩
        push_cast; rw [div_mul_div_comm]
      add_mem' := by
        rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
        have hb0 : (b : E) ≠ 0 := fun h => hb (by rw [Subtype.ext (h.trans (ZeroMemClass.coe_zero A).symm)]; exact p.zero_mem)
        have hd0 : (d : E) ≠ 0 := fun h => hd (by rw [Subtype.ext (h.trans (ZeroMemClass.coe_zero A).symm)]; exact p.zero_mem)
        refine ⟨a * d + b * c, b * d, fun h => (hp.mem_or_mem h).elim hb hd, ?_⟩
        push_cast
        field_simp
      algebraMap_mem' := fun c => ⟨algebraMap k A c, 1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩ }
  have hle : localizationAt A p ≤ T := by
    unfold localizationAt
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨a, b, hb, rfl⟩
    exact ⟨a, b, hb, rfl⟩
  exact hle hz

theorem isIntegral_of_pow_eq_algebraMap {R : Type*} [CommRing R] [Algebra R E] {n : ℕ} (hn : 0 < n) {x : E} {c : R}
    (hx : x ^ n = algebraMap R E c) : IsIntegral R x :=
  ⟨X ^ n - C c, monic_X_pow_sub_C c hn.ne', by simp [hx]⟩

theorem kummerChart_isIntegrallyClosed (K : IntermediateField k E) (A : Subalgebra k E) {r' t : ℕ} (G : Fin r' → E)
    (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) : IsIntegrallyClosed (kummerChart K A G m h e) := by
  rw [isIntegrallyClosed_subalgebra_iff]
  rintro x hx ⟨a, ha, b, hb, hb0, rfl⟩
  refine ⟨?_, ?_⟩
  · show IsIntegral A (a / b)
    exact isIntegral_trans_subalgebra A (kummerChart K A G m h e) (fun c hc => hc.1) hx
  · show a / b ∈ kummerField K G m h e
    exact div_mem (ha.2 : a ∈ kummerField K G m h e) (hb.2 : b ∈ kummerField K G m h e)

theorem mem_of_isIntegral_of_mem_fractionField (K : IntermediateField k E) (A : Subalgebra k E) (hnorm : IsIntegrallyClosed A)
    (hfrac : ∀ x ∈ K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) {x : E} (hxK : x ∈ K) (hx : IsIntegral A x) : x ∈ A :=
  (isIntegrallyClosed_subalgebra_iff A).1 hnorm x hx (hfrac x hxK)

theorem kummerChart_fixedPoints_eq (K : IntermediateField k E) (A : Subalgebra k E) (piA : Ideal A) {r' t : ℕ}
    (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) (hD : IsKummerDatum K A piA G m h e) :
    {x : E | x ∈ kummerChart K A G m h e ∧ ∀ σ : KummerGroup K G m h e, kummerAct σ x = x} = (A : Set E) := by
  haveI := hD.isAlgClosed_base; haveI := hD.charZero_base; haveI := hD.isAlgClosed_ambient
  have hG : ∀ i, G i ∈ K := fun i => (hD.frame_mem_ne_zero i).1
  have hh : ∀ a, h a ∈ K := fun a => (hD.equation_mem_ne_zero a).1
  haveI := kummerExtension_finiteDimensional K G m h e hG hh hD.rootDegree_pos hD.equationOrder_pos
  haveI := kummerExtension_isGalois K G m h e hG hh hD.rootDegree_pos hD.equationOrder_pos
  ext x
  constructor
  · rintro ⟨hxC, hfix⟩
    have hxL : x ∈ kummerExtension K G m h e := hxC.2
    have hmem : (⟨x, hxL⟩ : kummerExtension K G m h e) ∈
        IntermediateField.fixedField (IntermediateField.fixingSubgroup (⊥ : IntermediateField K (kummerExtension K G m h e))) := by
      intro σ
      have := hfix σ
      rw [kummerAct_eq_of_mem _ hxL] at this
      exact Subtype.ext this
    rw [IsGalois.fixedField_fixingSubgroup, IntermediateField.mem_bot] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hxK : x ∈ K := by
      have h2 : x = (c : E) := (congrArg Subtype.val hc).symm
      rw [h2]; exact c.2
    exact mem_of_isIntegral_of_mem_fractionField K A hD.isIntegrallyClosed hD.exists_eq_div hxK hxC.1
  · intro hx
    exact ⟨le_kummerChart K A G m h e hD.mem_functionField hx, fun σ => kummerAct_of_mem_base σ (hD.mem_functionField x hx)⟩

end KumGen

end Foliation.AllRanks.Global.KummerCharts
