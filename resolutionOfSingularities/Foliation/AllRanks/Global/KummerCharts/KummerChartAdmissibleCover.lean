import Foliation.AllRanks.Global.KummerCharts.GaloisActionOnKummerChart

namespace Foliation.AllRanks.Global.KummerCharts
open Polynomial Statement.RationalCharts

universe u

section B2

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem exists_eq_div_pow_of_mem_awayIn (A : Subalgebra k E) (f : E) (hfA : f ∈ A) (hf0 : f ≠ 0) {z : E}
    (hz : z ∈ InvariantIdeals.awayIn A f) : ∃ a ∈ A, ∃ n : ℕ, z = a / f ^ n := by
  let T : Subalgebra k E :=
    { carrier := {z | ∃ a ∈ A, ∃ n : ℕ, z = a / f ^ n}
      mul_mem' := by
        rintro _ _ ⟨a, ha, n, rfl⟩ ⟨b, hb, l, rfl⟩
        exact ⟨a * b, mul_mem ha hb, n + l, by rw [pow_add, div_mul_div_comm]⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, n, rfl⟩ ⟨b, hb, l, rfl⟩
        refine ⟨a * f ^ l + b * f ^ n, add_mem (mul_mem ha (pow_mem hfA l)) (mul_mem hb (pow_mem hfA n)),
          n + l, ?_⟩
        rw [pow_add]; field_simp
      algebraMap_mem' := fun c => ⟨algebraMap k E c, A.algebraMap_mem c, 0, by simp⟩ }
  have hle : InvariantIdeals.awayIn A f ≤ T := by
    unfold InvariantIdeals.awayIn
    rw [Algebra.adjoin_le_iff]
    rintro y (hy | hy)
    · exact ⟨y, hy, 0, by simp⟩
    · rw [Set.mem_singleton_iff] at hy
      exact ⟨1, A.one_mem, 1, by rw [hy, pow_one, one_div]⟩
  exact hle hz

theorem le_awayIn (A : Subalgebra k E) (f : E) : A ≤ InvariantIdeals.awayIn A f :=
  fun x hx => Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_awayIn (A : Subalgebra k E) (f : E) : f⁻¹ ∈ InvariantIdeals.awayIn A f :=
  Algebra.subset_adjoin (Or.inr rfl)

theorem awayIn_isLocalization (A : Subalgebra k E) (f : E) (hfA : f ∈ A) (hf0 : f ≠ 0) :
    letI := (Subalgebra.inclusion (le_awayIn A f)).toRingHom.toAlgebra
    IsLocalization.Away (⟨f, hfA⟩ : A) (InvariantIdeals.awayIn A f) := by
  letI := (Subalgebra.inclusion (le_awayIn A f)).toRingHom.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, n, rfl⟩
    refine isUnit_iff_exists_inv.2 ⟨⟨(f⁻¹) ^ n, pow_mem (inv_mem_awayIn A f) n⟩, Subtype.ext ?_⟩
    show (f ^ n) * (f⁻¹) ^ n = 1
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hf0)]
  · rintro ⟨z, hz⟩
    obtain ⟨a, ha, n, rfl⟩ := exists_eq_div_pow_of_mem_awayIn A f hfA hf0 hz
    refine ⟨(⟨a, ha⟩, ⟨⟨f, hfA⟩ ^ n, n, rfl⟩), Subtype.ext ?_⟩
    show a / f ^ n * f ^ n = a
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hf0)]
  · intro x y hxy
    exact ⟨1, by rw [Subalgebra.inclusion_injective _ hxy]⟩

theorem mem_awayIn_of_forall_mem_localizationAt (A : Subalgebra k E) (f : E) (hfA : f ∈ A) (hf0 : f ≠ 0) {z : E}
    (hz : ∀ p : Ideal A, p.IsPrime → (⟨f, hfA⟩ : A) ∉ p → z ∈ localizationAt A p) : z ∈ InvariantIdeals.awayIn A f := by
  let J := denominatorIdeal A (InvariantIdeals.awayIn A f) (le_awayIn A f) z
  have hrad : (⟨f, hfA⟩ : A) ∈ J.radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro Q ⟨hJQ, hQ⟩
    by_contra hfQ
    obtain ⟨a, b, hb, hab⟩ := exists_eq_div_of_mem_localizationAt A Q hQ (hz Q hQ hfQ)
    have hbJ : b ∈ J := by
      show (b : E) * z ∈ InvariantIdeals.awayIn A f
      have hb0 : (b : E) ≠ 0 := fun h0 => hb (by rw [Subtype.ext (h0.trans (ZeroMemClass.coe_zero A).symm)]; exact Q.zero_mem)
      rw [hab, mul_div_cancel₀ _ hb0]
      exact le_awayIn A f a.2
    exact hb (hJQ hbJ)
  obtain ⟨n, hn⟩ := (Ideal.mem_radical_iff).1 hrad
  have h1 : f ^ n * z ∈ InvariantIdeals.awayIn A f := by
    have : ((⟨f, hfA⟩ ^ n : A) : E) * z ∈ InvariantIdeals.awayIn A f := hn
    simpa using this
  have : z = f ^ n * z * (f⁻¹) ^ n := by
    rw [inv_pow, mul_comm (f ^ n) z, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hf0), mul_one]
  rw [this]
  exact mul_mem h1 (pow_mem (inv_mem_awayIn A f) n)

theorem isEtaleInclusion_of_forall_mem_iff {R C2 : Subalgebra k E} (hRC : R ≤ C2) (T : Subalgebra R E) (hT : ∀ x, x ∈ T ↔ x ∈ C2)
    (het : Algebra.Etale R T) : InvariantIdeals.IsEtaleInclusion hRC := by
  letI := (Subalgebra.inclusion hRC).toRingHom.toAlgebra
  let e : T ≃ₐ[R] C2 :=
    { toFun := fun x => ⟨x, (hT x).1 x.2⟩
      invFun := fun x => ⟨x, (hT x).2 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  exact Algebra.Etale.of_equiv e

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem isEtaleOver_awayIn_kummerChart (K : IntermediateField k E) (A : Subalgebra k E) (P : Set E) {r' t : ℕ}
    (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ)
    (hD : IsKummerDatum K A (InvariantIdeals.boundaryIdeal A P) G m h e) (hPA : P ⊆ A) (f : E) (hfP : f ∈ P) (hf0 : f ≠ 0) :
    InvariantIdeals.IsEtaleOver (InvariantIdeals.awayIn A f) (InvariantIdeals.awayIn (kummerChart K A G m h e) f) := by
  classical
  haveI := hD.isAlgClosed_base; haveI := hD.charZero_base; haveI := hD.isAlgClosed_ambient
  haveI : IsIntegrallyClosed A := hD.isIntegrallyClosed
  have hfA : f ∈ A := hPA hfP
  have hAC : A ≤ kummerChart K A G m h e := le_kummerChart K A G m h e hD.mem_functionField
  have hRle : InvariantIdeals.awayIn A f ≤ InvariantIdeals.awayIn (kummerChart K A G m h e) f := by
    unfold InvariantIdeals.awayIn
    exact Algebra.adjoin_mono (Set.union_subset_union_left _ hAC)
  refine ⟨hRle, ?_⟩

  let R := InvariantIdeals.awayIn A f
  letI iAR : Algebra A R := (Subalgebra.inclusion (le_awayIn A f)).toRingHom.toAlgebra
  haveI hloc := awayIn_isLocalization A f hfA hf0
  have hf0A : (⟨f, hfA⟩ : A) ≠ 0 := fun h0 => hf0 (congrArg Subtype.val h0 :)
  have hM : Submonoid.powers (⟨f, hfA⟩ : A) ≤ nonZeroDivisors A := powers_le_nonZeroDivisors_of_noZeroDivisors hf0A
  haveI hRic : IsIntegrallyClosed R := isIntegrallyClosed_of_isLocalization R (Submonoid.powers (⟨f, hfA⟩ : A)) hM
  haveI : IsScalarTower A R E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)

  have hoff : ∀ p : Ideal A, p.IsPrime → (⟨f, hfA⟩ : A) ∉ p → ¬ InvariantIdeals.boundaryIdeal A P ≤ p := by
    intro p hp hfp hle
    apply hfp
    apply hle
    exact Ideal.subset_span (show ((⟨f, hfA⟩ : A) : E) ∈ P from hfP)
  let z : Fin r' ⊕ Fin t → E := Sum.elim G h
  have hz0 : ∀ j, z j ≠ 0 := by
    rintro (i | a)
    · exact (hD.frame_mem_ne_zero i).2
    · exact (hD.equation_mem_ne_zero a).2
  have hzR : ∀ j, z j ∈ R ∧ (z j)⁻¹ ∈ R := by
    intro j
    constructor
    · refine mem_awayIn_of_forall_mem_localizationAt A f hfA hf0 (fun p hp hfp => ?_)
      have hU := hD.isUnit_localizationAt_of_not_le p hp (hoff p hp hfp)
      rcases j with i | a
      · exact (hU.1 i).1
      · exact (hU.2 a).1
    · refine mem_awayIn_of_forall_mem_localizationAt A f hfA hf0 (fun p hp hfp => ?_)
      have hU := hD.isUnit_localizationAt_of_not_le p hp (hoff p hp hfp)
      rcases j with i | a
      · exact (hU.1 i).2
      · exact (hU.2 a).2
  have hzU : ∀ j, IsUnit (⟨z j, (hzR j).1⟩ : R) := fun j =>
    isUnit_iff_exists_inv.2 ⟨⟨(z j)⁻¹, (hzR j).2⟩, Subtype.ext (mul_inv_cancel₀ (hz0 j))⟩
  have hrfin := kummerRoots_finite K G m h e (fun i => (hD.frame_mem_ne_zero i).1) (fun a => (hD.equation_mem_ne_zero a).1) hD.rootDegree_pos hD.equationOrder_pos
  have hcore := etale_adjoin_roots_of_isUnit (R := R) (L := E) Subtype.val_injective (isUnit_natCast_subalgebra R) hrfin.toFinset (by
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    rcases hx with ⟨i, hi⟩ | ⟨a', ha'⟩
    · exact ⟨m, hD.rootDegree_pos, ⟨z (Sum.inl i), (hzR _).1⟩, hzU _, hi⟩
    · exact ⟨e a', hD.equationOrder_pos a', ⟨z (Sum.inr a'), (hzR _).1⟩, hzU _, ha'⟩)
  rw [Set.Finite.coe_toFinset] at hcore
  obtain ⟨hetB, hicB⟩ := hcore
  set B := Algebra.adjoin R (kummerRoots G m h e) with hBdef
  have hRB : ∀ y ∈ R, y ∈ B := fun y hy => B.algebraMap_mem (⟨y, hy⟩ : R)

  have hRF : ∀ y ∈ R, y ∈ kummerField K G m h e := by
    intro y hy
    obtain ⟨a, ha, n, rfl⟩ := exists_eq_div_pow_of_mem_awayIn A f hfA hf0 hy
    exact div_mem (mem_kummerField_of_mem K G m h e (hD.mem_functionField _ ha)) (pow_mem (mem_kummerField_of_mem K G m h e (hD.mem_functionField _ hfA)) n)
  have hBF : ∀ x ∈ B, x ∈ kummerField K G m h e := by
    let FR : Subalgebra R E :=
      { toSubsemiring := (kummerField K G m h e).toSubalgebra.toSubsemiring
        algebraMap_mem' := fun y => hRF y y.2 }
    have hle : B ≤ FR := by
      rw [hBdef, Algebra.adjoin_le_iff]
      intro x hx
      exact kummerRoots_subset_kummerField K G m h e hx
    exact fun x hx => hle hx

  have hCB : ∀ x ∈ kummerChart K A G m h e, x ∈ B := by
    intro x hx
    have hxA : IsIntegral A x := hx.1
    have hxR : IsIntegral R x := IsIntegral.tower_top (A := R) hxA
    have hxB : IsIntegral B x := IsIntegral.tower_top (A := B) hxR
    refine (isIntegrallyClosed_subalgebra_iff B).1 hicB x hxB ?_
    refine mem_fracSubfield_of_mem_kummerField K G m h e B.toSubring ?_ ?_ x hx.2
    · intro w hw
      obtain ⟨a1, ha1, b1, hb1, hb10, rfl⟩ := hD.exists_eq_div w hw
      exact ⟨a1, hRB a1 (le_awayIn A f ha1), b1, hRB b1 (le_awayIn A f hb1), hb10, rfl⟩
    · intro y hy
      exact ⟨y, Algebra.subset_adjoin hy, 1, B.one_mem, one_ne_zero, (div_one y).symm⟩

  have hT : ∀ x, x ∈ B ↔ x ∈ InvariantIdeals.awayIn (kummerChart K A G m h e) f := by
    intro x
    constructor
    · intro hx
      let CR : Subalgebra R E :=
        { toSubsemiring := (InvariantIdeals.awayIn (kummerChart K A G m h e) f).toSubsemiring
          algebraMap_mem' := fun y => hRle y.2 }
      have hle : B ≤ CR := by
        rw [hBdef, Algebra.adjoin_le_iff]
        intro y hy
        have hyR : IsIntegral R y := by
          rcases hy with ⟨i, hi⟩ | ⟨a', ha'⟩
          · exact isIntegral_of_pow_eq_algebraMap hD.rootDegree_pos (c := ⟨z (Sum.inl i), (hzR _).1⟩) hi
          · exact isIntegral_of_pow_eq_algebraMap (hD.equationOrder_pos a') (c := ⟨z (Sum.inr a'), (hzR _).1⟩) ha'
        obtain ⟨⟨s, hs⟩, hsy⟩ :=
          IsIntegral.exists_multiple_integral_of_isLocalization (Submonoid.powers (⟨f, hfA⟩ : A)) y hyR
        obtain ⟨n, hn⟩ := hs
        rw [Submonoid.smul_def, Algebra.smul_def] at hsy
        have hsE : algebraMap A E s = f ^ n := by
          show ((s : A) : E) = f ^ n
          rw [← hn, SubmonoidClass.coe_pow]
        rw [hsE] at hsy
        have hyF : y ∈ kummerField K G m h e := kummerRoots_subset_kummerField K G m h e hy
        have hfF : f ^ n ∈ kummerField K G m h e := pow_mem (mem_kummerField_of_mem K G m h e (hD.mem_functionField _ hfA)) n
        have hC : f ^ n * y ∈ kummerChart K A G m h e := ⟨hsy, mul_mem hfF hyF⟩
        have : y = f ^ n * y * (f⁻¹) ^ n := by
          rw [inv_pow, mul_comm (f ^ n) y, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hf0), mul_one]
        show y ∈ InvariantIdeals.awayIn (kummerChart K A G m h e) f
        rw [this]
        exact mul_mem (le_awayIn _ f hC) (pow_mem (inv_mem_awayIn _ f) n)
      exact hle hx
    · intro hx
      have hle : InvariantIdeals.awayIn (kummerChart K A G m h e) f ≤ B.restrictScalars k := by
        unfold InvariantIdeals.awayIn
        rw [Algebra.adjoin_le_iff]
        rintro y (hy | hy)
        · exact hCB y hy
        · rw [Set.mem_singleton_iff] at hy
          rw [hy]
          exact hRB _ (inv_mem_awayIn A f)
      exact hle hx
  exact isEtaleInclusion_of_forall_mem_iff hRle B hT hetB

theorem kummerChart_isAdmissibleCover (K : IntermediateField k E) (A : Subalgebra k E) (P : Set E) {r' t : ℕ}
    (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) : KummerChartIsAdmissibleCover K A P G m h e := by
  intro hD hPA
  haveI := hD.isAlgClosed_ambient
  have hfrK : ∀ x, x ∈ InvariantIdeals.fractionFieldIn A ↔ x ∈ K := by
    intro x
    constructor
    · intro hx
      have hle : InvariantIdeals.fractionFieldIn A ≤ K := by
        unfold InvariantIdeals.fractionFieldIn
        rw [IntermediateField.adjoin_le_iff]
        exact fun y hy => hD.mem_functionField y hy
      exact hle hx
    · intro hx
      obtain ⟨a, ha, b, hb, -, rfl⟩ := hD.exists_eq_div x hx
      exact div_mem (IntermediateField.subset_adjoin k _ ha) (IntermediateField.subset_adjoin k _ hb)
  have hFeq : InvariantIdeals.fractionFieldIn A = K := IntermediateField.ext hfrK
  have hle : InvariantIdeals.fractionFieldIn A ≤ kummerField K G m h e := fun x hx => mem_kummerField_of_mem K G m h e ((hfrK x).1 hx)
  have key : ∀ (F0 : IntermediateField k E), F0 = K → ∀ h' : F0 ≤ kummerField K G m h e,
      FiniteDimensional F0 (IntermediateField.extendScalars h') := by
    rintro F0 rfl h'
    have : IntermediateField.extendScalars h' = kummerExtension F0 G m h e := IntermediateField.ext (fun x => Iff.rfl)
    rw [this]
    exact kummerExtension_finiteDimensional F0 G m h e (fun i => (hD.frame_mem_ne_zero i).1) (fun a => (hD.equation_mem_ne_zero a).1) hD.rootDegree_pos hD.equationOrder_pos
  exact ⟨hD.isIntegrallyClosed, kummerField K G m h e, hle, key _ hFeq hle, kummerChart_eq_normalizationIn K A G m h e,
    fun f hfP hf0 => isEtaleOver_awayIn_kummerChart K A P G m h e hD hPA f hfP hf0⟩

end B2

end Foliation.AllRanks.Global.KummerCharts
