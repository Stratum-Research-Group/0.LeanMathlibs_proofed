import Desingularization.MathlibCompat.RingHom
import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.Mixed.LogStage.FirstStageGraded

noncomputable section

open IsLocalRing

namespace LargeCharacteristic.Mixed

namespace FirstStageGraded

variable {A : Type*} [CommRing A] {r : ℕ}

def firstStageQuotientDeg (T : Finset (Fin r)) (α : Fin r →₀ ℕ) : Fin r → ℤ :=
  fun i => if i ∈ T then -2 * (α i : ℤ) else α i

theorem firstStageQuotientDeg_injective (T : Finset (Fin r)) :
    Function.Injective (firstStageQuotientDeg T) := by
  intro α β h
  ext i
  have := congrFun h i
  unfold firstStageQuotientDeg at this
  split_ifs at this <;> omega

def firstStageQuotientGen (T : Finset (Fin r)) (z : Fin r → A) (i : Fin r) : Laurent A r :=
  if i ∈ T then Laurent.monomial (Pi.single i (-2)) (z i) else Laurent.tau i

theorem firstStageQuotientGen_pow (T : Finset (Fin r)) (z : Fin r → A) (i : Fin r) (k : ℕ) :
    firstStageQuotientGen T z i ^ k = Laurent.monomial (firstStageQuotientDeg T (Finsupp.single i k))
      (if i ∈ T then z i ^ k else 1) := by
  unfold firstStageQuotientGen firstStageQuotientDeg
  split_ifs with hi
  · simp only [Laurent.monomial, AddMonoidAlgebra.single_pow]
    congr 1
    funext m
    simp only [Pi.smul_apply, Pi.single_apply, Finsupp.single_apply, smul_eq_mul, nsmul_eq_mul]
    by_cases hm : m = i
    · subst hm; simp [hi]; try ring
    · simp [hm, Ne.symm hm]
  · simp only [Laurent.tau, Laurent.monomial, AddMonoidAlgebra.single_pow, one_pow]
    congr 1
    funext m
    simp only [Pi.smul_apply, Pi.single_apply, Finsupp.single_apply, smul_eq_mul, nsmul_eq_mul]
    by_cases hm : m = i
    · subst hm; simp [hi]; try ring
    · simp [hm, Ne.symm hm]

theorem firstStageQuotient_aeval_monomial (T : Finset (Fin r)) (z : Fin r → A) (α : Fin r →₀ ℕ)
    (a : A) :
    MvPolynomial.aeval (firstStageQuotientGen T z) (MvPolynomial.monomial α a) =
      Laurent.monomial (firstStageQuotientDeg T α) (a * ∏ j ∈ T, z j ^ α j) := by
  classical
  rw [MvPolynomial.aeval_monomial, Finsupp.prod]
  simp only [firstStageQuotientGen_pow]
  rw [show (∏ i ∈ α.support, Laurent.monomial (firstStageQuotientDeg T (Finsupp.single i (α i)))
      (if i ∈ T then z i ^ α i else 1) : Laurent A r) =
      Laurent.monomial (∑ i ∈ α.support, firstStageQuotientDeg T (Finsupp.single i (α i)))
        (∏ i ∈ α.support, (if i ∈ T then z i ^ α i else 1)) from AddMonoidAlgebra.prod_single _ _ _]
  have hdeg : ∑ i ∈ α.support, firstStageQuotientDeg T (Finsupp.single i (α i)) =
      firstStageQuotientDeg T α := by
    funext m
    rw [Finset.sum_apply]
    by_cases hm : m ∈ α.support
    · rw [Finset.sum_eq_single m]
      · simp [firstStageQuotientDeg]
      · intro b _ hb
        simp [firstStageQuotientDeg, Finsupp.single_apply, hb]
      · intro h; exact absurd hm h
    · rw [Finset.sum_eq_zero]
      · have : α m = 0 := Finsupp.notMem_support_iff.1 hm
        simp [firstStageQuotientDeg, this]
      · intro b hb
        have hbm : b ≠ m := fun e => hm (e ▸ hb)
        simp [firstStageQuotientDeg, Finsupp.single_apply, hbm]
  have hprod : (∏ i ∈ α.support, (if i ∈ T then z i ^ α i else 1)) = ∏ j ∈ T, z j ^ α j := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    refine Finset.prod_subset (fun i hi => (Finset.mem_filter.1 hi).2) ?_
    intro j hjT hj
    have : α j = 0 := by
      by_contra h0
      exact hj (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 h0, hjT⟩)
    rw [this, pow_zero]
  rw [hdeg, hprod]
  simp only [Laurent.monomial, Algebra.algebraMap_eq_smul_one]
  rw [smul_mul_assoc, one_mul, AddMonoidAlgebra.smul_single']

theorem firstStageQuotient_aeval_coeff (T : Finset (Fin r)) (z : Fin r → A)
    (F : MvPolynomial (Fin r) A) (α : Fin r →₀ ℕ) :
    (MvPolynomial.aeval (firstStageQuotientGen T z) F).coeff (firstStageQuotientDeg T α) =
      F.coeff α * ∏ j ∈ T, z j ^ α j := by
  classical
  conv_lhs => rw [F.as_sum]
  rw [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [firstStageQuotient_aeval_monomial]
  by_cases hα : α ∈ F.support
  · rw [Finset.sum_eq_single α]
    · simp [Laurent.monomial, AddMonoidAlgebra.coeff_single]
    · intro v _ hv
      have hne : firstStageQuotientDeg T v ≠ firstStageQuotientDeg T α :=
        fun h => hv (firstStageQuotientDeg_injective T h)
      simp [Laurent.monomial, AddMonoidAlgebra.coeff_single, hne]
    · intro h; exact absurd hα h
  · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.1 hα, zero_mul]
    intro v hv
    have hne : firstStageQuotientDeg T v ≠ firstStageQuotientDeg T α :=
      fun h => hα (firstStageQuotientDeg_injective T h ▸ hv)
    simp [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hne]

theorem firstStageQuotientGen_mem (T : Finset (Fin r)) (z : Fin r → A) (i : Fin r) :
    firstStageQuotientGen T z i ∈ fsrPoly T z := by
  unfold firstStageQuotientGen
  split_ifs with hi
  · rw [fsrPoly, fsrAlgOf_monomial_mem, fsrJ, if_pos (show fsrPos T (Pi.single i (-2)) from
      fun k hk => by rw [Pi.single_eq_of_ne (fun e : k = i => hk (e ▸ hi))]),
      fsrG_single, if_pos hi, show fsrN (-2) = 1 by decide, pow_one]
    exact Ideal.mem_span_singleton_self _
  · exact fsrPoly_tau_mem T z i

def firstStageQuotientW (T : Finset (Fin r)) (z : Fin r → A) (i : Fin r) : fsrPoly T z :=
  ⟨firstStageQuotientGen T z i, firstStageQuotientGen_mem T z i⟩

def firstStageQuotientTau (T : Finset (Fin r)) (z : Fin r → A) (j : Fin r) : fsrPoly T z :=
  ⟨Laurent.tau j, fsrPoly_tau_mem T z j⟩

theorem firstStageQuotient_z_eq (T : Finset (Fin r)) (z : Fin r → A) {j : Fin r} (hj : j ∈ T) :
    algebraMap A (fsrPoly T z) (z j) =
      firstStageQuotientW T z j * firstStageQuotientTau T z j ^ 2 := by
  apply Subtype.ext
  simp only [Subalgebra.coe_algebraMap, Subalgebra.coe_mul, SubmonoidClass.coe_pow,
    firstStageQuotientW, firstStageQuotientTau, firstStageQuotientGen, if_pos hj, Laurent.tau,
    Laurent.monomial, AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.single_mul_single,
    mul_one]
  rw [show (Pi.single j (-2) : Fin r → ℤ) + 2 • Pi.single j 1 = 0 by
    funext k; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, Pi.zero_apply]
    split_ifs <;> simp]
  simp [AddMonoidAlgebra.coe_algebraMap]

section Iso

variable (T : Finset (Fin r)) (z : Fin r → A)

abbrev firstStageQuotientItau : Ideal (fsrPoly T z) :=
  Ideal.span ((fun j => (⟨Laurent.tau j, fsrPoly_tau_mem T z j⟩ : fsrPoly T z)) '' (T : Set (Fin r)))

abbrev firstStageQuotientIz : Ideal A := Ideal.span (Set.range fun j : T => z j)

theorem firstStageQuotient_tau_mem {j : Fin r} (hj : j ∈ T) :
    firstStageQuotientTau T z j ∈ firstStageQuotientItau T z :=
  Ideal.subset_span ⟨j, hj, rfl⟩

def firstStageQuotientBase : A ⧸ firstStageQuotientIz T z →+* fsrPoly T z ⧸ firstStageQuotientItau T z :=
  Ideal.Quotient.lift (firstStageQuotientIz T z)
    ((Ideal.Quotient.mk (firstStageQuotientItau T z)).comp (algebraMap A (fsrPoly T z))) (by
      intro a ha
      have hle : firstStageQuotientIz T z ≤ RingHom.ker
          ((Ideal.Quotient.mk (firstStageQuotientItau T z)).comp (algebraMap A (fsrPoly T z))) := by
        rw [Ideal.span_le]
        rintro _ ⟨⟨j, hj⟩, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
          firstStageQuotient_z_eq T z hj]
        exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ (firstStageQuotient_tau_mem T z hj) 2
          two_pos)
      exact hle ha)

def firstStageQuotientMap :
    MvPolynomial (Fin r) (A ⧸ firstStageQuotientIz T z) →+* fsrPoly T z ⧸ firstStageQuotientItau T z :=
  MvPolynomial.eval₂Hom (firstStageQuotientBase T z)
    (fun i => Ideal.Quotient.mk _ (firstStageQuotientW T z i))

theorem firstStageQuotientMap_map (F : MvPolynomial (Fin r) A) :
    firstStageQuotientMap T z (MvPolynomial.map (Ideal.Quotient.mk _) F) =
      Ideal.Quotient.mk _ (MvPolynomial.aeval (firstStageQuotientW T z) F) := by
  have : (firstStageQuotientMap T z).comp (MvPolynomial.map (Ideal.Quotient.mk _)) =
      (Ideal.Quotient.mk (firstStageQuotientItau T z)).comp
        (MvPolynomial.aeval (firstStageQuotientW T z)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [firstStageQuotientMap, firstStageQuotientBase]
    · intro i
      simp [firstStageQuotientMap]
  exact congrArg (fun φ => φ F) this

theorem firstStageQuotientMap_C (a : A) :
    firstStageQuotientMap T z (MvPolynomial.C (Ideal.Quotient.mk _ a)) =
      Ideal.Quotient.mk _ (algebraMap A (fsrPoly T z) a) := by
  simp [firstStageQuotientMap, firstStageQuotientBase]

end Iso

section Bij

variable (T : Finset (Fin r)) (z : Fin r → A)

theorem firstStageQuotient_coe_aeval (F : MvPolynomial (Fin r) A) :
    ((MvPolynomial.aeval (firstStageQuotientW T z) F : fsrPoly T z) : Laurent A r) =
      MvPolynomial.aeval (firstStageQuotientGen T z) F := by
  rw [← Subalgebra.val_apply, MvPolynomial.comp_aeval_apply]
  rfl

theorem firstStageQuotientMap_injective [IsDomain A] (hz0 : ∀ j ∈ T, z j ≠ 0) :
    Function.Injective (firstStageQuotientMap T z) := by
  classical
  rw [RingHom.injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨F, rfl⟩ := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective f
  rw [firstStageQuotientMap_map, Ideal.Quotient.eq_zero_iff_mem] at hf
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' (R := fsrPoly T z)).1 hf
  ext α
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply, Ideal.Quotient.eq_zero_iff_mem]
  set zα : A := ∏ j ∈ T, z j ^ α j with hzα
  have h1 := congrArg (fun y : fsrPoly T z => (y : Laurent A r).coeff (firstStageQuotientDeg T α)) hc
  simp only [firstStageQuotient_coe_aeval, firstStageQuotient_aeval_coeff] at h1
  rw [AddSubmonoidClass.coe_finsetSum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h1
  have hterm : ∀ j ∈ T, ∃ u : A, ((c j • (⟨Laurent.tau j, fsrPoly_tau_mem T z j⟩ : fsrPoly T z) :
      fsrPoly T z) : Laurent A r).coeff (firstStageQuotientDeg T α) = u * (z j * zα) := by
    intro j hj
    have hmem := (c j).2 (firstStageQuotientDeg T α - Pi.single j 1)
    have hle : fsrJ T z (firstStageQuotientDeg T α - Pi.single j 1) ≤
        Ideal.span {fsrG T z (firstStageQuotientDeg T α - Pi.single j 1)} := by
      unfold fsrJ; split_ifs
      · exact le_rfl
      · exact bot_le
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 (hle hmem)
    refine ⟨u, ?_⟩
    rw [smul_eq_mul, Subalgebra.coe_mul]
    show ((c j : Laurent A r) * AddMonoidAlgebra.single (Pi.single j 1) 1).coeff _ = _
    rw [AddMonoidAlgebra.coeff_mul_single_apply, mul_one, ← sub_eq_add_neg, ← hu]
    congr 1
    unfold fsrG
    rw [hzα, ← Finset.mul_prod_erase T _ hj, ← Finset.mul_prod_erase T (fun k => z k ^ α k) hj,
      ← mul_assoc]
    congr 1
    · simp only [Pi.sub_apply, Pi.single_eq_same, firstStageQuotientDeg, if_pos hj]
      rw [show fsrN (-2 * (α j : ℤ) - 1) = α j + 1 by unfold fsrN; omega, pow_succ, mul_comm]
    · refine Finset.prod_congr rfl fun k hk => ?_
      have hkj : k ≠ j := Finset.ne_of_mem_erase hk
      have hkT : k ∈ T := Finset.mem_of_mem_erase hk
      simp only [Pi.sub_apply, Pi.single_eq_of_ne hkj, sub_zero, firstStageQuotientDeg, if_pos hkT]
      rw [show fsrN (-2 * (α k : ℤ)) = α k by unfold fsrN; omega]
  choose! u hu using hterm
  rw [Finset.sum_congr rfl hu] at h1
  have h2 : F.coeff α * zα = zα * ∑ j ∈ T, u j * z j := by
    rw [← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hzα0 : zα ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj => pow_ne_zero _ (hz0 j hj)
  rw [mul_comm] at h2
  have h3 := mul_left_cancel₀ hzα0 h2
  rw [h3]
  refine Ideal.sum_mem _ fun j hj => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨j, hj⟩, rfl⟩)

end Bij

section Surj

variable (T : Finset (Fin r)) (z : Fin r → A)

theorem firstStageQuotient_vec_mem_range (l : fsrIdx T) :
    ∃ f, firstStageQuotientMap T z f = Ideal.Quotient.mk _ (fsrVec T z l) := by
  classical
  set β : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm
    (fun i => if i ∈ T then fsrN (l.1 i) else (l.1 i).toNat) with hβ
  set e : Fin r → ℕ := fun j => (l.1 j + 2 * fsrN (l.1 j)).toNat with he
  have hprod : fsrVec T z l = MvPolynomial.aeval (firstStageQuotientW T z)
      (MvPolynomial.monomial β (1 : A)) * ∏ j ∈ T, firstStageQuotientTau T z j ^ e j := by
    apply Subtype.ext
    have hA := firstStageQuotient_coe_aeval T z (MvPolynomial.monomial β (1 : A))
    rw [firstStageQuotient_aeval_monomial] at hA
    rw [Subalgebra.coe_mul, hA, SubmonoidClass.coe_finsetProd]
    simp only [SubmonoidClass.coe_pow, firstStageQuotientTau, Laurent.tau, Laurent.monomial,
      AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.prod_single, Finset.prod_const_one,
      AddMonoidAlgebra.single_mul_single, mul_one, one_mul, fsrVec]
    congr 1
    · funext k
      have hβk : β k = if k ∈ T then fsrN (l.1 k) else (l.1 k).toNat := by
        rw [hβ, Finsupp.coe_equivFunOnFinite_symm]
      rw [Pi.add_apply, Finset.sum_apply]
      by_cases hk : k ∈ T
      · rw [Finset.sum_eq_single k]
        · simp only [firstStageQuotientDeg, if_pos hk, hβk, Pi.smul_apply, Pi.single_eq_same,
            nsmul_eq_mul, mul_one, he]
          unfold fsrN
          omega
        · intro c _ hc
          simp only [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hc), smul_zero]
        · intro h; exact absurd hk h
      · rw [Finset.sum_eq_zero fun c hc => by
          simp only [Pi.smul_apply, Pi.single_eq_of_ne (fun e : k = c => hk (e ▸ hc)), smul_zero]]
        simp only [firstStageQuotientDeg, if_neg hk, hβk, add_zero]
        have := l.2 k hk
        omega
    · unfold fsrG
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [hβ, Finsupp.coe_equivFunOnFinite_symm]
      simp only [if_pos hj]
  by_cases hz : ∀ j ∈ T, e j = 0
  · refine ⟨MvPolynomial.map (Ideal.Quotient.mk _) (MvPolynomial.monomial β (1 : A)), ?_⟩
    rw [hprod, Finset.prod_eq_one fun j hj => by rw [hz j hj, pow_zero], mul_one]
    exact firstStageQuotientMap_map T z _
  · push Not at hz
    obtain ⟨j, hj, hej⟩ := hz
    refine ⟨0, ?_⟩
    rw [map_zero, hprod, map_mul, map_prod, Finset.prod_eq_zero hj, mul_zero]
    rw [map_pow, Ideal.Quotient.eq_zero_iff_mem.2 (firstStageQuotient_tau_mem T z hj),
      zero_pow hej]

theorem firstStageQuotientMap_surjective : Function.Surjective (firstStageQuotientMap T z) := by
  classical
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hx : x ∈ Submodule.span A (Set.range (fsrVec T z)) := fsrVec_span T z Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact firstStageQuotient_vec_mem_range T z l
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨f, hf⟩ := hx
    obtain ⟨g, hg⟩ := hy
    exact ⟨f + g, by rw [RingHom.map_add, hf, hg, RingHom.map_add]⟩
  | smul a x _ hx =>
    obtain ⟨f, hf⟩ := hx
    refine ⟨MvPolynomial.C (Ideal.Quotient.mk _ a) * f, ?_⟩
    rw [map_mul, hf, firstStageQuotientMap_C, ← map_mul, Algebra.smul_def]

end Surj

section Equiv

variable (T : Finset (Fin r)) (z : Fin r → A)

def firstStageQuotientEquiv [IsDomain A] (hz0 : ∀ j ∈ T, z j ≠ 0) :
    MvPolynomial (Fin r) (A ⧸ firstStageQuotientIz T z) ≃+*
      fsrPoly T z ⧸ firstStageQuotientItau T z :=
  RingEquiv.ofBijective (firstStageQuotientMap T z)
    ⟨firstStageQuotientMap_injective T z hz0, firstStageQuotientMap_surjective T z⟩

theorem firstStageQuotientEquiv_C [IsDomain A] (hz0 : ∀ j ∈ T, z j ≠ 0) (a : A) :
    firstStageQuotientEquiv T z hz0 (MvPolynomial.C (Ideal.Quotient.mk _ a)) =
      Ideal.Quotient.mk _ (algebraMap A (fsrPoly T z) a) :=
  firstStageQuotientMap_C T z a

theorem firstStageQuotientEquiv_X [IsDomain A] (hz0 : ∀ j ∈ T, z j ≠ 0) (i : Fin r) :
    firstStageQuotientEquiv T z hz0 (MvPolynomial.X i) =
      Ideal.Quotient.mk _ (firstStageQuotientW T z i) := by
  show firstStageQuotientMap T z (MvPolynomial.X i) = _
  simp [firstStageQuotientMap]

theorem fsrPoly_exists_quotientMap [IsDomain A] (hz0 : ∀ j ∈ T, z j ≠ 0) :
    ∃ π : fsrPoly T z →+* MvPolynomial (Fin r) (A ⧸ Ideal.span (Set.range fun j : T => z j)),
      Function.Surjective π ∧
      (∀ a : A, π (algebraMap A _ a) = MvPolynomial.C (Ideal.Quotient.mk _ a)) ∧
      RingHom.ker π ≤ Ideal.span ((fun j => (⟨Laurent.tau j, fsrPoly_tau_mem T z j⟩ : fsrPoly T z)) ''
        (T : Set (Fin r))) := by
  set e := firstStageQuotientEquiv T z hz0
  refine ⟨(e.symm : fsrPoly T z ⧸ firstStageQuotientItau T z →+* _).comp (Ideal.Quotient.mk _),
    e.symm.surjective.comp Ideal.Quotient.mk_surjective, fun a => ?_, fun x hx => ?_⟩
  · rw [RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_eq,
      firstStageQuotientEquiv_C]
  · rw [RingHom.mem_ker, RingHom.comp_apply, RingEquiv.coe_toRingHom,
      RingEquiv.symm_apply_eq, map_zero, Ideal.Quotient.eq_zero_iff_mem] at hx
    exact hx

end Equiv

end FirstStageGraded

end LargeCharacteristic.Mixed
