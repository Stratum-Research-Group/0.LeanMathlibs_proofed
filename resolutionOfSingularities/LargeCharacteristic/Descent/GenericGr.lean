import LargeCharacteristic.Descent.GenericData
import LargeCharacteristic.Foundations.FiniteAlgebraRoots

noncomputable section

namespace LargeCharacteristic

namespace Descent

namespace GenericData

universe u

variable {B : Type u} [CommRing B] (D : GenericData B)

private theorem genericGr_mk_vertexT :
    Ideal.Quotient.mk (Ideal.span {vertexT D.x D.Y D.N D.n}) (vertexT D.x D.Y D.N D.n) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

private theorem genericGr_grMap_C (a : B) :
    D.grMap (MvPolynomial.C (Ideal.Quotient.mk D.P a)) =
      Ideal.Quotient.mk (Ideal.span {vertexT D.x D.Y D.N D.n}) (algebraMap B D.rees a) := by
  simp [grMap, grMapA]

private theorem genericGr_grMap_X (j : Fin D.e) :
    D.grMap (MvPolynomial.X j) =
      Ideal.Quotient.mk (Ideal.span {vertexT D.x D.Y D.N D.n}) (vertexY D.x D.Y D.N D.n j) := by
  simp [grMap]

private theorem genericGr_monomial_mem (l : ℕ) (c : B)
    (hc : c ∈ weightedMonomialIdeal D.Y (fun j => (D.n j : ℝ) / D.N) l) :
    ∃ e : D.rees, (e : Laurent B 1) = Laurent.monomial (fun _ => -((l : ℤ) * D.N)) c ∧
      ∃ r : D.polyRing, D.grMap r = Ideal.Quotient.mk _ e := by
  unfold weightedMonomialIdeal at hc
  induction hc using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨b, hb, rfl⟩ := hg
    set s : ℕ := ∑ j, b j * D.n j with hs
    have hsl : l * D.N ≤ s := by
      have hN : (0 : ℝ) < D.N := by exact_mod_cast D.N_pos
      have h2 : (∑ j, (b j : ℝ) * ((D.n j : ℝ) / D.N)) * D.N = ∑ j, (b j : ℝ) * D.n j := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp
      have h1 : (l : ℝ) * D.N ≤ (s : ℝ) := by
        rw [hs]
        push_cast
        rw [← h2]
        exact mul_le_mul_of_nonneg_right hb hN.le
      exact_mod_cast h1
    refine ⟨(∏ j, vertexY D.x D.Y D.N D.n j ^ b j) * vertexT D.x D.Y D.N D.n ^ (s - l * D.N), ?_,
      (∏ j, MvPolynomial.X j ^ b j) * 0 ^ (s - l * D.N), ?_⟩
    · simp only [Subalgebra.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, vertexY, vertexT,
        Laurent.tau, Laurent.monomial, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.prod_single,
        AddMonoidAlgebra.single_mul_single, one_pow, mul_one]
      congr 1
      funext t
      have ht : t = 0 := Subsingleton.elim t 0
      subst ht
      simp only [Pi.add_apply, Finset.sum_apply, nsmul_eq_mul]
      rw [Nat.cast_sub hsl, hs]
      push_cast
      simp only [Pi.mul_apply, Pi.natCast_apply, Pi.sub_apply, Pi.single_eq_same, mul_one, mul_neg,
        Finset.sum_neg_distrib, Finset.sum_apply]
      ring
    · rw [map_mul, map_mul, map_prod, map_prod, map_pow, map_pow, genericGr_mk_vertexT, map_zero]
      simp only [map_pow, genericGr_grMap_X]
  | zero => exact ⟨0, by simp [Laurent.monomial], 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨e, he, r, hr⟩ := hx
    obtain ⟨e', he', r', hr'⟩ := hy
    exact ⟨e + e', by rw [Subalgebra.coe_add, he, he', Laurent.monomial, Laurent.monomial,
      Laurent.monomial, AddMonoidAlgebra.single_add], r + r', by rw [RingHom.map_add, RingHom.map_add, hr, hr']⟩
  | smul a x _ hx =>
    obtain ⟨e, he, r, hr⟩ := hx
    refine ⟨algebraMap B D.rees a * e, ?_, MvPolynomial.C (Ideal.Quotient.mk D.P a) * r, ?_⟩
    · rw [Subalgebra.coe_mul, he, Subalgebra.coe_algebraMap, AddMonoidAlgebra.coe_algebraMap]
      simp only [Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply, Laurent.monomial,
        AddMonoidAlgebra.single_mul_single, zero_add, smul_eq_mul]
    · rw [map_mul, map_mul, hr, genericGr_grMap_C]

private theorem genericGr_sum_single (s : Finset ℕ) (f : ℕ → B) (m : Fin 1 → ℤ) :
    ∑ l ∈ s, AddMonoidAlgebra.single m (f l) = AddMonoidAlgebra.single m (∑ l ∈ s, f l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, AddMonoidAlgebra.single_add]

private theorem genericGr_isIntegral (i : Fin D.m) :
    letI := D.grAlgebra; IsIntegral D.polyRing (D.grX i) := by
  letI := D.grAlgebra
  have hex : ∀ l : ℕ, ∃ e : D.rees, (1 ≤ l → l ≤ D.μ →
      (e : Laurent B 1) = Laurent.monomial (fun _ => -((l : ℤ) * D.N)) (D.c i l)) ∧
      ∃ r : D.polyRing, D.grMap r = Ideal.Quotient.mk _ e := by
    intro l
    by_cases hl : 1 ≤ l ∧ l ≤ D.μ
    · obtain ⟨e, he, r, hr⟩ := genericGr_monomial_mem D l (D.c i l) (D.c_mem i l hl.1 hl.2)
      exact ⟨e, fun _ _ => he, r, hr⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hl, 0, by simp⟩
  choose e he r hr using hex
  have hE : vertexX D.x D.Y D.N D.n i ^ D.μ + ∑ l ∈ Finset.Icc 1 D.μ,
      e l * vertexX D.x D.Y D.N D.n i ^ (D.μ - l) = 0 := by
    apply Subtype.ext
    rw [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, SubmonoidClass.coe_pow,
      Subalgebra.coe_zero]
    have hterm : ∀ l ∈ Finset.Icc 1 D.μ,
        ((e l * vertexX D.x D.Y D.N D.n i ^ (D.μ - l) : D.rees) : Laurent B 1) =
        AddMonoidAlgebra.single (fun _ => -((D.μ : ℤ) * D.N)) (D.c i l * D.x i ^ (D.μ - l)) := by
      intro l hl
      rw [Finset.mem_Icc] at hl
      rw [Subalgebra.coe_mul, SubmonoidClass.coe_pow, he l hl.1 hl.2]
      simp only [vertexX, Laurent.monomial, AddMonoidAlgebra.single_pow,
        AddMonoidAlgebra.single_mul_single]
      congr 1
      funext t
      simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
      rw [Nat.cast_sub hl.2]
      ring
    rw [Finset.sum_congr rfl hterm, genericGr_sum_single]
    have hx : ((vertexX D.x D.Y D.N D.n i : D.rees) : Laurent B 1) ^ D.μ =
        AddMonoidAlgebra.single (fun _ => -((D.μ : ℤ) * D.N)) (D.x i ^ D.μ) := by
      simp only [vertexX, Laurent.monomial, AddMonoidAlgebra.single_pow]
      congr 1
      funext t
      simp only [nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
      ring
    rw [hx, ← AddMonoidAlgebra.single_add, D.relation i]
    simp
  refine ⟨Polynomial.X ^ D.μ + ∑ l ∈ Finset.Icc 1 D.μ, Polynomial.C (r l) * Polynomial.X ^ (D.μ - l),
    ?_, ?_⟩
  · apply Polynomial.monic_X_pow_add
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun l hl => ?_)
    rw [Finset.mem_Icc] at hl
    refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
    exact_mod_cast (by omega : D.μ - l < D.μ)
  · rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    have h2 := congrArg (Ideal.Quotient.mk (Ideal.span {vertexT D.x D.Y D.N D.n})) hE
    rw [map_add, map_pow, map_sum, map_zero] at h2
    simp only [map_mul, map_pow] at h2
    show (Ideal.Quotient.mk _ (vertexX D.x D.Y D.N D.n i)) ^ D.μ + ∑ l ∈ Finset.Icc 1 D.μ,
      D.grMap (r l) * (Ideal.Quotient.mk _ (vertexX D.x D.Y D.N D.n i)) ^ (D.μ - l) = 0
    simp only [hr]
    exact h2

theorem genericGr_finite : letI := D.grAlgebra; Module.Finite D.polyRing D.gr := by
  letI := D.grAlgebra
  have htop : Algebra.adjoin D.polyRing (Set.range D.grX) = ⊤ := by
    rw [eq_top_iff]
    rintro g -
    obtain ⟨⟨v, hv⟩, rfl⟩ := Ideal.Quotient.mk_surjective g
    induction hv using Algebra.adjoin_induction with
    | mem v hv =>
      rcases hv with (rfl | ⟨i, rfl⟩) | ⟨j, rfl⟩
      · rw [show (⟨Laurent.tau 0, _⟩ : D.rees) = vertexT D.x D.Y D.N D.n from rfl,
          genericGr_mk_vertexT]
        exact zero_mem _
      · exact Algebra.subset_adjoin ⟨i, rfl⟩
      · rw [show (⟨_, _⟩ : D.rees) = vertexY D.x D.Y D.N D.n j from rfl, ← genericGr_grMap_X]
        exact Subalgebra.algebraMap_mem _ _
    | algebraMap a =>
      rw [show (⟨algebraMap B (Laurent B 1) a, _⟩ : D.rees) = algebraMap B D.rees a from rfl,
        ← genericGr_grMap_C]
      exact Subalgebra.algebraMap_mem _ _
    | add u w hu hw ihu ihw =>
      rw [show (⟨u + w, _⟩ : D.rees) = ⟨u, hu⟩ + ⟨w, hw⟩ from rfl, RingHom.map_add]
      exact add_mem ihu ihw
    | mul u w hu hw ihu ihw =>
      rw [show (⟨u * w, _⟩ : D.rees) = ⟨u, hu⟩ * ⟨w, hw⟩ from rfl, map_mul]
      exact mul_mem ihu ihw
  have hfg := fg_adjoin_of_finite (Set.finite_range D.grX)
    (by rintro _ ⟨i, rfl⟩; exact genericGr_isIntegral D i)
  rw [htop, Algebra.top_toSubmodule] at hfg
  exact ⟨hfg⟩

private theorem genericGr_isIntegrallyClosed {R : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] : ∀ n : ℕ, IsIntegrallyClosed (MvPolynomial (Fin n) R)
  | 0 => IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).toRingEquiv.symm
  | n + 1 => by
    haveI := genericGr_isIntegrallyClosed (R := R) n
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv R n).toRingEquiv.symm

theorem genericGr_exists_isGrCharSystem [D.P.IsPrime] (hA : IsIntegrallyClosed D.A)
    (hpos : 0 < D.rank) :
    ∃ (hfin : letI := D.grAlgebra; Module.Finite D.polyRing D.gr)
      (F : MonicSystem D.polyRing (Fin D.m)), D.IsGrCharSystem hfin F := by
  letI := D.grAlgebra
  haveI hfin : Module.Finite D.polyRing D.gr := D.genericGr_finite
  haveI : IsIntegrallyClosed D.polyRing := genericGr_isIntegrallyClosed D.e
  choose P hP using fun i => exists_genericCharpoly_eq_map (R := D.polyRing) (E := D.gr) (D.grX i)
  have hinj : Function.Injective (algebraMap D.polyRing (FractionRing D.polyRing)) :=
    IsFractionRing.injective _ _
  have hmonic : ∀ i, (P i).Monic := fun i =>
    Polynomial.monic_of_injective hinj (by rw [hP i]; exact genericCharpoly_monic _)
  have hdeg : ∀ i, (P i).natDegree = D.rank := fun i => by
    rw [← Polynomial.natDegree_map_eq_of_injective hinj, hP i, genericCharpoly_natDegree]
    rfl
  exact ⟨hfin, ⟨D.rank, P, hmonic, hdeg, hpos⟩, rfl, fun i => hP i⟩

end GenericData

end Descent

end LargeCharacteristic

end
