import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.IdempotentComponentsModP
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Coprime.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
universe u
namespace IdempotentsUnderCoaction
open LaurentPolynomial

section
variable {R : Type u} [CommRing R] {n : ℕ} {σ : Type u} [SetLike σ R] [AddSubmonoidClass σ R]
  (𝒜 : (Fin n → ℤ) → σ) [GradedRing 𝒜] (j : Fin n)

noncomputable def coactionOnComponent (d : Fin n → ℤ) : 𝒜 d →+ LaurentPolynomial R :=
  (AddMonoidHom.mulRight (T (d j) : LaurentPolynomial R)).comp
    ((LaurentPolynomial.C : R →+* LaurentPolynomial R).toAddMonoidHom.comp (AddSubmonoidClass.subtype (𝒜 d)))

noncomputable def coaction : R →+* LaurentPolynomial R :=
  (DirectSum.toSemiring (coactionOnComponent 𝒜 j)
    (by simp [coactionOnComponent, T_zero])
    (by
      intro i i' ai ai'
      simp only [coactionOnComponent, AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulRight]
      change C ((ai : R) * (ai' : R)) * T ((i + i') j) = _
      rw [Pi.add_apply, T_add, map_mul]; simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe]
      change _ = C (ai : R) * T (i j) * (C (ai' : R) * T (i' j))
      ring)).comp
    (DirectSum.decomposeRingEquiv 𝒜).toRingHom

theorem coaction_of_mem {d : Fin n → ℤ} {a : R} (ha : a ∈ 𝒜 d) : coaction 𝒜 j a = C a * T (d j) := by
  simp only [coaction, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [show (DirectSum.decomposeRingEquiv 𝒜) a = DirectSum.decompose 𝒜 a from rfl, DirectSum.decompose_of_mem 𝒜 ha,
    DirectSum.toSemiring_of]
  rfl

noncomputable def evalOne : LaurentPolynomial R →+* R := LaurentPolynomial.eval₂ (RingHom.id R) (1 : Rˣ)

theorem evalOne_coaction (x : R) : evalOne (coaction 𝒜 j x) = x := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous hx =>
    obtain ⟨a, ha⟩ := hx
    simp only [coaction_of_mem 𝒜 j ha, evalOne, eval₂_C_mul_T, one_zpow, Units.val_one, mul_one, RingHom.id_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end

theorem eq_C_of_idempotent_of_evalOne {R : Type u} [CommRing R] (E : LaurentPolynomial R) (e : R) (hE : E * E = E)
    (he : e * e = e) (h1 : evalOne E = e) : E = C e := by
  set Z := E - C e with hZdef
  have hc : C e * C e = C e := by rw [← map_mul, he]
  have hZ3 : Z ^ 3 = Z := by
    rw [hZdef]; linear_combination (E + 1 - 3 * C e) * hE + (3 * E - C e - 1) * hc
  have hZ1 : evalOne Z = 0 := by
    rw [hZdef, map_sub, h1, evalOne, eval₂_C, RingHom.id_apply, sub_self]
  obtain ⟨m, P, hP⟩ := exists_T_pow Z
  have hP3 : P ^ 3 = Polynomial.X ^ (2 * m) * P := by
    apply Polynomial.toLaurent_injective
    rw [map_pow, hP, map_mul, hP, Polynomial.toLaurent_X_pow, mul_pow, hZ3, T_pow,
      mul_comm (T _) (Z * T _), mul_assoc, ← T_add]
    congr 2; push_cast; ring
  have hPe : P.IsRoot 1 := by
    have h0 : evalOne (Polynomial.toLaurent P) = 0 := by rw [hP, map_mul, hZ1, zero_mul]
    rw [evalOne, eval₂_toLaurent] at h0
    rw [Units.val_one] at h0
    exact h0
  have hcop : IsCoprime (Polynomial.X - Polynomial.C (1 : R)) Polynomial.X :=
    ⟨-1, 1, by rw [map_one]; ring⟩
  have hdvd : ∀ k, 1 ≤ k → (Polynomial.X - Polynomial.C (1 : R)) ^ k ∣ P := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rw [pow_one]; exact Polynomial.dvd_iff_isRoot.2 hPe
    | succ k hk ih =>
      have h3 : (Polynomial.X - Polynomial.C (1 : R)) ^ (3 * k) ∣ P * Polynomial.X ^ (2 * m) := by
        rw [mul_comm P, ← hP3, pow_mul']; exact pow_dvd_pow_of_dvd ih 3
      have h4 := (hcop.pow (m := 3 * k) (n := 2 * m)).dvd_of_dvd_mul_right h3
      exact (pow_dvd_pow _ (by omega)).trans h4
  have hP0 : P = 0 := by
    rcases subsingleton_or_nontrivial R with hs | hs
    · exact Subsingleton.elim _ _
    by_contra hne
    obtain ⟨q, hq⟩ := hdvd (P.natDegree + 1) (by omega)
    have hmon : ((Polynomial.X - Polynomial.C (1 : R)) ^ (P.natDegree + 1)).Monic :=
      (Polynomial.monic_X_sub_C 1).pow _
    have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hne hq
    have hdeg := congrArg Polynomial.natDegree hq
    rw [hmon.natDegree_mul' hq0, (Polynomial.monic_X_sub_C (1 : R)).natDegree_pow,
      Polynomial.natDegree_X_sub_C] at hdeg
    omega
  have hZ0 : Z = 0 := by
    have h0 : Z * T m = 0 := by rw [← hP, hP0, map_zero]
    have : Z = Z * T m * T (-(m : ℤ)) := by rw [mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one]
    rw [this, h0, zero_mul]
  exact sub_eq_zero.1 hZ0

theorem idempotentMemDegreeZero : IdempotentMemDegreeZero.{u} := by
  intro R _ n σ _ _ 𝒜 _ e he
  classical
  have hcomp : ∀ (j : Fin n) (d : Fin n → ℤ), d j ≠ 0 → (DirectSum.decompose 𝒜 e d : R) = 0 := by
    intro j d hdj
    have hE : coaction 𝒜 j e = C e :=
      eq_C_of_idempotent_of_evalOne _ e (by rw [← map_mul, he.eq]) he.eq (evalOne_coaction 𝒜 j e)
    let π : R →+ R :=
      { toFun := fun x => (coaction 𝒜 j x).coeff (d j)
        map_zero' := by simp
        map_add' := fun x y => by simp }
    have hπ : ∀ x, (DirectSum.decompose 𝒜 (π x) d : R) = (DirectSum.decompose 𝒜 x d : R) := by
      intro x
      induction x using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp
      | homogeneous hx =>
        obtain ⟨a, ha⟩ := hx
        rename_i d'
        have hc : π a = if d' j = d j then a else 0 := by
          show (coaction 𝒜 j a).coeff (d j) = _
          rw [coaction_of_mem 𝒜 j ha, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        rw [hc]
        by_cases hdd : d' = d
        · subst hdd; rw [if_pos rfl]
        · rw [DirectSum.decompose_of_mem_ne 𝒜 ha hdd]
          split_ifs
          · exact DirectSum.decompose_of_mem_ne 𝒜 ha hdd
          · simp
      | add x y hx hy =>
        rw [map_add]
        simp only [DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add]
        rw [hx, hy]
    have hπe : π e = 0 := by
      show (coaction 𝒜 j e).coeff (d j) = 0
      rw [hE, ← single_eq_C, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (Ne.symm hdj)]
    rw [← hπ, hπe]; simp
  have hne : ∀ d, d ≠ 0 → (DirectSum.decompose 𝒜 e d : R) = 0 := by
    intro d hd
    obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
      by_contra h; push Not at h; exact hd (funext h)
    exact hcomp j d hj
  rw [← DirectSum.sum_support_decompose 𝒜 e, Finset.sum_eq_single 0 (fun d _ hd => hne d hd)
    (fun h => by rw [DFinsupp.notMem_support_iff.1 h]; simp)]
  exact SetLike.coe_mem _

end IdempotentsUnderCoaction
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
