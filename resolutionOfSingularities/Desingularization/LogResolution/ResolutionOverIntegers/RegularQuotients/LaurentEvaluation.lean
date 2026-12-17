import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TorusTorsor
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.LaurentEvaluationPrimes
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc AddMonoidAlgebra
universe u

section
variable {K₁ K₂ : Type u} [Field K₁] [Field K₂] [Algebra K₁ K₂] {r : ℕ}

def laurentMonomial {F : Type u} [Field F] (z : Fin r → F) (k : Fin r → ℤ) : F := ∏ j, z j ^ k j

theorem laurentMonomial_add {F : Type u} [Field F] {z : Fin r → F} (hz : ∀ j, z j ≠ 0) (a b : Fin r → ℤ) :
    laurentMonomial z (a + b) = laurentMonomial z a * laurentMonomial z b := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add₀ (hz _), Finset.prod_mul_distrib]

theorem laurentMonomial_zero {F : Type u} [Field F] (z : Fin r → F) : laurentMonomial z 0 = 1 := by simp [laurentMonomial]

theorem laurentMonomial_ne_zero {F : Type u} [Field F] {z : Fin r → F} (hz : ∀ j, z j ≠ 0) (k : Fin r → ℤ) : laurentMonomial z k ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hz j)

def stdBasisVector (j : Fin r) : Fin r → ℤ := Pi.single j 1

theorem laurentMonomial_stdBasisVector {F : Type u} [Field F] (z : Fin r → F) (j : Fin r) : laurentMonomial z (stdBasisVector j) = z j := by
  classical
  rw [laurentMonomial, Finset.prod_eq_single j]
  · simp [stdBasisVector]
  · intro l _ hl; simp [stdBasisVector, Pi.single_eq_of_ne hl]
  · simp

theorem laurentMonomial_neg {F : Type u} [Field F] (z : Fin r → F) (k : Fin r → ℤ) : laurentMonomial z (-k) = (laurentMonomial z k)⁻¹ := by
  simp [laurentMonomial, zpow_neg, Finset.prod_inv_distrib]

def laurentMonomialHom {F : Type u} [Field F] (z : Fin r → F) (hz : ∀ j, z j ≠ 0) : Multiplicative (Fin r → ℤ) →* F where
  toFun k := laurentMonomial z k.toAdd
  map_one' := by simp [laurentMonomial]
  map_mul' a b := by simp only [toAdd_mul]; exact laurentMonomial_add hz _ _

noncomputable def laurentEval {S : Type u} [CommRing S] (f : S →+* K₂) (z : Fin r → K₂) (hz : ∀ j, z j ≠ 0) :
    AddMonoidAlgebra S (Fin r → ℤ) →+* K₂ :=
  liftNCRingHom f (laurentMonomialHom z hz) (fun _ _ => Commute.all _ _)

theorem laurentEval_single {S : Type u} [CommRing S] (f : S →+* K₂) (z : Fin r → K₂) (hz : ∀ j, z j ≠ 0)
    (k : Fin r → ℤ) (c : S) : laurentEval f z hz (single k c) = f c * laurentMonomial z k := by
  simp [laurentEval, laurentMonomialHom]

theorem laurentEval_eq_sum {S : Type u} [CommRing S] (f : S →+* K₂) (z : Fin r → K₂) (hz : ∀ j, z j ≠ 0)
    (g : AddMonoidAlgebra S (Fin r → ℤ)) :
    laurentEval f z hz g = ∑ k ∈ g.coeff.support, f (g.coeff k) * laurentMonomial z k := by
  conv_lhs => rw [← sum_coeff_single g]
  rw [map_finsuppSum]
  simp only [Finsupp.sum, laurentEval_single]

noncomputable def twistMonoidHom (u : Fin r → K₁) (hu : ∀ j, u j ≠ 0) : Multiplicative (Fin r → ℤ) →* AddMonoidAlgebra K₁ (Fin r → ℤ) where
  toFun k := single k.toAdd (laurentMonomial u k.toAdd)
  map_one' := by simp [laurentMonomial]; rfl
  map_mul' a b := by simp only [toAdd_mul, single_mul_single, laurentMonomial_add hu]

noncomputable def twistRingHom (u : Fin r → K₁) (hu : ∀ j, u j ≠ 0) :
    AddMonoidAlgebra K₁ (Fin r → ℤ) →+* AddMonoidAlgebra K₁ (Fin r → ℤ) :=
  liftNCRingHom (algebraMap K₁ _) (twistMonoidHom u hu) (fun _ _ => Commute.all _ _)

theorem twistRingHom_single (u : Fin r → K₁) (hu : ∀ j, u j ≠ 0) (k : Fin r → ℤ) (c : K₁) :
    twistRingHom u hu (single k c) = single k (c * laurentMonomial u k) := by
  simp only [twistRingHom, liftNCRingHom_single, twistMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [coe_algebraMap, Function.comp_apply, single_mul_single, zero_add]
  rfl

theorem twistRingHom_coeff (u : Fin r → K₁) (hu : ∀ j, u j ≠ 0) (g : AddMonoidAlgebra K₁ (Fin r → ℤ))
    (k : Fin r → ℤ) : (twistRingHom u hu g).coeff k = g.coeff k * laurentMonomial u k := by
  classical
  induction g using induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, coeff_add, Finsupp.add_apply, hf, hg, add_mul]
  | single m c =>
    rw [twistRingHom_single]
    simp only [coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h; rfl
    · simp

end

section
variable {K₁ K₂ : Type u} [Field K₁] [Field K₂] [Algebra K₁ K₂] {r : ℕ}

theorem laurentEval_injective {lam : Fin r → K₂} (hind : AlgebraicIndependent K₁ lam) (hz : ∀ j, lam j ≠ 0) :
    Function.Injective (laurentEval (algebraMap K₁ K₂) lam hz) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro g hg
  set s := g.coeff.support with hs
  let N : Fin r → ℤ := fun j => ∑ k ∈ s, |k j|
  have hN : ∀ k ∈ s, ∀ j, 0 ≤ k j + N j := fun k hk j => by
    have h1 := Finset.single_le_sum (f := fun k : Fin r → ℤ => |k j|) (fun _ _ => abs_nonneg _) hk
    have h2 := neg_abs_le (k j)
    simp only [N] at h1 ⊢
    linarith
  let d : (Fin r → ℤ) → (Fin r →₀ ℕ) := fun k => Finsupp.equivFunOnFinite.symm (fun j => (k j + N j).toNat)
  have hdj : ∀ k ∈ s, ∀ j, ((d k j : ℕ) : ℤ) = k j + N j := by
    intro k hk j
    simp only [d, Finsupp.coe_equivFunOnFinite_symm]
    exact Int.toNat_of_nonneg (hN k hk j)
  have hd : ∀ k ∈ s, ∀ k' ∈ s, d k = d k' → k = k' := by
    intro k hk k' hk' h
    funext j
    have : ((d k j : ℕ) : ℤ) = ((d k' j : ℕ) : ℤ) := by rw [h]
    rw [hdj k hk j, hdj k' hk' j] at this
    linarith
  let P : MvPolynomial (Fin r) K₁ := ∑ k ∈ s, MvPolynomial.monomial (d k) (g.coeff k)
  have hP : MvPolynomial.aeval lam P = laurentEval (algebraMap K₁ K₂) lam hz g * laurentMonomial lam N := by
    rw [laurentEval_eq_sum, Finset.sum_mul]
    simp only [P, map_sum, MvPolynomial.aeval_monomial]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [mul_assoc, ← laurentMonomial_add hz]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_natCast, hdj k hk j, Pi.add_apply]
  rw [hg, zero_mul] at hP
  have hP0 := hind.eq_zero_of_aeval_eq_zero P hP
  refine coeff_injective (Finsupp.ext fun k => ?_)
  simp only [coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_contra hk
  have hks : k ∈ s := Finsupp.mem_support_iff.2 hk
  have := congrArg (MvPolynomial.coeff (d k)) hP0
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single k] at this
  · simp only [MvPolynomial.coeff_monomial, if_true, MvPolynomial.coeff_zero_apply] at this
    exact hk this
  · intro k' hk' hne
    rw [MvPolynomial.coeff_monomial, if_neg]
    exact fun h => hne (hd k' hk' k hks h)
  · intro h; exact absurd hks h

theorem laurentEval_scaled_eq_twistRingHom {lam : Fin r → K₂} (hz : ∀ j, lam j ≠ 0) (u : Fin r → K₁) (hu : ∀ j, u j ≠ 0)
    (hz' : ∀ j, algebraMap K₁ K₂ (u j) * lam j ≠ 0) (g : AddMonoidAlgebra K₁ (Fin r → ℤ)) :
    laurentEval (algebraMap K₁ K₂) (fun j => algebraMap K₁ K₂ (u j) * lam j) hz' g =
      laurentEval (algebraMap K₁ K₂) lam hz (twistRingHom u hu g) := by
  induction g using induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single m c =>
    rw [twistRingHom_single, laurentEval_single, laurentEval_single, map_mul, mul_assoc]
    congr 1
    simp only [laurentMonomial, mul_zpow, Finset.prod_mul_distrib, map_prod, map_zpow₀]

theorem coeff_mul_laurentMonomial_eq_of_laurentEval_eq {lam : Fin r → K₂} (hind : AlgebraicIndependent K₁ lam) (hz : ∀ j, lam j ≠ 0)
    (u v : Fin r → K₁) (hu : ∀ j, u j ≠ 0) (hv : ∀ j, v j ≠ 0)
    (hzu : ∀ j, algebraMap K₁ K₂ (u j) * lam j ≠ 0) (hzv : ∀ j, algebraMap K₁ K₂ (v j) * lam j ≠ 0)
    {P Q : AddMonoidAlgebra K₁ (Fin r → ℤ)}
    (h : laurentEval (algebraMap K₁ K₂) (fun j => algebraMap K₁ K₂ (u j) * lam j) hzu P =
      laurentEval (algebraMap K₁ K₂) (fun j => algebraMap K₁ K₂ (v j) * lam j) hzv Q) (k : Fin r → ℤ) :
    P.coeff k * laurentMonomial u k = Q.coeff k * laurentMonomial v k := by
  rw [laurentEval_scaled_eq_twistRingHom hz u hu, laurentEval_scaled_eq_twistRingHom hz v hv] at h
  have := congrArg (fun g => g.coeff k) (laurentEval_injective hind hz h)
  simpa only [twistRingHom_coeff] using this

theorem laurentEval_scaled_injective {lam : Fin r → K₂} (hind : AlgebraicIndependent K₁ lam) (hz : ∀ j, lam j ≠ 0)
    (u : Fin r → K₁) (hu : ∀ j, u j ≠ 0) (hzu : ∀ j, algebraMap K₁ K₂ (u j) * lam j ≠ 0) :
    Function.Injective (laurentEval (algebraMap K₁ K₂) (fun j => algebraMap K₁ K₂ (u j) * lam j) hzu) := by
  intro P Q h
  refine coeff_injective (Finsupp.ext fun k => ?_)
  have := coeff_mul_laurentMonomial_eq_of_laurentEval_eq hind hz u u hu hu hzu hzu h k
  exact mul_right_cancel₀ (laurentMonomial_ne_zero hu k) this

theorem laurentEval_comp {S : Type u} [CommRing S] (f : S →+* K₁) (z : Fin r → K₂) (hz : ∀ j, z j ≠ 0)
    (g : AddMonoidAlgebra S (Fin r → ℤ)) :
    laurentEval ((algebraMap K₁ K₂).comp f) z hz g = laurentEval (algebraMap K₁ K₂) z hz (mapRingHom _ f g) := by
  induction g using induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single m c => rw [mapRingHom_single, laurentEval_single, laurentEval_single]; rfl

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.LaurentEvaluationPrimes
