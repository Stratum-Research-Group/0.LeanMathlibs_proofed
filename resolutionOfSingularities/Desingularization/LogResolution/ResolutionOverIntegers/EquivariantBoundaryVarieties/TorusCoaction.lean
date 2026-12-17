import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ExponentDegree
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant MvPolynomial DirectSum
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ}

abbrev RationalFunctionField (K : Type u) [Field K] (j : ℕ) := FractionRing (MvPolynomial (Fin j) K)

noncomputable def torusVar (i : Fin j) : RationalFunctionField K j := algebraMap (MvPolynomial (Fin j) K) _ (X i)

theorem torusVar_ne_zero (i : Fin j) : (torusVar i : RationalFunctionField K j) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin j) K) (RationalFunctionField K j))).2 (X_ne_zero i)

noncomputable def laurentMonomial (l : Fin j → ℤ) : RationalFunctionField K j := ∏ i, torusVar i ^ l i

theorem laurentMonomial_add (l l' : Fin j → ℤ) : (laurentMonomial (l + l') : RationalFunctionField K j) = laurentMonomial l * laurentMonomial l' := by
  simp only [laurentMonomial, Pi.add_apply]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (torusVar_ne_zero i) _ _

theorem laurentMonomial_zero : (laurentMonomial 0 : RationalFunctionField K j) = 1 := by simp [laurentMonomial]

theorem laurentMonomial_ne_zero (l : Fin j → ℤ) : (laurentMonomial l : RationalFunctionField K j) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (torusVar_ne_zero i)

theorem algebraMap_monomial (e : Fin j →₀ ℕ) (y : K) :
    algebraMap (MvPolynomial (Fin j) K) (RationalFunctionField K j) (monomial e y) =
      algebraMap (MvPolynomial (Fin j) K) (RationalFunctionField K j) (C y) * laurentMonomial (expToDegree e) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _), map_mul, map_prod]
  congr 1
  simp only [laurentMonomial, expToDegree, map_pow, zpow_natCast]
  rfl

variable (G : TorusGrading k K j)

noncomputable def componentToLaurent (l : Fin j → ℤ) : G.pc l →+ RationalFunctionField K j :=
  AddMonoidHom.mk' (fun y => algebraMap (MvPolynomial (Fin j) K) _ (C (y : K)) * laurentMonomial l) (fun a b => by
    simp only [Submodule.coe_add, map_add, add_mul])

noncomputable def coaction : HomogeneousDirectSum G →+* RationalFunctionField K j :=
  DirectSum.toSemiring (componentToLaurent G) (by simp [componentToLaurent, laurentMonomial_zero]) (fun {l l'} ai aj => by
    simp only [componentToLaurent, AddMonoidHom.mk'_apply, SetLike.coe_gMul, map_mul, laurentMonomial_add]; ring)

theorem coaction_of (l : Fin j → ℤ) (y : G.pc l) :
    coaction G (of (fun l => G.pc l) l y) = algebraMap (MvPolynomial (Fin j) K) _ (C (y : K)) * laurentMonomial l :=
  DirectSum.toSemiring_of _ _ _ _ _

theorem of_apply_coe (a l : Fin j → ℤ) (y : G.pc a) :
    (((of (fun l => G.pc l) a y) l : G.pc l) : K) = if a = l then (y : K) else 0 := by
  by_cases h : a = l
  · subst h; simp [DirectSum.of_eq_same]
  · simp [DirectSum.of_apply, h]

def constDegree (M : ℕ) : Fin j → ℤ := fun _ => (M : ℤ)

noncomputable def degreeToExp (l : Fin j → ℤ) : Fin j →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (l i).toNat)

theorem expToDegree_degreeToExp {l : Fin j → ℤ} (h : ∀ i, 0 ≤ l i) : expToDegree (degreeToExp l) = l := by
  funext i; simp [expToDegree, degreeToExp, Int.toNat_of_nonneg (h i)]

theorem expToDegree_inj {m m' : Fin j →₀ ℕ} (h : expToDegree m = expToDegree m') : m = m' := by
  ext i; have := congrFun h i; simp only [expToDegree] at this; exact_mod_cast this

open Classical in
noncomputable def negDegreeBound (r : HomogeneousDirectSum G) : ℕ := r.support.sup (fun l => Finset.univ.sup (fun i => (-(l i)).toNat))

open Classical in
theorem neg_negDegreeBound_le (r : HomogeneousDirectSum G) {l : Fin j → ℤ} (hl : l ∈ r.support) (i : Fin j) : -(negDegreeBound G r : ℤ) ≤ l i := by
  have h1 : (-(l i)).toNat ≤ negDegreeBound G r :=
    le_trans (Finset.le_sup (f := fun i => (-(l i)).toNat) (Finset.mem_univ i))
      (Finset.le_sup (f := fun l : Fin j → ℤ => Finset.univ.sup (fun i => (-(l i)).toNat)) hl)
  have h2 : -(l i) ≤ ((-(l i)).toNat : ℤ) := Int.self_le_toNat _
  omega

theorem exists_polynomial_coaction_sum_eq (M : ℕ) (s : Finset (Fin j → ℤ)) (c : (l : Fin j → ℤ) → G.pc l)
    (hM : ∀ l ∈ s, ∀ i, -(M : ℤ) ≤ l i) :
    ∃ p : MvPolynomial (Fin j) K, algebraMap _ (RationalFunctionField K j) p = laurentMonomial (constDegree M) * coaction G (∑ l ∈ s, of _ l (c l)) ∧
      (∀ m, p.coeff m = (((∑ l ∈ s, of (fun l => G.pc l) l (c l)) (expToDegree m - constDegree M) : G.pc _) : K)) ∧
      eval (fun _ => (1 : K)) p = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant.coeRingHom G (∑ l ∈ s, of _ l (c l)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, fun m => by simp, by simp⟩
  | insert a s has ih =>
    obtain ⟨p, h1, h2, h3⟩ := ih fun l hl => hM l (Finset.mem_insert_of_mem hl)
    have ha : ∀ i, 0 ≤ (a + (constDegree M : Fin j → ℤ)) i := fun i => by
      have := hM a (Finset.mem_insert_self a s) i; simp only [Pi.add_apply, constDegree]; omega
    refine ⟨monomial (degreeToExp (a + constDegree M)) ((c a : G.pc a) : K) + p, ?_, fun m => ?_, ?_⟩
    · rw [map_add, h1, Finset.sum_insert has, map_add, mul_add, algebraMap_monomial, expToDegree_degreeToExp ha, coaction_of, laurentMonomial_add]
      ring
    · rw [MvPolynomial.coeff_add_apply, h2, Finset.sum_insert has, DirectSum.add_apply, Submodule.coe_add, coeff_monomial,
        of_apply_coe]
      congr 1
      by_cases h : a = expToDegree m - constDegree M
      · rw [if_pos h, if_pos]
        apply expToDegree_inj; rw [expToDegree_degreeToExp ha, h]; abel
      · rw [if_neg h, if_neg]
        intro e; apply h; rw [← e, expToDegree_degreeToExp ha]; abel
    · rw [map_add, h3, Finset.sum_insert has, map_add, eval_monomial, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant.coeRingHom_of]
      simp

open Classical in
theorem exists_polynomial_coaction_eq (r : HomogeneousDirectSum G) (M : ℕ) (hM : ∀ l ∈ r.support, ∀ i, -(M : ℤ) ≤ l i) :
    ∃ p : MvPolynomial (Fin j) K, algebraMap _ (RationalFunctionField K j) p = laurentMonomial (constDegree M) * coaction G r ∧
      (∀ m, p.coeff m = ((r (expToDegree m - constDegree M) : G.pc _) : K)) ∧ eval (fun _ => (1 : K)) p = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant.coeRingHom G r := by
  have := exists_polynomial_coaction_sum_eq G M r.support (fun l => r l) hM
  rwa [DirectSum.sum_support_of] at this

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization
