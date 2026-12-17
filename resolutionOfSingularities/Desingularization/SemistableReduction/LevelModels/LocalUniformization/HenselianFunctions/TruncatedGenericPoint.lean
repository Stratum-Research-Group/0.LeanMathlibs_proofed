import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushedEmbeddings
open MvPolynomial
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace TateHensel

variable {e m : ℕ}

def coeffVanishingIdeal (K : Type*) [CommRing K] (N : Finset (Fin e →₀ ℕ)) (hN : ∀ a ∈ N, ∀ b ≤ a, b ∈ N) :
    Ideal (MvPolynomial (Fin e) K) where
  carrier := {p | ∀ a ∈ N, coeff a p = 0}
  add_mem' := fun {p q} hp hq a ha => by simp [MvPolynomial.coeff_add_apply, hp a ha, hq a ha]
  zero_mem' := fun a _ => by simp
  smul_mem' := fun c {p} hp a ha => by
    classical
    simp only [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero (fun x hx => ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [hp x.2 (hN a ha _ (by rw [← hx]; exact le_add_self)), mul_zero]

theorem mem_coeffVanishingIdeal {K : Type*} [CommRing K] {N : Finset (Fin e →₀ ℕ)} {hN : ∀ a ∈ N, ∀ b ≤ a, b ∈ N}
    {p : MvPolynomial (Fin e) K} : p ∈ coeffVanishingIdeal K N hN ↔ ∀ a ∈ N, coeff a p = 0 := Iff.rfl

theorem eval₂_sub_eval₂_mem_of_sub_mem {R S ι : Type*} [CommRing R] [CommRing S] (J : Ideal S) (φ : R →+* S) (y y' : ι → S)
    (h : ∀ i, y' i - y i ∈ J) (Q : MvPolynomial ι R) : eval₂ φ y' Q - eval₂ φ y Q ∈ J := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [eval₂_add, eval₂_add, add_sub_add_comm]
    exact J.add_mem hp hq
  | mul_X p i hp =>
    rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X]
    have e1 : eval₂ φ y' p * y' i - eval₂ φ y p * y i =
        (eval₂ φ y' p - eval₂ φ y p) * y' i + eval₂ φ y p * (y' i - y i) := by ring
    rw [e1]
    exact J.add_mem (J.mul_mem_right _ hp) (J.mul_mem_left _ (h i))

theorem coeff_eval₂_congr_of_isLowerSet {R K ι : Type*} [CommRing R] [CommRing K] (N : Finset (Fin e →₀ ℕ))
    (hN : ∀ a ∈ N, ∀ b ≤ a, b ∈ N) (φ : R →+* MvPolynomial (Fin e) K) (y y' : ι → MvPolynomial (Fin e) K)
    (h : ∀ i, ∀ a ∈ N, coeff a (y' i) = coeff a (y i)) (Q : MvPolynomial ι R) (a : Fin e →₀ ℕ) (ha : a ∈ N) :
    coeff a (eval₂ φ y' Q) = coeff a (eval₂ φ y Q) := by
  have hmem := eval₂_sub_eval₂_mem_of_sub_mem (coeffVanishingIdeal K N hN) φ y y'
    (fun i => mem_coeffVanishingIdeal.2 fun b hb => by rw [AddMonoidAlgebra.coeff_sub_apply, h i b hb, sub_self]) Q
  have h2 := mem_coeffVanishingIdeal.1 hmem a ha
  rwa [AddMonoidAlgebra.coeff_sub_apply, sub_eq_zero] at h2

variable {A : Type u} [CommRing A]

noncomputable def truncatedPolynomial {K : Type*} [CommRing K] (N : Finset (Fin e →₀ ℕ)) (x : Fin m × N → K) :
    Fin m → MvPolynomial (Fin e) K :=
  fun l => ∑ d2 : N, monomial (d2 : Fin e →₀ ℕ) (x (l, d2))

noncomputable def substTruncatedGenericPoint (N : Finset (Fin e →₀ ℕ)) :
    MvPolynomial (Fin m) (MvPolynomial (Fin e) A) →+* MvPolynomial (Fin e) (MvPolynomial (Fin m × N) A) :=
  eval₂Hom (map C) (truncatedPolynomial N fun k => X k)

theorem eval₂_coeff_substTruncatedGenericPoint {K : Type*} [CommRing K] (N : Finset (Fin e →₀ ℕ)) (ψ : A →+* K) (x : Fin m × N → K)
    (Q : MvPolynomial (Fin m) (MvPolynomial (Fin e) A)) (d1 : Fin e →₀ ℕ) :
    eval₂ ψ x (coeff d1 (substTruncatedGenericPoint N Q)) = coeff d1 (eval₂ (map ψ) (truncatedPolynomial N x) Q) := by
  have key : (map (eval₂Hom ψ x)).comp (substTruncatedGenericPoint (A := A) N) = eval₂Hom (map ψ) (truncatedPolynomial N x) := by
    apply MvPolynomial.ringHom_ext
    · intro b
      simp [substTruncatedGenericPoint, map_map]
    · intro l
      simp [substTruncatedGenericPoint, truncatedPolynomial, map_sum, map_monomial]
  have hk := congrArg (fun g => coeff d1 (g Q)) key
  simp only [RingHom.comp_apply, coeff_map, coe_eval₂Hom] at hk
  exact hk

theorem coeff_truncatedPolynomial {K : Type*} [CommRing K] (N : Finset (Fin e →₀ ℕ)) (x : Fin m × N → K) (l : Fin m)
    (a : Fin e →₀ ℕ) (ha : a ∈ N) : coeff a (truncatedPolynomial N x l) = x (l, ⟨a, ha⟩) := by
  classical
  simp only [truncatedPolynomial, coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single ⟨a, ha⟩]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h
    exact hb (Subtype.ext h)
  · simp

theorem aeval_coeff_substTruncatedGenericPoint (N : Finset (Fin e →₀ ℕ)) (hN : ∀ a ∈ N, ∀ b ≤ a, b ∈ N) (y : Fin m → MvPolynomial (Fin e) A)
    (Q : MvPolynomial (Fin m) (MvPolynomial (Fin e) A)) (d1 : Fin e →₀ ℕ) (hd1 : d1 ∈ N) :
    aeval (fun k : Fin m × N => coeff (k.2 : Fin e →₀ ℕ) (y k.1)) (coeff d1 (substTruncatedGenericPoint N Q)) = coeff d1 (aeval y Q) := by
  rw [aeval_def, eval₂_coeff_substTruncatedGenericPoint, aeval_def]
  have hm : (map (algebraMap A A) : MvPolynomial (Fin e) A →+* _) =
      algebraMap (MvPolynomial (Fin e) A) (MvPolynomial (Fin e) A) := by
    refine RingHom.ext fun p => ?_
    rw [Algebra.algebraMap_self, map_id]
    rfl
  rw [hm]
  exact coeff_eval₂_congr_of_isLowerSet N hN _ _ _ (fun l a ha => by rw [coeff_truncatedPolynomial N _ l a ha]) Q d1 hd1

end TateHensel
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
