import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.LaurentMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ProductAffineSpaceNormality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.UnitFace
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart MvPolynomial
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem algebraMap_mem_polynomialChart (A : Subalgebra k K) {l : ℕ} (v : Fin l → K') (a : A) :
    algebraMap K K' (a : K) ∈ polynomialChart A v := Algebra.subset_adjoin (Or.inl ⟨a, a.2, rfl⟩)

theorem var_mem_polynomialChart (A : Subalgebra k K) {l : ℕ} (v : Fin l → K') (j : Fin l) : v j ∈ polynomialChart A v :=
  Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)

variable (A : Subalgebra k K) {l : ℕ} {v : Fin l → K'} (hind : AlgebraicIndependent K v)

theorem mvPolynomialEquivPolynomialChart_apply (P : MvPolynomial (Fin l) A) :
    ((mvPolynomialEquivPolynomialChart A hind P : polynomialChart A v) : K') = P.eval₂ (CubeVariety.inclusionToExtension (K' := K') A) v := rfl

theorem mvPolynomialEquivPolynomialChart_symm_C (a : A) :
    (mvPolynomialEquivPolynomialChart A hind).symm ⟨algebraMap K K' (a : K), algebraMap_mem_polynomialChart A v a⟩ = C a := by
  apply (mvPolynomialEquivPolynomialChart A hind).injective
  rw [RingEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [mvPolynomialEquivPolynomialChart_apply, eval₂_C]; rfl

theorem polynomialChart_coe_eq_sum_coeff (x : polynomialChart A v) :
    (x : K') = ∑ s ∈ ((mvPolynomialEquivPolynomialChart A hind).symm x).support,
      algebraMap K K' ((coeff s ((mvPolynomialEquivPolynomialChart A hind).symm x) : A) : K) * ∏ j, v j ^ s j := by
  conv_lhs => rw [← (mvPolynomialEquivPolynomialChart A hind).apply_symm_apply x]
  rw [mvPolynomialEquivPolynomialChart_apply, eval₂_eq']; rfl

end

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L] {j : ℕ}

theorem prod_mem_piece (G : TorusGrading k L j) {ι : Type*} (s : Finset ι) (f : ι → L) (e : ι → (Fin j → ℤ))
    (h : ∀ i ∈ s, f i ∈ G.pc (e i)) : (∏ i ∈ s, f i) ∈ G.pc (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using G.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact G.mul _ _ _ _ (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem pow_mem_piece (G : TorusGrading k L j) {x : L} {d : Fin j → ℤ} (hx : x ∈ G.pc d) (n : ℕ) :
    x ^ n ∈ G.pc (n • d) := by
  induction n with
  | zero => simpa using G.one
  | succ n ih => rw [pow_succ, succ_nsmul]; exact G.mul _ _ _ _ ih hx

theorem zpow_mem_piece (G : TorusGrading k L j) {x : L} {d : Fin j → ℤ} (hx : x ∈ G.pc d) (n : ℤ) :
    x ^ n ∈ G.pc (n • d) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, natCast_zsmul]; exact pow_mem_piece G hx m
  · rw [zpow_neg, zpow_natCast, neg_smul, natCast_zsmul]; exact G.inv _ _ (pow_mem_piece G hx m)

theorem eq_zero_of_mem_piece_of_sum_eq_zero (hG : GradingProperties k) [FaithfulSMul k L] (G : TorusGrading k L j) (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → L)
    (hc : ∀ e, c e ∈ G.pc e) (h0 : ∑ e ∈ s, c e = 0) : ∀ e ∈ s, c e = 0 := by
  intro e he
  have h := hG.comp (A := ⊥) (S := ∅) s c (CubeBlowupPolynomialChart.isHomogeneous_bot G) (by simp) hc (by rw [h0]; exact zero_mem _) e he
  simpa [spanIn] using h
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] [FaithfulSMul k K']
variable (A : Subalgebra k K) {l : ℕ} {v : Fin l → K'} (hind : AlgebraicIndependent K v)

theorem prod_var_pow_mem_piece (G : TorusGrading k K' l) (hv : ∀ i, v i ∈ G.pc (Pi.single i 1)) (s : Fin l →₀ ℕ) :
    (∏ j, v j ^ s j) ∈ G.pc (fun j => (s j : ℤ)) := by
  have h := prod_mem_piece G Finset.univ (fun j => v j ^ s j) (fun j => s j • (Pi.single j 1 : Fin l → ℤ))
    (fun i _ => pow_mem_piece G (hv i) (s i))
  convert h using 2
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

theorem coeff_symm_eq_zero_of_mem_piece (hG : GradingProperties k) (G : TorusGrading k K' l) (hK : ∀ f : K, algebraMap K K' f ∈ G.pc 0)
    (hv : ∀ i, v i ∈ G.pc (Pi.single i 1)) (x : polynomialChart A v) {d : Fin l → ℤ} (hx : (x : K') ∈ G.pc d)
    (s : Fin l →₀ ℕ) (hs : (fun j => (s j : ℤ)) ≠ d) : coeff s ((mvPolynomialEquivPolynomialChart A hind).symm x) = 0 := by
  classical
  set P := (mvPolynomialEquivPolynomialChart A hind).symm x with hP
  let deg : (Fin l →₀ ℕ) → (Fin l → ℤ) := fun s j => (s j : ℤ)
  have hdeg : Function.Injective deg := by
    intro a b h; ext j
    have h2 : ((a j : ℕ) : ℤ) = b j := congrFun h j
    exact_mod_cast h2
  let t : (Fin l →₀ ℕ) → K' := fun s => algebraMap K K' ((coeff s P : A) : K) * ∏ j, v j ^ s j
  have ht : ∀ s, t s ∈ G.pc (deg s) := fun s => by
    have := G.mul _ _ _ _ (hK ((coeff s P : A) : K)) (prod_var_pow_mem_piece G hv s)
    rwa [zero_add] at this
  let D := insert d (P.support.image deg)
  let c : (Fin l → ℤ) → K' := fun e => (∑ s ∈ P.support with deg s = e, t s) - (if e = d then (x : K') else 0)
  have hc : ∀ e, c e ∈ G.pc e := by
    intro e
    refine sub_mem (sum_mem fun s hs => ?_) ?_
    · have := (Finset.mem_filter.1 hs).2; rw [← this]; exact ht s
    · split_ifs with h
      · rw [h]; exact hx
      · exact zero_mem _
  have hsum : ∑ e ∈ D, c e = 0 := by
    simp only [c, Finset.sum_sub_distrib]
    rw [Finset.sum_fiberwise_of_maps_to (fun s hs => Finset.mem_insert_of_mem (Finset.mem_image_of_mem deg hs)),
      Finset.sum_ite_eq' D d, if_pos (Finset.mem_insert_self _ _)]
    rw [polynomialChart_coe_eq_sum_coeff A hind x]; exact sub_self _
  by_cases hsP : s ∈ P.support
  · have h0 := eq_zero_of_mem_piece_of_sum_eq_zero hG G D c hc hsum (deg s) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem deg hsP))
    have hfil : (P.support.filter fun s' => deg s' = deg s) = {s} := by
      ext s'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨-, h⟩; exact hdeg h
      · rintro rfl; exact ⟨hsP, rfl⟩
    have hs' : deg s ≠ d := hs
    simp only [c, hfil, Finset.sum_singleton, if_neg hs', sub_zero] at h0
    have hv0 : (∏ j, v j ^ s j) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hind.ne_zero j)
    have h1 : algebraMap K K' ((coeff s P : A) : K) = 0 := (mul_eq_zero.1 h0).resolve_right hv0
    rw [map_eq_zero_iff _ (algebraMap K K').injective] at h1
    exact Subtype.ext h1
  · exact notMem_support_iff.1 hsP

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime
