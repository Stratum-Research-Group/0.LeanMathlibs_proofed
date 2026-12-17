import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.GradedCoaction
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.HomogeneousDenominators
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.GradedNormalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension MvPolynomial DirectSum
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization (RationalFunctionField laurentMonomial laurentMonomial_ne_zero algebraMap_monomial constDegree degreeToExp expToDegree_degreeToExp expToDegree)
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j)

attribute [local instance] MvPolynomial.algebraMvPolynomial

omit [Field K] in
theorem exists_map_eq_of_coeff_mem_range {K : Type u} [Field K] (A : Type u) [CommRing A] [Algebra A K]
    (p : MvPolynomial (Fin j) K) (h : ∀ m, p.coeff m ∈ Set.range (algebraMap A K)) :
    ∃ q : MvPolynomial (Fin j) A, MvPolynomial.map (algebraMap A K) q = p := by
  have : p ∈ Set.range (MvPolynomial.map (σ := Fin j) (algebraMap A K)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, _, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    exact h m
  exact this

theorem isIntegral_coe_apply_of_isIntegral {A : Subalgebra k K} (hA : G.IsHomogeneous A) (r : GradedDirectSum G) (hx : IsIntegral A (coeRingHom G r))
    (l : Fin j → ℤ) : IsIntegral A ((r l : G.pc l) : K) := by
  classical
  have hle : (⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A) ≤ ⨆ l, G.pc l := iSup_mono fun l => inf_le_left
  have hAS : ∀ {z : K}, z ∈ A → ∃ r : GradedDirectSum G, coeRingHom G r = z := fun hz =>
    exists_coeRingHom_eq_of_mem_iSup G (hle (hA (show _ ∈ Subalgebra.toSubmodule A from hz)))
  obtain ⟨f, hfm, hf0⟩ := hx
  set n := f.natDegree with hn
  choose rc hrc using fun i => hAS (f.coeff i).2
  have eK : coeRingHom G r ^ n + ∑ i ∈ Finset.range n, ((f.coeff i : A) : K) * coeRingHom G r ^ i = 0 := by
    have e0 := hf0
    rw [hfm.as_sum, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum] at e0
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow] at e0
    exact e0
  have eR : r ^ n + ∑ i ∈ Finset.range n, rc i * r ^ i = 0 := by
    apply coeRingHom_injective G
    simp only [map_add, map_sum, map_mul, map_pow, map_zero, hrc]
    exact eK
  set α := coaction G r with hα
  have eL : α ^ n + ∑ i ∈ Finset.range n, coaction G (rc i) * α ^ i = 0 := by
    have := congrArg (coaction G) eR
    simpa only [map_add, map_sum, map_mul, map_pow, map_zero] using this
  set M : ℕ := negDegreeBound G r + ∑ i ∈ Finset.range n, negDegreeBound G (rc i) with hM
  have bM : ∀ r : GradedDirectSum G, negDegreeBound G r ≤ M → ∀ l ∈ r.support, ∀ i, -(M : ℤ) ≤ l i := by
    intro r hr l hl i
    have := neg_negDegreeBound_le G r hl i
    have h2 : (negDegreeBound G r : ℤ) ≤ M := by exact_mod_cast hr
    omega
  obtain ⟨pa, hpa1, hpa2⟩ := exists_mvPolynomial_coaction_eq G r M (bM r (by omega))
  have hcM : ∀ i ∈ Finset.range n, negDegreeBound G (rc i) ≤ M := by
    intro i hi
    have := Finset.single_le_sum (f := fun i => negDegreeBound G (rc i)) (fun _ _ => Nat.zero_le _) hi
    omega
  choose! pcf hpcf using fun i (hi : i ∈ Finset.range n) => exists_mvPolynomial_coaction_eq G (rc i) M (bM (rc i) (hcM i hi))
  set T : RationalFunctionField K j := laurentMonomial (constDegree M) with hT
  have hMv : ∀ i, 0 ≤ (constDegree M : Fin j → ℤ) i := fun i => by simp [constDegree]
  set Tp : MvPolynomial (Fin j) K := MvPolynomial.monomial (degreeToExp (constDegree M)) 1 with hTp
  have hTpL : algebraMap (MvPolynomial (Fin j) K) (RationalFunctionField K j) Tp = T := by
    rw [hTp, algebraMap_monomial, expToDegree_degreeToExp hMv, map_one, map_one, one_mul]
  set Y : RationalFunctionField K j := T * α with hY
  have eY : Y ^ n + ∑ i ∈ Finset.range n, T ^ (n - i) * coaction G (rc i) * Y ^ i = 0 := by
    have e2 : Y ^ n + ∑ i ∈ Finset.range n, T ^ (n - i) * coaction G (rc i) * Y ^ i =
        T ^ n * (α ^ n + ∑ i ∈ Finset.range n, coaction G (rc i) * α ^ i) := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      · rw [hY, mul_pow]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ n := le_of_lt (Finset.mem_range.1 hi)
        rw [hY, mul_pow]
        calc T ^ (n - i) * coaction G (rc i) * (T ^ i * α ^ i)
            = (T ^ (n - i) * T ^ i) * (coaction G (rc i) * α ^ i) := by ring
          _ = T ^ n * (coaction G (rc i) * α ^ i) := by rw [← pow_add, Nat.sub_add_cancel hi']
    rw [e2, eL, mul_zero]
  have hcA : ∀ i ∈ Finset.range n, ∀ m, (pcf i).coeff m ∈ Set.range (algebraMap A K) := by
    intro i hi m
    rw [(hpcf i hi).2 m]
    exact ⟨⟨_, coe_apply_mem_of_isHomogeneous G hA (rc i) (by rw [hrc]; exact (f.coeff i).2) _⟩, rfl⟩
  choose! qc hqc using fun i (hi : i ∈ Finset.range n) => exists_map_eq_of_coeff_mem_range A (pcf i) (hcA i hi)
  set TpA : MvPolynomial (Fin j) A := MvPolynomial.monomial (degreeToExp (constDegree M)) 1 with hTpA
  have hTpA' : MvPolynomial.map (algebraMap A K) TpA = Tp := by
    rw [hTpA, MvPolynomial.map_monomial, map_one]
  set Fa : Polynomial (MvPolynomial (Fin j) A) := Polynomial.X ^ n +
    ∑ i ∈ Finset.range n, Polynomial.C (TpA ^ (n - i - 1) * qc i) * Polynomial.X ^ i with hFa
  have hFam : Fa.Monic := by
    refine Polynomial.monic_X_pow_add ?_
    rw [Finset.sum_range (fun i => Polynomial.C (TpA ^ (n - i - 1) * qc i) * Polynomial.X ^ i)]
    exact Polynomial.degree_sum_fin_lt _
  have hgc : ∀ i ∈ Finset.range n, (algebraMap (MvPolynomial (Fin j) K) (RationalFunctionField K j)).comp
      (algebraMap (MvPolynomial (Fin j) A) (MvPolynomial (Fin j) K)) (TpA ^ (n - i - 1) * qc i) =
      T ^ (n - i) * coaction G (rc i) := by
    intro i hi
    have hi' : i < n := Finset.mem_range.1 hi
    rw [RingHom.comp_apply, MvPolynomial.algebraMap_def, map_mul, map_pow, hTpA', hqc i hi, map_mul, map_pow,
      hTpL, (hpcf i hi).1, ← mul_assoc, ← pow_succ, Nat.sub_one_add_one (by omega)]
  have heval : Polynomial.eval₂ ((algebraMap (MvPolynomial (Fin j) K) (RationalFunctionField K j)).comp
      (algebraMap (MvPolynomial (Fin j) A) (MvPolynomial (Fin j) K))) Y Fa = 0 := by
    rw [hFa, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    rw [← eY]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [hgc i hi]
  have hpint : IsIntegral (MvPolynomial (Fin j) A) pa := by
    refine ⟨Fa, hFam, ?_⟩
    apply IsFractionRing.injective (MvPolynomial (Fin j) K) (RationalFunctionField K j)
    rw [Polynomial.hom_eval₂, map_zero, hpa1]
    exact heval
  have hcoefI := MvPolynomial.isIntegral_iff_isIntegral_coeff.1 hpint
  by_cases hl : l ∈ r.support
  · have hlM : ∀ i, 0 ≤ (l + (constDegree M : Fin j → ℤ)) i := fun i => by
      have := bM r (by omega) l hl i; simp only [Pi.add_apply, constDegree]; omega
    have h1 := hcoefI (degreeToExp (l + constDegree M))
    rw [hpa2, expToDegree_degreeToExp hlM, add_sub_cancel_right] at h1
    exact h1
  · rw [DFinsupp.notMem_support_iff.1 hl]
    exact isIntegral_zero

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.GradedNormalization
