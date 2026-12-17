import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.AdditivePolynomials.BasisComponent
import Desingularization.LogResolution.AdditivePolynomials.CoefficientFunctional
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.DiagonalLeadingTerm
open Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames

variable {M : ℕ} {κ R : Type u} [Field κ] [CommRing R] [Module κ R] {ι : Type*}

lemma repr_coeffPairing (φ : κ →+* R) (hs : ∀ (c : κ) (r : R), c • r = φ c * r) (B : Module.Basis ι κ R)
    (l : (Fin M →₀ ℕ) →₀ κ) (G : MvPolynomial (Fin M) R) (b : ι) :
    B.repr (coeffPairing φ l G) b = coeffFunctional l (basisComponent B b G) := by
  rw [coeffPairing, coeffFunctional, Finsupp.sum, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [← hs, map_smul, Finsupp.smul_apply, smul_eq_mul, coeff_basisComponent]

lemma coeffFunctional_add (l : (Fin M →₀ ℕ) →₀ κ) (G H : MvPolynomial (Fin M) κ) :
    coeffFunctional l (G + H) = coeffFunctional l G + coeffFunctional l H := by
  simp only [coeffFunctional, MvPolynomial.coeff_add_apply, mul_add]; exact Finsupp.sum_add

lemma coeffFunctional_sum_C_mul (l : (Fin M →₀ ℕ) →₀ κ) {m : ℕ} (e : Fin m → κ) (y : Fin m → MvPolynomial (Fin M) κ) :
    coeffFunctional l (∑ j, C (e j) * y j) = ∑ j, e j * coeffFunctional l (y j) := by
  simp only [coeffFunctional, Finsupp.sum, coeff_sum, coeff_C_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => ?_
  ring

lemma mem_restrictSupport_degree_le_of_mem_lowWeightMonomials {N w : ℕ} {G : MvPolynomial (Fin M) κ} (h : G ∈ restrictSupport κ (lowWeightMonomials (M := M) N w)) :
    G ∈ restrictSupport κ {s : Fin M →₀ ℕ | s.degree ≤ N} :=
  (restrictSupport_mono κ (fun s (hs : s ∈ lowWeightMonomials (M := M) N w) => hs.1)) h

lemma exists_triangular_coeffs_basisComponent_linearSubst {I : Ideal (MvPolynomial (Fin M) κ)} {Cb : Subalgebra κ (MvPolynomial (Fin M) κ)}
    (F : WeightEchelonBasis I Cb) (l : Fin F.m → (Fin M →₀ ℕ) →₀ κ)
    (hl1 : ∀ i, ∀ G ∈ I, G.totalDegree ≤ F.N → coeffFunctional (l i) G = 0)
    (hl2 : ∀ i j, coeffFunctional (l i) (F.y j) = if j = i then 1 else 0)
    (φ₁ φ₂ : κ →+* R) (hs : ∀ (c : κ) (r : R), c • r = φ₁ c * r) (B : Module.Basis ι κ R)
    {g : Matrix (Fin M) (Fin M) R} (hg : IsLowerTriangular g) (i : Fin F.m)
    (H2 : linearSubst g (map φ₂ (F.y i)) ∈ Submodule.span R (map φ₁ '' (Cb : Set (MvPolynomial (Fin M) κ))))
    (b : ι) : ∃ e : Fin F.m → κ, (∀ i', i < i' → e i' = 0) ∧ e i = B.repr (diagPowProd g (F.α i)) b ∧
      basisComponent B b (linearSubst g (map φ₂ (F.y i))) - ∑ i', C (e i') * F.y i' ∈ I ∧
      ∀ i', coeffFunctional (l i') (basisComponent B b (linearSubst g (map φ₂ (F.y i)))) = e i' := by
  classical
  set z := linearSubst g (map φ₂ (F.y i)) with hz
  set w := basisComponent B b z
  have hw : w ∈ Cb := basisComponent_mem_of_mem_span φ₁ hs B b (Subalgebra.toSubmodule Cb) H2
  set c := B.repr (diagPowProd g (F.α i)) b
  have hlead := weightLt_linearSubst_map_sub_leadingTerm φ₂ hg (F.deg i) (F.lead i)
  have hmono : map φ₁ (monomial (F.α i) (1 : κ)) = monomial (F.α i) 1 := by
    rw [map_monomial, φ₁.map_one]
  have hcz : basisComponent B b (z - C (diagPowProd g (F.α i)) * monomial (F.α i) 1) = w - c • monomial (F.α i) 1 := by
    rw [map_sub, ← hmono, basisComponent_C_mul_map φ₁ hs]
  set V := w - c • F.y i
  have hV : V ∈ restrictSupport κ (lowWeightMonomials (M := M) F.N (monomialWeight F.N (F.α i))) := by
    have : V = (w - c • monomial (F.α i) 1) - c • (F.y i - monomial (F.α i) 1) := by
      simp only [V, smul_sub]; ring
    rw [this, ← hcz]
    refine sub_mem ?_ (Submodule.smul_mem _ _ (weightLt_iff_mem_restrictSupport.mp (F.lead i)))
    rw [mem_restrictSupport_iff]
    exact fun γ hγ => (weightLt_iff_mem_restrictSupport.mp hlead) (support_basisComponent_subset B b _ (Finset.mem_coe.mp hγ))
  have hVC : V ∈ Cb := Cb.sub_mem hw (Cb.smul_mem (F.mem i) c)
  obtain ⟨c', hc'0, hc'I⟩ := F.span V hVC _ (weightLt_iff_mem_restrictSupport.mpr hV)
  set e : Fin F.m → κ := fun i' => c' i' + if i' = i then c else 0
  have hsum : ∑ i', C (e i') * F.y i' = ∑ i', C (c' i') * F.y i' + c • F.y i := by
    simp only [e, C_add, add_mul, Finset.sum_add_distrib, smul_eq_C_mul]
    congr 1
    simp only [apply_ite C, C_0, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hdiff : w - ∑ i', C (e i') * F.y i' = V - ∑ i', C (c' i') * F.y i' := by
    rw [hsum]; simp only [V]; ring
  have hI : w - ∑ i', C (e i') * F.y i' ∈ I := by rw [hdiff]; exact hc'I
  have hdeg : (w - ∑ i', C (e i') * F.y i').totalDegree ≤ F.N := by
    rw [hdiff]
    have h1 : V - ∑ i', C (c' i') * F.y i' ∈ restrictSupport κ {s : Fin M →₀ ℕ | s.degree ≤ F.N} := by
      refine sub_mem (mem_restrictSupport_degree_le_of_mem_lowWeightMonomials hV) (sum_mem fun j _ => ?_)
      rw [← smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (mem_restrictSupport_degree_le_of_mem_lowWeightMonomials (basis_mem_restrictSupport_of_monomialWeight_lt F (Nat.lt_succ_self _)))
    exact totalDegree_le_iff_forall_degree_le.mpr fun s hs => h1 (Finset.mem_coe.mpr hs)
  refine ⟨e, fun i' hi' => ?_, ?_, hI, fun i' => ?_⟩
  · simp only [e, hc'0 i' (F.mono hi').le, zero_add, if_neg (ne_of_gt hi')]
  · simp only [e, hc'0 i le_rfl, zero_add, if_true]
  · have : w = (w - ∑ i', C (e i') * F.y i') + ∑ i', C (e i') * F.y i' := by ring
    rw [this, coeffFunctional_add, hl1 i' _ hI hdeg, coeffFunctional_sum_C_mul, zero_add]
    simp only [hl2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

end Desingularization.LogResolution.AnalyticFrames.DiagonalLeadingTerm
