import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FreeQuotientByMonicPowers
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.DeterminantNormBounds
open MvPolynomial
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.BoundedSolutions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

theorem exists_pow_add_eval_eq_zero {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {e q : ℕ} (hq : 0 < q)
    (P : Fin e → MvPolynomial (Fin e) Ω) (hP : ∀ i, (P i).totalDegree < q) :
    ∃ x : Fin e → Ω, ∀ i, x i ^ q + eval x (P i) = 0 := by
  classical
  set f : Fin e → MvPolynomial (Fin e) Ω := fun i => X i ^ q + P i with hfdef
  have hf : ∀ i, TriangularBasis.HasLeadingMonomial (Finsupp.single i q) (f i) := by
    intro i d hd
    rw [Finsupp.degree_single] at hd
    have hm : (X i : MvPolynomial (Fin e) Ω) ^ q = monomial (Finsupp.single i q) 1 := X_pow_eq_monomial
    have : (f i - monomial (Finsupp.single i q) (1 : Ω)) = P i := by rw [hfdef]; simp only; rw [hm]; ring
    rw [this]
    by_contra hc
    have h1 := le_totalDegree (mem_support_iff.mpr hc)
    have h2 : (d.sum fun _ e => e) = d.degree := by
      rw [Finsupp.degree_apply]; rfl
    have := hP i
    omega
  have hl := TriangularBasis.hasLeadingMonomial_triangularBasis q f hf
  let B : Module.Basis (Fin e →₀ ℕ) Ω (MvPolynomial (Fin e) Ω) :=
    Module.Basis.mk (TriangularBasis.linearIndependent_of_hasLeadingMonomial _ hl) (TriangularBasis.top_le_span_of_hasLeadingMonomial _ hl)
  have hB : ∀ K, B K = TriangularBasis.triangularBasis q f K := fun K => by simp [B]
  have h1 : (1 : MvPolynomial (Fin e) Ω) ∉ Ideal.span (Set.range f) := by
    intro h
    have := TriangularBasis.triangularBasis_repr_boxExponent_eq_zero_of_mem_span q f hq B hB h (fun _ => ⟨0, hq⟩)
    have h0 : TriangularBasis.boxExponent q (fun _ : Fin e => (⟨0, hq⟩ : Fin q)) = 0 := by
      ext i; simp [TriangularBasis.boxExponent_apply]
    have hb0 : TriangularBasis.triangularBasis q f 0 = 1 := by simp [TriangularBasis.triangularBasis]
    rw [h0, ← hb0, ← hB, Module.Basis.repr_self, Finsupp.single_eq_same] at this
    exact one_ne_zero this
  obtain ⟨J, hJ, hSpanLe⟩ := Ideal.exists_le_maximal _ ((Ideal.ne_top_iff_one _).2 h1)
  obtain ⟨x, hx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal Ω hJ
  refine ⟨x, fun i => ?_⟩
  have hm : f i ∈ J := hSpanLe (Ideal.subset_span ⟨i, rfl⟩)
  rw [hx, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hm
  simpa [f] using hm

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem norm_inv_apply_le_one {e : ℕ} (A : Matrix (Fin e) (Fin e) Ω) (hA : ∀ i j, ‖A i j‖ ≤ 1) (hd : ‖A.det‖ = 1)
    (i j : Fin e) : ‖A⁻¹ i j‖ ≤ 1 := by
  classical
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, hd, inv_one,
    one_mul, Matrix.adjugate_apply]
  have h := JacobianBound.nnnorm_det_le_pow_card (A.updateRow j (Pi.single i 1)) 1 (fun a b => by
    rw [Matrix.updateRow_apply]
    split_ifs
    · by_cases hb : b = i
      · subst hb; simp
      · simp [hb]
    · have := hA a b
      exact_mod_cast this)
  rw [one_pow] at h
  exact_mod_cast h

theorem norm_sum_mul_le {e : ℕ} (b y : Fin e → Ω) (c : ℝ) (hc : 0 ≤ c) (hb : ∀ l, ‖b l‖ ≤ 1) (hy : ∀ l, ‖y l‖ ≤ c) :
    ‖∑ l, b l * y l‖ ≤ c :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc fun l _ => by
    rw [norm_mul]
    calc ‖b l‖ * ‖y l‖ ≤ 1 * c := mul_le_mul (hb l) (hy l) (norm_nonneg _) zero_le_one
      _ = c := one_mul c

theorem mulVec_sum_pow_pow_eq {e D p : ℕ} (α : Fin e → Fin e → ℕ → Ω) (β : Fin e → Ω) (B : Matrix (Fin e) (Fin e) Ω)
    (hBA : B * Matrix.of (fun l j => α l j D) = 1) (x : Fin e → Ω) (m : Fin e) :
    B.mulVec (fun l => ∑ j, ∑ i ∈ Finset.range (D + 1), α l j i * x j ^ p ^ i + β l) m =
      x m ^ p ^ D + (∑ j, ∑ i ∈ Finset.range D, (∑ l, B m l * α l j i) * x j ^ p ^ i + ∑ l, B m l * β l) := by
  classical
  have h1 : ∀ j, (∑ l, B m l * α l j D) = if m = j then 1 else 0 := by
    intro j
    have := congrFun (congrFun hBA m) j
    rw [Matrix.mul_apply] at this
    simpa [Matrix.one_apply] using this
  simp only [Matrix.mulVec, dotProduct, Finset.sum_range_succ, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  have h2 : ∑ x_1, ∑ i, B m x_1 * (α x_1 i D * x i ^ p ^ D) = x m ^ p ^ D := by
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, h1]
    simp
  rw [h2]
  have h3 : ∑ x_1, ∑ i, ∑ x_2 ∈ Finset.range D, B m x_1 * (α x_1 i x_2 * x i ^ p ^ x_2) =
      ∑ j, ∑ i ∈ Finset.range D, ∑ l, B m l * α l j i * x j ^ p ^ i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [mul_assoc]
  rw [h3]
  simp_rw [Finset.sum_mul]
  ring

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.BoundedSolutions
