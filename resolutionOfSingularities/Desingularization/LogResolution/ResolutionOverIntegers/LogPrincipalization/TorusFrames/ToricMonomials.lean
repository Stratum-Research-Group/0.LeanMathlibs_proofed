import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.ToroidalZariskiCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentMonomialEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.NonnegOrthant
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.ToricMonomial

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.NonnegOrthant

theorem isToric_nonnegOrthant (r : ℕ) : IsToric (nonnegOrthant r) :=
  ⟨Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.nonnegOrthant_fg r, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.mem_nonnegOrthant_of_nsmul_mem r, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.closure_nonnegOrthant_eq_top r⟩

def basisVector {r : ℕ} (j : Fin r) : nonnegOrthant r := ⟨Pi.single j 1, fun i => by by_cases h : i = j <;> simp [h]⟩

theorem nonnegOrthant_eq_sum_basisVector {r : ℕ} (q : nonnegOrthant r) : q = ∑ j, (q.1 j).toNat • basisVector j := by
  apply Subtype.ext
  funext i
  simp only [AddSubmonoid.coe_finsetSum, AddSubmonoidClass.coe_nsmul, Finset.sum_apply, Pi.smul_apply, basisVector]
  rw [Finset.sum_eq_single i]
  · simp [Int.toNat_of_nonneg (q.2 i)]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

section
variable (Λ : Type*) [CommRing Λ] {r : ℕ} (c : ℕ)

noncomputable def constantsRingHom : Λ →+* ToricPolynomialRing Λ (nonnegOrthant r) c :=
  (MvPolynomial.C).comp AddMonoidAlgebra.singleZeroRingHom

theorem toricConst_eq_constantsRingHom (a : Λ) : toricConst Λ (nonnegOrthant r) c a = constantsRingHom Λ c a := rfl

theorem toricMonomial_add (a b : nonnegOrthant r) : toricMonomial Λ (nonnegOrthant r) c (a + b) = toricMonomial Λ (nonnegOrthant r) c a * toricMonomial Λ (nonnegOrthant r) c b := by
  simp only [toricMonomial]
  rw [← MvPolynomial.C_mul, AddMonoidAlgebra.single_mul_single, one_mul]

theorem toricMonomial_zero : toricMonomial Λ (nonnegOrthant r) c 0 = 1 := by
  simp only [toricMonomial]
  rw [← AddMonoidAlgebra.one_def, map_one]

theorem toricMonomial_nsmul (k : ℕ) (a : nonnegOrthant r) : toricMonomial Λ (nonnegOrthant r) c (k • a) = toricMonomial Λ (nonnegOrthant r) c a ^ k := by
  induction k with
  | zero => simp [toricMonomial_zero]
  | succ k ih => rw [succ_nsmul, toricMonomial_add, ih, pow_succ]

theorem toricMonomial_sum {ι : Type*} (s : Finset ι) (f : ι → nonnegOrthant r) :
    toricMonomial Λ (nonnegOrthant r) c (∑ i ∈ s, f i) = ∏ i ∈ s, toricMonomial Λ (nonnegOrthant r) c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toricMonomial_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, toricMonomial_add, ih]

theorem toricMonomial_eq_prod_basisVector_pow (q : nonnegOrthant r) :
    toricMonomial Λ (nonnegOrthant r) c q = ∏ j, toricMonomial Λ (nonnegOrthant r) c (basisVector j) ^ (q.1 j).toNat := by
  conv_lhs => rw [nonnegOrthant_eq_sum_basisVector q]
  rw [toricMonomial_sum]
  simp only [toricMonomial_nsmul]

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.ToricMonomial
