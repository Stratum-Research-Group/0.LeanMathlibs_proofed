import Desingularization.SemistableReduction.AdditivePolynomials.PowerNormBound
open Finset Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames IntermediateField

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.AnisotropicSystemDescent

lemma basisMonomial_map {p : ℕ} {K L : Type u} [Field K] [Field L] (f : K →+* L) {σ : Type} [Fintype σ]
    (w : σ → K) (Q : σ → Fin p) : basisMonomial (fun s => f (w s)) Q = f (basisMonomial w Q) := by
  simp [basisMonomial, map_prod, map_pow]

noncomputable def pBasisCoeffOfFintype {p : ℕ} {K : Type u} [Field K] {σ : Type} [Fintype σ] [DecidableEq σ]
    {w : σ → K} (hw : IsPBasis p w) (x : K) : (σ → Fin p) → K := (hw x).exists.choose

lemma eq_sum_basisMonomial_mul_pBasisCoeff {p : ℕ} {K : Type u} [Field K] {σ : Type} [Fintype σ] [DecidableEq σ]
    {w : σ → K} (hw : IsPBasis p w) (x : K) : x = ∑ K', basisMonomial w K' * pBasisCoeffOfFintype hw x K' ^ p :=
  (hw x).exists.choose_spec

lemma eq_zero_of_sum_basisMonomial_mul_pow_eq_zero {p : ℕ} [NeZero p] {K : Type u} [Field K] {σ : Type} [Fintype σ] [DecidableEq σ]
    {w : σ → K} (hw : IsPBasis p w) (a : (σ → Fin p) → K) (h : ∑ Q, basisMonomial w Q * a Q ^ p = 0) :
    a = 0 := by
  obtain ⟨c, -, hc⟩ := hw 0
  have h1 : a = c := hc a h.symm
  have h2 : (0 : (σ → Fin p) → K) = c := hc 0 (by simp [zero_pow (NeZero.ne p)])
  rw [h1, ← h2]

section
variable {p : ℕ} [Fact p.Prime] {K L : Type u} [Field K] [Field L] [Algebra K L] [CharP K p]
  {σ : Type} [Fintype σ] [DecidableEq σ] {w : σ → K}

lemma eq_zero_of_sum_eq_zero_of_mem_adjoin_simple (hw : IsPBasis p w) (θ : L) (hθ : IsSeparable K θ) (c : (σ → Fin p) → L)
    (hc : ∀ Q, c Q ∈ K⟮θ⟯) (h0 : ∑ Q, basisMonomial (fun s => algebraMap K L (w s)) Q * c Q ^ p = 0) :
    c = 0 := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hint : IsIntegral K θ := hθ.isIntegral
  let pb := adjoin.powerBasis hint
  let β : (σ → Fin p) → Fin pb.dim → K := fun Q i => pb.basis.repr ⟨c Q, hc Q⟩ i
  have hrep : ∀ Q, c Q = ∑ i, algebraMap K L (β Q i) * θ ^ (i : ℕ) := by
    intro Q
    have h2 := congrArg (fun x : K⟮θ⟯ => (x : L)) (pb.basis.sum_repr ⟨c Q, hc Q⟩)
    simp only at h2
    rw [← h2]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, PowerBasis.basis_eq_pow]
    simp [pb, β]
  have hsum : ∑ i : Fin pb.dim, (∑ Q, basisMonomial w Q * β Q i ^ p) • (θ ^ p) ^ (i : ℕ) = 0 := by
    rw [← h0]
    simp_rw [hrep, sum_pow_char, mul_sum, Algebra.smul_def, map_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun Q _ => sum_congr rfl fun i _ => ?_
    rw [basisMonomial_map]
    simp only [map_mul, map_pow, mul_pow, ← pow_mul]
    ring
  have hdeg : (minpoly K (θ ^ p)).natDegree = pb.dim := by
    rw [← adjoin.finrank (hint.pow p),
      ← adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable K L hθ p, adjoin.finrank hint]
    rfl
  have hLI : LinearIndependent K fun i : Fin pb.dim => (θ ^ p) ^ (i : ℕ) := by
    have := linearIndependent_pow (K := K) (θ ^ p)
    rw [hdeg] at this
    exact this
  have hz := Fintype.linearIndependent_iff.mp hLI _ hsum
  have hβ : ∀ Q i, β Q i = 0 := fun Q i => congrFun (eq_zero_of_sum_basisMonomial_mul_pow_eq_zero hw (fun Q => β Q i) (hz i)) Q
  funext Q
  rw [hrep Q]
  simp [hβ]

lemma exists_eq_sum_basisMonomial_of_isSeparable (hw : IsPBasis p w) (x : L) (hx : IsSeparable K x) :
    ∃ a : (σ → Fin p) → L, x = ∑ Q, basisMonomial (fun s => algebraMap K L (w s)) Q * a Q ^ p := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hmem : x ∈ K⟮x ^ p⟯ := by
    rw [← adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable K L hx p]
    exact mem_adjoin_simple_self K x
  have hmem' : x ∈ (K⟮x ^ p⟯).toSubalgebra := hmem
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic (hx.isIntegral.pow p).isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hmem'
  obtain ⟨f, hf⟩ := hmem'
  change Polynomial.aeval (x ^ p) f = x at hf
  rw [Polynomial.aeval_eq_sum_range] at hf
  refine ⟨fun Q => ∑ i ∈ range (f.natDegree + 1), algebraMap K L (pBasisCoeffOfFintype hw (f.coeff i) Q) * x ^ i, ?_⟩
  conv_lhs => rw [← hf]
  simp_rw [sum_pow_char, mul_sum, mul_pow, ← map_pow]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs => rw [eq_sum_basisMonomial_mul_pBasisCoeff hw (f.coeff i)]
  rw [Algebra.smul_def, map_sum, sum_mul]
  refine sum_congr rfl fun Q _ => ?_
  rw [basisMonomial_map]
  simp only [map_mul, map_pow, ← pow_mul]
  ring

lemma exists_isSeparable_forall_mem_adjoin_simple [Algebra.IsSeparable K L] {ι : Type} [Finite ι] (c : ι → L) :
    ∃ θ : L, IsSeparable K θ ∧ ∀ i, c i ∈ K⟮θ⟯ := by
  let L₀ := adjoin K (Set.range c)
  have : FiniteDimensional K L₀ :=
    finiteDimensional_adjoin fun x _ => (Algebra.IsSeparable.isSeparable K x).isIntegral
  have : Algebra.IsSeparable K L₀ := Algebra.isSeparable_tower_bot_of_isSeparable K L₀ L
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K L₀
  have h1 : K⟮(α : L)⟯ = L₀ := by rw [← lift_adjoin_simple, hα, lift_top]
  refine ⟨α, Algebra.IsSeparable.isSeparable K _, fun i => ?_⟩
  rw [h1]
  exact subset_adjoin _ _ ⟨i, rfl⟩

lemma isPBasis_algebraMap_of_isSeparable [Algebra.IsSeparable K L] (hw : IsPBasis p w) :
    IsPBasis p (fun s => algebraMap K L (w s)) := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  intro x
  obtain ⟨a, ha⟩ := exists_eq_sum_basisMonomial_of_isSeparable hw x (Algebra.IsSeparable.isSeparable K x)
  refine ⟨a, ha, fun b hb => ?_⟩
  have hb' : x = ∑ Q, basisMonomial (fun s => algebraMap K L (w s)) Q * b Q ^ p := hb
  obtain ⟨θ, hθ, hc⟩ := exists_isSeparable_forall_mem_adjoin_simple (K := K) (fun Q => b Q - a Q)
  have h0 : ∑ Q, basisMonomial (fun s => algebraMap K L (w s)) Q * (b Q - a Q) ^ p = 0 := by
    simp_rw [sub_pow_char, mul_sub, sum_sub_distrib]
    rw [← hb', ← ha, sub_self]
  have := eq_zero_of_sum_eq_zero_of_mem_adjoin_simple hw θ hθ _ hc h0
  funext Q
  exact sub_eq_zero.mp (congrFun this Q)
end

end Desingularization.SemistableReduction.AdditivePolynomials.AnisotropicSystemDescent
