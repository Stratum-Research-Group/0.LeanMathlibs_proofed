import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.LinearDisjointnessBaseExtension
open scoped TensorProduct IntermediateField

universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LinearDisjointness

section
variable {k : Type*} [Field k]

theorem separable_iff_linearlyDisjoint_of_finite (p : ℕ) {B : Type*} [Field B] [Algebra k B]
    (hLinearIndependentPow : ∀ (r : ℕ) (b : Fin r → B), LinearIndependent k b → LinearIndependent k fun i => b i ^ p)
    (N : ℕ) {r : ℕ} (b : Fin r → B) (hb : LinearIndependent k b) :
    LinearIndependent k fun i => b i ^ p ^ N := by
  induction N with
  | zero => simpa using hb
  | succ N ih =>
    have := hLinearIndependentPow r _ ih
    simpa [pow_succ, pow_mul] using this

theorem separable_iff_linearlyDisjoint_tower (p : ℕ) {B : Type*} [Field B] [Algebra k B]
    (hLinearIndependentPow : ∀ (r : ℕ) (b : Fin r → B), LinearIndependent k b → LinearIndependent k fun i => b i ^ p)
    (N : ℕ) {ι : Type*} [Fintype ι] (b : ι → B) (hb : LinearIndependent k b) :
    LinearIndependent k fun i => b i ^ p ^ N := by
  let e := Fintype.equivFin ι
  have h1 := separable_iff_linearlyDisjoint_of_finite p hLinearIndependentPow N (b ∘ e.symm) (hb.comp _ e.symm.injective)
  have h2 := h1.comp e e.injective
  convert h2 using 1
  funext i
  simp

end

section
variable {k : Type*} {Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]

theorem linearlyDisjoint_of_separable (p : ℕ) [Fact p.Prime] [CharP k p] [IsAlgClosed Ω] (A B : IntermediateField k Ω)
    (m : ℕ) (y : Fin m → Ω) (hyA : ∀ i, y i ∈ A) (hyB : AlgebraicIndependent B y)
    (halg : ∀ a ∈ A, IsAlgebraic (IntermediateField.adjoin k (Set.range y)) a)
    (hsep : ∀ a ∈ A, IsSeparable k a → a ∈ (⊥ : IntermediateField k Ω))
    (hLinearIndependentPow : ∀ (r : ℕ) (b : Fin r → B), LinearIndependent k b → LinearIndependent k fun i => b i ^ p) :
    A.LinearDisjoint B := by
  have : ExpChar k p := ExpChar.prime Fact.out
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : ExpChar Ω p := ExpChar.prime Fact.out
  set Y := IntermediateField.adjoin k (Set.range y)
  have : ExpChar Y p := expChar_of_injective_algebraMap (algebraMap k Y).injective p
  let separablePart : IntermediateField k Ω := A ⊓ (separableClosure Y Ω).restrictScalars k
  have memA0 : ∀ x, x ∈ separablePart ↔ x ∈ A ∧ IsSeparable Y x := fun x => by
    show x ∈ A ∧ x ∈ (separableClosure Y Ω).restrictScalars k ↔ _
    rw [IntermediateField.mem_restrictScalars, mem_separableClosure_iff]
  have hyA0 : ∀ i, y i ∈ separablePart := fun i => (memA0 _).mpr ⟨hyA i,
    isSeparable_algebraMap (F := Y) (⟨y i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ : Y)⟩
  have H0 : separablePart.LinearDisjoint B := linearlyDisjoint_base_extension p separablePart B y hyA0 hyB
    (fun a ha => ((memA0 a).mp ha).2) (fun a ha => hsep a ((memA0 a).mp ha).1)
  let b := Module.Basis.ofVectorSpace k B
  apply IntermediateField.LinearDisjoint.of_basis_right b
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hpow : ∀ j, ∃ n : ℕ, IsSeparable Y ((g j : Ω) ^ p ^ n) := fun j =>
    isSeparable_pow p (k := Y) (x := (g j : Ω)) (mem_algebraicClosure_iff.mpr (halg _ (g j).2))
  choose n hn using hpow
  set N := s.sup n
  have hN : ∀ j ∈ s, (g j : Ω) ^ p ^ N ∈ separablePart := by
    intro j hj
    refine (memA0 _).mpr ⟨pow_mem (g j).2 _, ?_⟩
    have e : (g j : Ω) ^ p ^ N = ((g j : Ω) ^ p ^ n j) ^ p ^ (N - n j) := by
      rw [← pow_mul, ← pow_add, Nat.add_sub_of_le (Finset.le_sup hj)]
    rw [e, ← mem_separableClosure_iff]
    exact pow_mem (mem_separableClosure_iff.mpr (hn j)) _
  have hli := H0.linearIndependent_right (b := fun j : s => (b j) ^ p ^ N)
    (separable_iff_linearlyDisjoint_tower p hLinearIndependentPow N (fun j : s => b j) (b.linearIndependent.comp _ Subtype.val_injective))
  rw [linearIndependent_iff'] at hli
  have hg' : ∑ j ∈ s, (g j : Ω) * (b j : Ω) = 0 := by
    simpa [Algebra.smul_def] using hg
  have hsum : ∑ x : s, ((g x : Ω) ^ p ^ N) * ((b x : Ω) ^ p ^ N) = 0 := by
    rw [Finset.sum_coe_sort s (fun j => ((g j : Ω) ^ p ^ N) * ((b j : Ω) ^ p ^ N))]
    simp_rw [← mul_pow]
    rw [← sum_pow_char_pow, hg', zero_pow (pow_pos (Fact.out : p.Prime).pos N).ne']
  have key := hli Finset.univ (fun j => ⟨(g j : Ω) ^ p ^ N, hN j j.2⟩)
    (by simpa [Algebra.smul_def] using hsum) ⟨i, hi⟩ (Finset.mem_univ _)
  have h1 : (g i : Ω) ^ p ^ N = 0 := congrArg Subtype.val key
  exact Subtype.ext (pow_eq_zero_iff (pow_pos (Fact.out : p.Prime).pos N).ne' |>.mp h1)

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LinearDisjointness
