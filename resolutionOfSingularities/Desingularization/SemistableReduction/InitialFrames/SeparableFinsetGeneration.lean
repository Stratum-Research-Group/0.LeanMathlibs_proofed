import Desingularization.SemistableReduction.InitialFrames.MonomialFrobeniusSubalgebra
universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.EtaleGenerators
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis IntermediateField

variable {p : ℕ} {B K : Type u} [Field B] [Field K] [Algebra B K] {m : ℕ}

lemma exists_finset_mem_monomialFrobeniusSubalgebra_of_isSeparable [hp : Fact p.Prime] [CharP B p] (y : Fin m → K) (z : K)
    (hz : IsSeparable (IntermediateField.adjoin B (Set.range y)) z) :
    ∃ D : Finset K, (∀ d ∈ D, d ∈ Algebra.adjoin B (Set.range y)) ∧
      ∀ (R : Subalgebra B K) (hy : ∀ i, y i ∈ R), z ∈ R → (∀ d ∈ D, d⁻¹ ∈ R) →
        z ∈ monomialFrobeniusSubalgebra (p := p) y R hy := by
  classical
  set L := IntermediateField.adjoin B (Set.range y)
  have : CharP L p := charP_of_injective_algebraMap (algebraMap B L).injective p
  have : ExpChar L p := ExpChar.prime hp.out
  have h1 : L⟮z⟯ = L⟮z ^ p⟯ :=
    IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable L K hz p
  have hzm : z ∈ L⟮z ^ p⟯ := h1 ▸ IntermediateField.mem_adjoin_simple_self L z
  have hint : IsAlgebraic L (z ^ p) := (hz.isIntegral.pow p).isAlgebraic
  rw [← IntermediateField.mem_toSubalgebra,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint,
    Algebra.adjoin_singleton_eq_range_aeval] at hzm
  obtain ⟨q, hq⟩ := hzm
  have hc : ∀ i, ∃ a ∈ Algebra.adjoin B (Set.range y), ∃ b ∈ Algebra.adjoin B (Set.range y),
      ((q.coeff i : L) : K) = a / b := fun i =>
    IntermediateField.mem_adjoin_iff_div.mp (q.coeff i).2
  choose a ha b hb hab using hc
  refine ⟨(Finset.range (q.natDegree + 1)).image b, ?_, ?_⟩
  · intro d hd
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hd
    exact hb i
  · intro R hy hzR hD
    have hq' : z = ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i • (z ^ p) ^ i := by
      rw [← Polynomial.aeval_eq_sum_range]
      exact hq.symm
    rw [hq']
    refine Subalgebra.sum_mem _ fun i hi => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, hab i, div_eq_mul_inv]
    refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (adjoin_range_le_monomialFrobeniusSubalgebra y R hy (ha i))
      (inv_mem_monomialFrobeniusSubalgebra y R hy _ (hb i) (hD _ (Finset.mem_image_of_mem b hi)))) ?_
    exact Subalgebra.pow_mem _ (pow_char_mem_monomialFrobeniusSubalgebra y R hy z hzR) _

end Desingularization.SemistableReduction.AffinoidFrames.EtaleGenerators
