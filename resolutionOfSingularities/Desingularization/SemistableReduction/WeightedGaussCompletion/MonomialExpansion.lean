import Desingularization.SemistableReduction.WeightedGaussCompletion.BaseChangeFractionField
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TriangularPBasisFrames
universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.UltraproductGenericPoint
open TensorProduct

variable {κ M : Type u} [Field κ] [NormedField M] [IsUltrametricDist M] [Algebra κ M]
  {p : ℕ} [Fact p.Prime] [CharP κ p]
  {A : Type u} [Field A] [Algebra κ A] {σ : Type} [Fintype σ] [DecidableEq σ]

def evalMonomial (u : σ → A) (I : σ → Fin p) : A := ∏ m, u m ^ (I m : ℕ)

theorem linearIndependent_evalMonomial_mul_basis_pow (hκ : ∀ c : κ, ∃ c', c' ^ p = c) (u : σ → A) (hu : Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames.IsPBasis p u)
    {ι : Type u} (b : Module.Basis ι κ A) (S : Finset ι) :
    LinearIndependent κ (fun x : (σ → Fin p) × S => evalMonomial u x.1 * b x.2 ^ p) := by
  have : CharP A p := charP_of_injective_algebraMap (algebraMap κ A).injective p
  rw [Fintype.linearIndependent_iff]
  intro g hg
  choose μ hμ using fun x => hκ (g x)
  set a : (σ → Fin p) → A := fun I => ∑ r : S, μ (I, r) • b r
  have hrep : (0 : A) = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p := by
    rw [← hg, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [a, sum_pow_char, smul_pow, Finset.mul_sum, evalMonomial, ← hμ]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_smul_comm]
  have hzero : (0 : A) = ∑ I : σ → Fin p, (∏ m, u m ^ (I m : ℕ)) * (fun _ => (0 : A)) I ^ p := by
    simp [zero_pow (Fact.out : p.Prime).ne_zero]
  have heq := (hu 0).unique hrep hzero
  intro x
  have hx := congrFun heq x.1
  simp only [a] at hx
  have hb := Fintype.linearIndependent_iff.mp (b.linearIndependent.comp _ Subtype.val_injective)
    (fun r => μ (x.1, r)) hx x.2
  rw [← hμ, hb, zero_pow (Fact.out : p.Prime).ne_zero]

section
variable [IsDomain (M ⊗[κ] A)] (hR : Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.IsTrivialNormWithResidueField κ M)

theorem charP_fractionField : CharP (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.GaussField A hR) p :=
  charP_of_injective_ringHom (((Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR).comp (algebraMap κ A)).injective) p

theorem tensorEmbedding_eq_sum_basis_repr (N : M ⊗[κ] A)
    (S : Finset (Module.Basis.ofVectorSpaceIndex κ A))
    (hS : ((Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.baseChangeBasis (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.vectorSpaceBasis κ A)).repr N).support ⊆ S) :
    Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.tensorToGaussField hR N = ∑ r : S, Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.leftToGaussField hR ((Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.baseChangeBasis (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.vectorSpaceBasis κ A)).repr N r) * Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.vectorSpaceBasis κ A r) := by
  classical
  conv_lhs => rw [← (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.baseChangeBasis (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.vectorSpaceBasis κ A)).linearCombination_repr N]
  rw [Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset _ hS (fun i a => a • Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.baseChangeBasis (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.vectorSpaceBasis κ A) i) (fun i _ => zero_smul _ _),
    ← Finset.sum_coe_sort, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.leftToGaussField_mul_rightToGaussField]
  simp [Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.baseChangeBasis, Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul']

theorem norm_pow_le_norm_sum_evalMonomial_mul_pow (hκ : ∀ c : κ, ∃ c', c' ^ p = c) (u : σ → A) (hu : Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames.IsPBasis p u)
    (N : (σ → Fin p) → M ⊗[κ] A) (J : σ → Fin p) :
    ‖Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.tensorToGaussField hR (N J)‖ ^ p ≤ ‖∑ I, Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR (evalMonomial u I) * (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.tensorToGaussField hR (N I)) ^ p‖ := by
  classical
  have : CharP (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.GaussField A hR) p := charP_fractionField hR
  set b := Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.vectorSpaceBasis κ A
  set S := Finset.univ.biUnion fun I => ((Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.baseChangeBasis b).repr (N I)).support
  set c := fun I r => (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.baseChangeBasis b).repr (N I) r
  have hN : ∀ I, Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.tensorToGaussField hR (N I) = ∑ r : S, Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.leftToGaussField hR (c I r) * Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR (b r) := fun I =>
    tensorEmbedding_eq_sum_basis_repr hR (N I) S
      (Finset.subset_biUnion_of_mem (fun I => ((Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.baseChangeBasis b).repr (N I)).support) (Finset.mem_univ I))
  have hsum : ∑ I, Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR (evalMonomial u I) * (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.tensorToGaussField hR (N I)) ^ p =
      ∑ x : (σ → Fin p) × S, Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.leftToGaussField hR (c x.1 x.2 ^ p) * Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR (evalMonomial u x.1 * b x.2 ^ p) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hN I, sum_pow_char, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [map_mul, map_pow]; ring
  rw [hsum]
  have horth := Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.norm_le_norm_sum_of_linearIndependent hR (fun x : (σ → Fin p) × S => evalMonomial u x.1 * b x.2 ^ p)
    (linearIndependent_evalMonomial_mul_basis_pow hκ u hu b S) (fun x => c x.1 x.2 ^ p)
  by_cases h0 : N J = 0
  · rw [h0, map_zero, norm_zero, zero_pow (Fact.out : p.Prime).ne_zero]; exact norm_nonneg _
  have hc : (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.baseChangeBasis b).repr (N J) ≠ 0 := by rwa [Ne, LinearEquiv.map_eq_zero_iff]
  obtain ⟨r0, hr0⟩ := Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.exists_supNorm_eq_nnnorm _ hc
  have hr0S : r0 ∈ S := by
    refine Finset.mem_biUnion.mpr ⟨J, Finset.mem_univ _, Finsupp.mem_support_iff.mpr ?_⟩
    intro h; rw [h, nnnorm_zero] at hr0; exact hc (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.supNorm_eq_zero.mp hr0)
  have := horth (J, ⟨r0, hr0S⟩)
  rw [Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.norm_tensorToGaussField]
  calc ((Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.gaussNorm b (N J) : NNReal) : ℝ) ^ p = ‖c J r0 ^ p‖ := by
        rw [norm_pow]; congr 1; unfold Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.gaussNorm; rw [hr0]; rfl
    _ ≤ _ := this

theorem prod_rightEmbedding_pow_eq_evalMonomial (u : σ → A) (I : σ → Fin p) :
    ∏ m, Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR (u m) ^ (I m : ℕ) = Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR (evalMonomial u I) := by
  simp [evalMonomial, map_prod, map_pow]

theorem exists_tensorEmbedding_eq_sum_evalMonomial_mul_pow (hM : ∀ m : M, ∃ m', m' ^ p = m) (u : σ → A) (hu : Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames.IsPBasis p u)
    (t : M ⊗[κ] A) : ∃ a : (σ → Fin p) → Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.GaussField A hR, Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.tensorToGaussField hR t = ∑ I, Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR (evalMonomial u I) * a I ^ p := by
  classical
  have : CharP (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.GaussField A hR) p := charP_fractionField hR
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨fun _ => 0, by simp [zero_pow hp0]⟩
  | tmul m x =>
    obtain ⟨ax, hax, -⟩ := hu x
    obtain ⟨m', hm'⟩ := hM m
    refine ⟨fun I => Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.leftToGaussField hR m' * Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR (ax I), ?_⟩
    rw [← Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.leftToGaussField_mul_rightToGaussField, ← hm', hax, map_pow, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [map_mul, map_pow, evalMonomial, map_prod]; ring
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨a', ha'⟩ := hy
    refine ⟨a + a', ?_⟩
    rw [map_add, ha, ha', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Pi.add_apply, add_pow_char]; ring

theorem isOrthogonalPBasis_rightEmbedding (hκ : ∀ c : κ, ∃ c', c' ^ p = c) (hM : ∀ m : M, ∃ m', m' ^ p = m) (u : σ → A)
    (hu : Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames.IsPBasis p u) : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR (u s)) := by
  classical
  have : CharP (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.GaussField A hR) p := charP_fractionField hR
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  unfold Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis
  simp only [prod_rightEmbedding_pow_eq_evalMonomial]
  refine ⟨fun x => ?_, fun a J => ⟨?_, fun m => Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.norm_rightToGaussField_le hR _⟩⟩
  · obtain ⟨n, d, hd, h⟩ := exists_mul_tensorEmbedding_eq_tensorEmbedding hR x
    have hjd : Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.tensorToGaussField hR d ≠ 0 := fun h' => hd (tensorEmbedding_injective hR (by rw [h', map_zero]))
    obtain ⟨a, ha⟩ := exists_tensorEmbedding_eq_sum_evalMonomial_mul_pow hR hM u hu (n * d ^ (p - 1))
    refine ⟨fun I => a I / Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.tensorToGaussField hR d, ?_⟩
    have hxp : x * Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.tensorToGaussField hR d ^ p = ∑ I, Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR (evalMonomial u I) * a I ^ p := by
      rw [← ha, map_mul, ← h, map_pow, mul_assoc, ← pow_succ', Nat.sub_add_cancel hp1]
    have hx : x = (∑ I, Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR (evalMonomial u I) * a I ^ p) / Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.tensorToGaussField hR d ^ p := by
      rw [eq_div_iff (pow_ne_zero p hjd)]; exact hxp
    rw [hx, Finset.sum_div]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [div_pow, mul_div_assoc]
  · choose n d hd h using fun I => exists_mul_tensorEmbedding_eq_tensorEmbedding hR (a I)
    set D := ∏ I, d I
    have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun I _ => hd I
    have hjD : Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.tensorToGaussField hR D ≠ 0 := fun h' => hD (tensorEmbedding_injective hR (by rw [h', map_zero]))
    set N := fun I => n I * ∏ I' ∈ Finset.univ.erase I, d I'
    have hN : ∀ I, a I * Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.tensorToGaussField hR D = Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.tensorToGaussField hR (N I) := by
      intro I
      simp only [D, N, map_mul, ← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ I)]
      rw [← mul_assoc, h I]
    have key := norm_pow_le_norm_sum_evalMonomial_mul_pow hR hκ u hu N J
    have e1 : ‖Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.tensorToGaussField hR (N J)‖ ^ p = ‖a J‖ ^ p * ‖Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.tensorToGaussField hR D‖ ^ p := by
      rw [← hN, norm_mul, mul_pow]
    have e2 : ∑ I, Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR (evalMonomial u I) * (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.tensorToGaussField hR (N I)) ^ p =
        (∑ I, Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR (evalMonomial u I) * a I ^ p) * Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.tensorToGaussField hR D ^ p := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [← hN, mul_pow]; ring
    rw [e1, e2, norm_mul, norm_pow] at key
    have hpos : 0 < ‖Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.tensorToGaussField hR D‖ ^ p := pow_pos (norm_pos_iff.mpr hjD) p
    exact le_of_mul_le_mul_right key hpos
end

end Desingularization.SemistableReduction.AdditivePolynomials.UltraproductGenericPoint
