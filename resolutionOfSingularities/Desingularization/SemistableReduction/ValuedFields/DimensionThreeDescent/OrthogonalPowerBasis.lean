import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.TensorMap
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.FramedPullbackData
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismAlgebraicity
open TensorProduct

variable {κ M : Type u} [Field κ] [NormedField M] [IsUltrametricDist M] [Algebra κ M]
  {p : ℕ} [Fact p.Prime] [CharP κ p]
  {A : Type u} [Field A] [Algebra κ A] {σ : Type} [Fintype σ] [DecidableEq σ]

def monomial (u : σ → A) (I : σ → Fin p) : A := ∏ m, u m ^ (I m : ℕ)

theorem linearIndependent_powerBasis (hκ : ∀ c : κ, ∃ c', c' ^ p = c) (u : σ → A) (hu : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.IsPullback p u)
    {ι : Type u} (b : Module.Basis ι κ A) (S : Finset ι) :
    LinearIndependent κ (fun x : (σ → Fin p) × S => monomial u x.1 * b x.2 ^ p) := by
  have : CharP A p := charP_of_injective_algebraMap (algebraMap κ A).injective p
  rw [Fintype.linearIndependent_iff]
  intro g hg
  choose μ hμ using fun x => hκ (g x)
  set a : (σ → Fin p) → A := fun I => ∑ r : S, μ (I, r) • b r
  have hrep : (0 : A) = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p := by
    rw [← hg, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [a, sum_pow_char, smul_pow, Finset.mul_sum, monomial, ← hμ]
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
variable [IsDomain (M ⊗[κ] A)] (hR : ResidueData κ M)

theorem charP_finiteField : CharP (galoisField A hR) p :=
  charP_of_injective_ringHom (((algebraInclusion hR).comp (algebraMap κ A)).injective) p

theorem tensorEmbedding_sum (N : M ⊗[κ] A)
    (S : Finset (Module.Basis.ofVectorSpaceIndex κ A))
    (hS : ((totalBound (algebraicBound κ A)).repr N).support ⊆ S) :
    tensorInclusion hR N = ∑ r : S, moduleInclusion hR ((totalBound (algebraicBound κ A)).repr N r) * algebraInclusion hR (algebraicBound κ A r) := by
  classical
  conv_lhs => rw [← (totalBound (algebraicBound κ A)).linearCombination_repr N]
  rw [Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset _ hS (fun i a => a • totalBound (algebraicBound κ A) i) (fun i _ => zero_smul _ _),
    ← Finset.sum_coe_sort, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [matrixEmbedding_mul_baseEmbedding]
  simp [totalBound, Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul']

theorem isIntegral_of_bounded (hκ : ∀ c : κ, ∃ c', c' ^ p = c) (u : σ → A) (hu : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.IsPullback p u)
    (N : (σ → Fin p) → M ⊗[κ] A) (J : σ → Fin p) :
    ‖tensorInclusion hR (N J)‖ ^ p ≤ ‖∑ I, algebraInclusion hR (monomial u I) * (tensorInclusion hR (N I)) ^ p‖ := by
  classical
  have : CharP (galoisField A hR) p := charP_finiteField hR
  set b := algebraicBound κ A
  set S := Finset.univ.biUnion fun I => ((totalBound b).repr (N I)).support
  set c := fun I r => (totalBound b).repr (N I) r
  have hN : ∀ I, tensorInclusion hR (N I) = ∑ r : S, moduleInclusion hR (c I r) * algebraInclusion hR (b r) := fun I =>
    tensorEmbedding_sum hR (N I) S
      (Finset.subset_biUnion_of_mem (fun I => ((totalBound b).repr (N I)).support) (Finset.mem_univ I))
  have hsum : ∑ I, algebraInclusion hR (monomial u I) * (tensorInclusion hR (N I)) ^ p =
      ∑ x : (σ → Fin p) × S, moduleInclusion hR (c x.1 x.2 ^ p) * algebraInclusion hR (monomial u x.1 * b x.2 ^ p) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hN I, sum_pow_char, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [map_mul, map_pow]; ring
  rw [hsum]
  have horth := isOrthogonal hR (fun x : (σ → Fin p) × S => monomial u x.1 * b x.2 ^ p)
    (linearIndependent_powerBasis hκ u hu b S) (fun x => c x.1 x.2 ^ p)
  by_cases h0 : N J = 0
  · rw [h0, map_zero, norm_zero, zero_pow (Fact.out : p.Prime).ne_zero]; exact norm_nonneg _
  have hc : (totalBound b).repr (N J) ≠ 0 := by rwa [Ne, LinearEquiv.map_eq_zero_iff]
  obtain ⟨r0, hr0⟩ := exists_coeffBound _ hc
  have hr0S : r0 ∈ S := by
    refine Finset.mem_biUnion.mpr ⟨J, Finset.mem_univ _, Finsupp.mem_support_iff.mpr ?_⟩
    intro h; rw [h, nnnorm_zero] at hr0; exact hc (coeffBound_eq_zero.mp hr0)
  have := horth (J, ⟨r0, hr0S⟩)
  rw [norm_tensorEmbedding]
  calc ((denominatorNorm b (N J) : NNReal) : ℝ) ^ p = ‖c J r0 ^ p‖ := by
        rw [norm_pow]; congr 1; unfold denominatorNorm; rw [hr0]; rfl
    _ ≤ _ := this

theorem baseEmbedding_monotone (u : σ → A) (I : σ → Fin p) :
    ∏ m, algebraInclusion hR (u m) ^ (I m : ℕ) = algebraInclusion hR (monomial u I) := by
  simp [monomial, map_prod, map_pow]

theorem span_tensorEmbedding_eq_top (hM : ∀ m : M, ∃ m', m' ^ p = m) (u : σ → A) (hu : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.IsPullback p u)
    (t : M ⊗[κ] A) : ∃ a : (σ → Fin p) → galoisField A hR, tensorInclusion hR t = ∑ I, algebraInclusion hR (monomial u I) * a I ^ p := by
  classical
  have : CharP (galoisField A hR) p := charP_finiteField hR
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨fun _ => 0, by simp [zero_pow hp0]⟩
  | tmul m x =>
    obtain ⟨ax, hax, -⟩ := hu x
    obtain ⟨m', hm'⟩ := hM m
    refine ⟨fun I => moduleInclusion hR m' * algebraInclusion hR (ax I), ?_⟩
    rw [← matrixEmbedding_mul_baseEmbedding, ← hm', hax, map_pow, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [map_mul, map_pow, monomial, map_prod]; ring
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨a', ha'⟩ := hy
    refine ⟨a + a', ?_⟩
    rw [map_add, ha, ha', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Pi.add_apply, add_pow_char]; ring

theorem isOrthogonal_powerBasis_finiteField (hκ : ∀ c : κ, ∃ c', c' ^ p = c) (hM : ∀ m : M, ∃ m', m' ^ p = m) (u : σ → A)
    (hu : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.IsPullback p u) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsOrthogonalBasis p (fun s => algebraInclusion hR (u s)) := by
  classical
  have : CharP (galoisField A hR) p := charP_finiteField hR
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  unfold Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsOrthogonalBasis
  simp only [baseEmbedding_monotone]
  refine ⟨fun x => ?_, fun a J => ⟨?_, fun m => norm_baseEmbedding_le hR _⟩⟩
  · obtain ⟨n, d, hd, h⟩ := isFractionRing_finiteField hR x
    have hjd : tensorInclusion hR d ≠ 0 := fun h' => hd (tensorEmbedding_injective hR (by rw [h', map_zero]))
    obtain ⟨a, ha⟩ := span_tensorEmbedding_eq_top hR hM u hu (n * d ^ (p - 1))
    refine ⟨fun I => a I / tensorInclusion hR d, ?_⟩
    have hxp : x * tensorInclusion hR d ^ p = ∑ I, algebraInclusion hR (monomial u I) * a I ^ p := by
      rw [← ha, map_mul, ← h, map_pow, mul_assoc, ← pow_succ', Nat.sub_add_cancel hp1]
    have hx : x = (∑ I, algebraInclusion hR (monomial u I) * a I ^ p) / tensorInclusion hR d ^ p := by
      rw [eq_div_iff (pow_ne_zero p hjd)]; exact hxp
    rw [hx, Finset.sum_div]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [div_pow, mul_div_assoc]
  · choose n d hd h using fun I => isFractionRing_finiteField hR (a I)
    set D := ∏ I, d I
    have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun I _ => hd I
    have hjD : tensorInclusion hR D ≠ 0 := fun h' => hD (tensorEmbedding_injective hR (by rw [h', map_zero]))
    set N := fun I => n I * ∏ I' ∈ Finset.univ.erase I, d I'
    have hN : ∀ I, a I * tensorInclusion hR D = tensorInclusion hR (N I) := by
      intro I
      simp only [D, N, map_mul, ← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ I)]
      rw [← mul_assoc, h I]
    have key := isIntegral_of_bounded hR hκ u hu N J
    have e1 : ‖tensorInclusion hR (N J)‖ ^ p = ‖a J‖ ^ p * ‖tensorInclusion hR D‖ ^ p := by
      rw [← hN, norm_mul, mul_pow]
    have e2 : ∑ I, algebraInclusion hR (monomial u I) * (tensorInclusion hR (N I)) ^ p =
        (∑ I, algebraInclusion hR (monomial u I) * a I ^ p) * tensorInclusion hR D ^ p := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [← hN, mul_pow]; ring
    rw [e1, e2, norm_mul, norm_pow] at key
    have hpos : 0 < ‖tensorInclusion hR D‖ ^ p := pow_pos (norm_pos_iff.mpr hjD) p
    exact le_of_mul_le_mul_right key hpos
end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismAlgebraicity
