import Desingularization.SemistableReduction.ImmediateRadicialExtensions.PowerSeriesModels
open scoped NNReal
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.PthRootSeries

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0) {p : ℕ} [Fact p.Prime] [CharP K p]

theorem exists_pow_representation_of_isAlmostOrthogonalPBasis {n : ℕ} {τ : Fin n → K} {c : ℝ≥0} (hτ : IsAlmostOrthogonalPBasis v p τ c) (N : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (m : ι → K) (C : ℝ≥0), ∀ g : K, ∃ b : ι → K,
      g = ∑ i, m i * b i ^ p ^ N ∧ ∀ i, v (m i * b i ^ p ^ N) ≤ C * v g := by
  induction N with
  | zero => exact ⟨Unit, inferInstance, fun _ => 1, 1, fun g => ⟨fun _ => g, by simp, by simp⟩⟩
  | succ N ih =>
    obtain ⟨ι, _, m, C, h⟩ := ih
    refine ⟨ι × (Fin n → Fin p), inferInstance, fun x => m x.1 * basisMonomial τ x.2 ^ p ^ N,
      c ^ p ^ N * C, fun g => ?_⟩
    obtain ⟨b, hb, hbC⟩ := h g
    choose a ha hac using fun i => hτ.2 (b i)
    refine ⟨fun x => a x.1 x.2, ?_, ?_⟩
    · rw [Fintype.sum_prod_type]
      conv_lhs => rw [hb]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ha i, sum_pow_char_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [mul_pow, ← pow_mul, ← pow_succ']
      ring
    · rintro ⟨i, J⟩
      have h1 : m i * basisMonomial τ J ^ p ^ N * a i J ^ p ^ (N + 1) =
          m i * (basisMonomial τ J * a i J ^ p) ^ p ^ N := by
        rw [mul_pow (basisMonomial τ J), ← pow_mul, ← pow_succ']; ring
      simp only
      rw [h1, map_mul, map_pow]
      calc v (m i) * v (basisMonomial τ J * a i J ^ p) ^ p ^ N ≤ v (m i) * (c * v (b i)) ^ p ^ N := by
            gcongr; exact hac i J
        _ = c ^ p ^ N * v (m i * b i ^ p ^ N) := by rw [map_mul, map_pow, mul_pow]; ring
        _ ≤ c ^ p ^ N * (C * v g) := by gcongr; exact hbC i
        _ = c ^ p ^ N * C * v g := by ring

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0)
  {p : ℕ} [Fact p.Prime] [CharP k p]

theorem exists_valuation_derivation_le_of_pow_mem (M : IntermediateField k K) (a : ℕ) (hM : ∀ g : K, g ^ p ^ a ∈ M)
    {ι : Type} [Fintype ι] (m : ι → K) (C : ℝ≥0)
    (hrep : ∀ g : K, ∃ b : ι → K, g = ∑ i, m i * b i ^ p ^ (a + 1) ∧
      ∀ i, v (m i * b i ^ p ^ (a + 1)) ≤ C * v g)
    (D : Derivation k M M) : ∃ C' : ℝ≥0, ∀ g : M, v (D g : K) ≤ C' * v (g : K) := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : CharP M p := charP_of_injective_algebraMap (algebraMap k M).injective p
  have hD : ∀ y : M, D (y ^ p) = 0 := by
    intro y
    rw [D.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  let F : Subfield K := (iterateFrobenius K p (a + 1)).fieldRange
  have hF : ∀ f : F, ∃ y : M, (f : K) = (y : K) ^ p := by
    rintro ⟨f, hf⟩
    obtain ⟨h, rfl⟩ := RingHom.mem_fieldRange.1 hf
    refine ⟨⟨h ^ p ^ a, hM h⟩, ?_⟩
    simp only [iterateFrobenius_def]
    rw [← pow_mul, ← pow_succ]
  let N : Submodule F K :=
    { carrier := (M : Set K)
      add_mem' := fun hx hy => M.add_mem hx hy
      zero_mem' := M.zero_mem
      smul_mem' := fun f x hx => by
        obtain ⟨y, hy⟩ := hF f
        show (f : K) * x ∈ M
        rw [hy]
        exact M.mul_mem (pow_mem y.2 p) hx }
  let L : N →ₗ[F] K :=
    { toFun := fun x => (D ⟨x.1, x.2⟩ : K)
      map_add' := fun x y => by
        have : (⟨(x + y : N).1, (x + y).2⟩ : M) = ⟨x.1, x.2⟩ + ⟨y.1, y.2⟩ := rfl
        rw [this, map_add]; rfl
      map_smul' := fun f x => by
        obtain ⟨y, hy⟩ := hF f
        have : (⟨(f • x : N).1, (f • x).2⟩ : M) = y ^ p * ⟨x.1, x.2⟩ := by
          apply Subtype.ext
          show (f : K) * x.1 = _
          rw [hy]; rfl
        rw [this, D.leibniz, hD, smul_zero, add_zero, RingHom.id_apply]
        show ((y ^ p * D ⟨x.1, x.2⟩ : M) : K) = (f : K) * _
        rw [hy]; rfl }
  obtain ⟨G, hG⟩ := N.subtype.exists_leftInverse_of_injective N.ker_subtype
  let E : K →ₗ[F] K := L.comp G
  have hE : ∀ g : M, E g = D g := by
    intro g
    have : G (N.subtype ⟨g.1, g.2⟩) = ⟨g.1, g.2⟩ := by rw [← LinearMap.comp_apply, hG]; rfl
    show L (G (N.subtype ⟨g.1, g.2⟩)) = _
    rw [this]; rfl
  have hq : ∀ b : K, (b ^ p ^ (a + 1) : K) ∈ F := fun b => RingHom.mem_fieldRange.2 ⟨b, by
    simp [iterateFrobenius_def]⟩
  refine ⟨C * ∑ i, v (E (m i)) / v (m i), fun g => ?_⟩
  obtain ⟨b, hb, hbC⟩ := hrep g
  rw [← hE]
  conv_lhs => rw [hb, map_sum]
  apply Valuation.map_sum_le
  intro i _
  have hsm : m i * b i ^ p ^ (a + 1) = (⟨_, hq (b i)⟩ : F) • m i := by
    rw [Subfield.smul_def]; ring
  rw [hsm, E.map_smul, Subfield.smul_def, smul_eq_mul, map_mul]
  by_cases h0 : m i = 0
  · simp [h0]
  · have hv : v (m i) ≠ 0 := by simpa using h0
    calc v (b i ^ p ^ (a + 1)) * v (E (m i))
        = v (m i * b i ^ p ^ (a + 1)) * (v (E (m i)) / v (m i)) := by
          rw [map_mul]; field_simp
      _ ≤ (C * v g) * ∑ j, v (E (m j)) / v (m j) := by
          gcongr
          · exact hbC i
          · exact Finset.single_le_sum (f := fun j => v (E (m j)) / v (m j))
              (fun j _ => zero_le) (Finset.mem_univ i)
      _ = C * (∑ j, v (E (m j)) / v (m j)) * v g := by ring

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.PthRootSeries
