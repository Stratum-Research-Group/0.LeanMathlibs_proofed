import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.DualFunctional
open scoped NNReal TensorProduct

namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.Amalgamation

section
variable {R A B : Type*} [CommRing R] [NormedField A] [NormedField B] [Algebra R A] [Algebra R B]

def Representative (x : A ⊗[R] B) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → A) (b : ι → B), x = ∑ i, a i ⊗ₜ[R] b i ∧
    ∀ i, ‖a i‖ * ‖b i‖ ≤ r

noncomputable def tensorNorm (x : A ⊗[R] B) : ℝ := sInf {r | 0 ≤ r ∧ Representative x r}

theorem representation_tmul (a : A) (b : B) : Representative (a ⊗ₜ[R] b) (‖a‖ * ‖b‖) :=
  ⟨Unit, inferInstance, fun _ => a, fun _ => b, by simp, fun _ => le_rfl⟩

theorem representation_zero : Representative (0 : A ⊗[R] B) 0 :=
  ⟨Empty, inferInstance, fun _ => 0, fun _ => 0, by simp, fun i => i.elim⟩

theorem representation_add {x y : A ⊗[R] B} {r s : ℝ} (hx : Representative x r) (hy : Representative y s) : Representative (x + y) (max r s) := by
  obtain ⟨ι, _, a, b, rfl, hb⟩ := hx
  obtain ⟨κ, _, a', b', rfl, hb'⟩ := hy
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim a a', Sum.elim b b', by simp [Fintype.sum_sum_type], ?_⟩
  rintro (i | i)
  · exact (hb i).trans (le_max_left _ _)
  · exact (hb' i).trans (le_max_right _ _)

theorem representation_neg {x : A ⊗[R] B} {r : ℝ} (hx : Representative x r) : Representative (-x) r := by
  obtain ⟨ι, _, a, b, rfl, hb⟩ := hx
  refine ⟨ι, inferInstance, fun i => -a i, b, ?_, fun i => by simpa using hb i⟩
  simp [TensorProduct.neg_tmul, Finset.sum_neg_distrib]

theorem representation_mul {x y : A ⊗[R] B} {r s : ℝ} (hx : Representative x r) (hy : Representative y s) (hr : 0 ≤ r) :
    Representative (x * y) (r * s) := by
  obtain ⟨ι, _, a, b, rfl, hb⟩ := hx
  obtain ⟨κ, _, a', b', rfl, hb'⟩ := hy
  refine ⟨ι × κ, inferInstance, fun p => a p.1 * a' p.2, fun p => b p.1 * b' p.2, ?_, ?_⟩
  · rw [Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  · rintro ⟨i, j⟩
    simp only [norm_mul]
    calc ‖a i‖ * ‖a' j‖ * (‖b i‖ * ‖b' j‖) = (‖a i‖ * ‖b i‖) * (‖a' j‖ * ‖b' j‖) := by ring
      _ ≤ r * s := mul_le_mul (hb i) (hb' j) (by positivity) hr

theorem exists_representation (x : A ⊗[R] B) : ∃ r, 0 ≤ r ∧ Representative x r := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, le_rfl, representation_zero⟩
  | tmul a b => exact ⟨_, by positivity, representation_tmul a b⟩
  | add x y hx hy =>
    obtain ⟨r, hr, hx⟩ := hx
    obtain ⟨s, hs, hy⟩ := hy
    exact ⟨_, le_max_of_le_left hr, representation_add hx hy⟩

theorem tensorNorm_set_nonempty (x : A ⊗[R] B) : {r | 0 ≤ r ∧ Representative x r}.Nonempty := exists_representation x

theorem tensorNorm_set_bddBelow (x : A ⊗[R] B) : BddBelow {r | 0 ≤ r ∧ Representative x r} := ⟨0, fun _ h => h.1⟩

theorem tensorNorm_nonneg (x : A ⊗[R] B) : 0 ≤ tensorNorm x := le_csInf (tensorNorm_set_nonempty x) fun _ h => h.1

theorem tensorNorm_le {x : A ⊗[R] B} {r : ℝ} (hr : 0 ≤ r) (h : Representative x r) : tensorNorm x ≤ r :=
  csInf_le (tensorNorm_set_bddBelow x) ⟨hr, h⟩

theorem exists_representation_lt (x : A ⊗[R] B) {ε : ℝ} (hε : 0 < ε) : ∃ r, 0 ≤ r ∧ Representative x r ∧ r < tensorNorm x + ε := by
  obtain ⟨r, ⟨hr, hrep⟩, hlt⟩ :=
    exists_lt_of_csInf_lt (tensorNorm_set_nonempty x) (lt_add_of_pos_right (tensorNorm x) hε)
  exact ⟨r, hr, hrep, hlt⟩

theorem tensorNorm_zero : tensorNorm (0 : A ⊗[R] B) = 0 :=
  le_antisymm (tensorNorm_le le_rfl representation_zero) (tensorNorm_nonneg _)

theorem tensorNorm_tmul_le (a : A) (b : B) : tensorNorm (a ⊗ₜ[R] b) ≤ ‖a‖ * ‖b‖ :=
  tensorNorm_le (by positivity) (representation_tmul a b)

theorem tensorNorm_neg (x : A ⊗[R] B) : tensorNorm (-x) = tensorNorm x := by
  unfold tensorNorm
  congr 1
  ext r
  exact ⟨fun ⟨h0, h⟩ => ⟨h0, by simpa using representation_neg h⟩, fun ⟨h0, h⟩ => ⟨h0, representation_neg h⟩⟩

theorem tensorNorm_add_le (x y : A ⊗[R] B) : tensorNorm (x + y) ≤ max (tensorNorm x) (tensorNorm y) := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨r, hr, hx, hrlt⟩ := exists_representation_lt x hε
  obtain ⟨s, hs, hy, hslt⟩ := exists_representation_lt y hε
  calc tensorNorm (x + y) ≤ max r s := tensorNorm_le (le_max_of_le_left hr) (representation_add hx hy)
    _ < max (tensorNorm x) (tensorNorm y) + ε := by
      rw [← max_add_add_right]; exact max_lt_max hrlt hslt

theorem tensorNorm_mul_le (x y : A ⊗[R] B) : tensorNorm (x * y) ≤ tensorNorm x * tensorNorm y := by
  have hx0 := tensorNorm_nonneg x
  have hy0 := tensorNorm_nonneg y
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := min 1 (δ / (tensorNorm x + tensorNorm y + 1)) with hε
  have hεp : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεδ : ε * (tensorNorm x + tensorNorm y + 1) ≤ δ := by
    have := min_le_right 1 (δ / (tensorNorm x + tensorNorm y + 1))
    rw [← hε] at this
    calc ε * (tensorNorm x + tensorNorm y + 1) ≤ δ / (tensorNorm x + tensorNorm y + 1) * (tensorNorm x + tensorNorm y + 1) := by
          gcongr
      _ = δ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨r, hr, hxr, hrlt⟩ := exists_representation_lt x hεp
  obtain ⟨s, hs, hys, hslt⟩ := exists_representation_lt y hεp
  calc tensorNorm (x * y) ≤ r * s := tensorNorm_le (by positivity) (representation_mul hxr hys hr)
    _ ≤ (tensorNorm x + ε) * (tensorNorm y + ε) := mul_le_mul hrlt.le hslt.le hs (by positivity)
    _ = tensorNorm x * tensorNorm y + ε * (tensorNorm x + tensorNorm y + ε) := by ring
    _ ≤ tensorNorm x * tensorNorm y + δ := by nlinarith

end

theorem tensorNorm_one {R A B : Type*} [NormedField R] [CompleteSpace R] [NormedField A] [NormedField B]
    [IsUltrametricDist A] [IsUltrametricDist B] [Algebra R A] [Algebra R B]
    (hA : ∀ c : R, ‖algebraMap R A c‖ = ‖c‖) (hB : ∀ c : R, ‖algebraMap R B c‖ = ‖c‖) :
    tensorNorm (1 : A ⊗[R] B) = 1 := by
  refine le_antisymm (tensorNorm_le zero_le_one ?_) (le_csInf (tensorNorm_set_nonempty _) ?_)
  · have := representation_tmul (R := R) (1 : A) (1 : B)
    rwa [norm_one, norm_one, mul_one, ← Algebra.TensorProduct.one_def] at this
  rintro r ⟨hr0, ι, _, a, b, h1, hb⟩
  by_contra hlt
  rw [not_le] at hlt
  set C : ℝ := 2 / (1 + r) with hCdef
  have hC : 1 < C := by rw [hCdef, one_lt_div (by linarith)]; linarith
  have hCr : C * r < 1 := by
    rw [hCdef, div_mul_eq_mul_div, div_lt_one (by linarith)]; linarith
  have hsm : ∀ (c : R) (x : A), ‖c • x‖ = ‖c‖ * ‖x‖ := fun c x => by
    rw [Algebra.smul_def, norm_mul, hA]
  have hsmB : ∀ (c : R) (x : B), ‖c • x‖ = ‖c‖ * ‖x‖ := fun c x => by
    rw [Algebra.smul_def, norm_mul, hB]
  obtain ⟨φ, hφ1, hφ⟩ := exists_dual hsm (1 : A) norm_one a C hC
  set Φ : A ⊗[R] B →ₗ[R] B := TensorProduct.lift ((LinearMap.lsmul R B).comp φ) with hΦdef
  have hΦ : ∀ (x : A) (y : B), Φ (x ⊗ₜ y) = φ x • y := fun x y => by
    simp [hΦdef, TensorProduct.lift.tmul]
  have e1 : Φ 1 = 1 := by rw [Algebra.TensorProduct.one_def, hΦ, hφ1, one_smul]
  have e2 : Φ 1 = ∑ i, φ (a i) • b i := by rw [h1, map_sum]; simp only [hΦ]
  have hle : ‖(1 : B)‖ ≤ C * r := by
    rw [← e1, e2]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
    rw [hsmB]
    calc ‖φ (a i)‖ * ‖b i‖ ≤ C * ‖a i‖ * ‖b i‖ := by gcongr; exact hφ i
      _ = C * (‖a i‖ * ‖b i‖) := by ring
      _ ≤ C * r := by gcongr; exact hb i
  rw [norm_one] at hle
  linarith

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.Amalgamation
