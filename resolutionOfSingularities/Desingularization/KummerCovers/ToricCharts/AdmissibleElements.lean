import Desingularization.KummerCovers.ToricCharts.ChartGenericFiber

open TensorProduct

universe u

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts

variable {O : Type u} [CommRing O] {O' : Type u} [CommRing O'] [Algebra O O'] {A : Type u} [CommRing A] [Algebra O A]
  {ϖ : O} {ϖ' : O'} {m r s d : ℕ} {a' : Fin r → ℕ} {u : Aˣ} {x : Fin r → A} {y : Fin s → A}
  {v : Fin r → (KummerCover d u)ˣ} {Mi : Fin r → ℕ} {M : ℕ} {c : Fin r → ℤ}
  (H : BezoutChartData ϖ ϖ' m a' u x y v Mi M c)

noncomputable def t₁ : Cs H := ιT H (algebraMap O' (Ts H) ϖ')

theorem uniformizerElem_eq_baseMap : t₁ H = α H (1 ⊗ₜ ϖ') := (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.baseMap_one_tmul H ϖ').symm

def IsAdmissible (z : Cs H) : Prop := ∃ (N : ℕ) (a : A ⊗[O] O'), t₁ H ^ N * z = α H a

theorem admissible_baseMap (a : A ⊗[O] O') : IsAdmissible H (α H a) := ⟨0, a, by simp⟩

theorem admissible_add {z w : Cs H} (hz : IsAdmissible H z) (hw : IsAdmissible H w) : IsAdmissible H (z + w) := by
  obtain ⟨N, a, ha⟩ := hz
  obtain ⟨N', b, hb⟩ := hw
  refine ⟨N + N', (1 ⊗ₜ ϖ') ^ N' * a + (1 ⊗ₜ ϖ') ^ N * b, ?_⟩
  rw [map_add, map_mul, map_mul, map_pow, map_pow, ← Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.uniformizerElem_eq_baseMap, ← ha, ← hb]
  ring

theorem admissible_mul {z w : Cs H} (hz : IsAdmissible H z) (hw : IsAdmissible H w) : IsAdmissible H (z * w) := by
  obtain ⟨N, a, ha⟩ := hz
  obtain ⟨N', b, hb⟩ := hw
  refine ⟨N + N', a * b, ?_⟩
  rw [map_mul, ← ha, ← hb]
  ring

theorem admissible_zero : IsAdmissible H 0 := ⟨0, 0, by simp⟩

theorem admissible_one : IsAdmissible H 1 := ⟨0, 1, by simp⟩

theorem admissible_uniformizerElem : IsAdmissible H (t₁ H) := by rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.uniformizerElem_eq_baseMap]; exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.admissible_baseMap H _

theorem admissible_pow {z : Cs H} (hz : IsAdmissible H z) (n : ℕ) : IsAdmissible H (z ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.admissible_one H
  | succ n ih => rw [pow_succ]; exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.admissible_mul H ih hz

theorem admissible_prod (f : Fin r → Cs H) (hf : ∀ i, IsAdmissible H (f i)) : IsAdmissible H (∏ i, f i) :=
  Finset.prod_induction f (IsAdmissible H) (fun _ _ => Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.admissible_mul H) (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.admissible_one H) (fun i _ => hf i)

theorem admissible_of_uniformizerElem_pow_mul {z : Cs H} (N : ℕ) (hz : IsAdmissible H (t₁ H ^ N * z)) : IsAdmissible H z := by
  obtain ⟨N', a, ha⟩ := hz
  exact ⟨N' + N, a, by rw [pow_add, mul_assoc, ha]⟩

theorem admissible_adjoinInclusion_of (a : A) : IsAdmissible H (ιA H (AdjoinRoot.of _ a)) := by
  rw [← Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.baseMap_tmul_one]; exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.admissible_baseMap H _

theorem adjoinInclusion_root_mul : ιA H (AdjoinRoot.root _) * ιA H (AdjoinRoot.of _ (∏ i, x i ^ a' i)) = t₁ H ^ M := by
  have h1 := congrArg (ιT H) (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.prod_character_basisGen_pow H a' M (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.sum_smul_basisGen Mi a' c H.hM H.hc))
  rw [map_prod, map_pow] at h1
  simp only [map_pow, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.toricInclusion_character_basisGen] at h1
  rw [t₁, ← h1, ← map_mul, map_prod]
  simp only [← map_pow, ← map_prod]
  congr 1
  simp only [mul_pow, Finset.prod_mul_distrib, vA, ← H.hv, map_prod, map_pow]

theorem admissible_adjoinInclusion_root : IsAdmissible H (ιA H (AdjoinRoot.root _)) := by
  refine ⟨m, (u * (∏ i, x i ^ a' i) ^ (d - 1) : A) ⊗ₜ 1 * (1 ⊗ₜ ϖ') ^ M, ?_⟩
  have hϖ : t₁ H ^ m = ιA H (AdjoinRoot.of _ (algebraMap O A ϖ)) := by
    rw [t₁, ← map_pow, ← map_pow, ← H.he, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.toricInclusion_algebraMap]
  have hx : algebraMap O A ϖ = (∏ i, x i ^ a' i) * (u * (∏ i, x i ^ a' i) ^ (d - 1)) := by
    rw [H.hx, ← mul_assoc, mul_comm _ (u : A), mul_assoc, ← pow_succ', Nat.sub_add_cancel H.hd, ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, mul_comm]
  rw [hϖ, hx, map_mul, map_mul, map_mul (α H), Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.baseMap_tmul_one, map_pow, ← Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.uniformizerElem_eq_baseMap, ← adjoinInclusion_root_mul]
  ring

theorem admissible_adjoinInclusion (b : As H) : IsAdmissible H (ιA H b) := by
  induction b using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on with
    | C a => rw [AdjoinRoot.mk_C]; exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.admissible_adjoinInclusion_of H a
    | add p q hp hq => rw [map_add, map_add]; exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.admissible_add H hp hq
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul, AdjoinRoot.mk_X]
      exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.admissible_mul H h (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.admissible_adjoinInclusion_root H)

theorem mk_single_eq_algebraMap_mul_character (q : Qc H) (o : O') :
    cT H (Ideal.Quotient.mk _ (AddMonoidAlgebra.single q o)) = algebraMap O' (Ts H) o * chi H (Multiplicative.ofAdd q) := by
  rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.character_apply, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.algebraMap_toricAlgebra, ← map_mul, ← map_mul, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

theorem admissible_toricInclusion_character (q : Qc H) : IsAdmissible H (ιT H (chi H (Multiplicative.ofAdd q))) := by
  obtain ⟨N, j, k, hk⟩ := exists_add_nsmul_oneGen_eq Mi a' c H.hM H.hc H.ha (q : Fin (latticeRank Mi a' c) → ℤ)
  have h := congrArg (ιT H) (character_mul_pow_eq_of_add_nsmul_eq H q N j k hk)
  simp only [map_mul, map_pow, map_prod, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.toricInclusion_character_basisGen] at h
  apply Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.admissible_of_uniformizerElem_pow_mul H N
  rw [mul_comm, ← t₁] at h
  rw [h]
  exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.admissible_mul H (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.admissible_pow H (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.admissible_uniformizerElem H) j) (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.admissible_prod H _ fun i =>
    Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.admissible_pow H (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.admissible_mul H (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.admissible_adjoinInclusion H _) (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.admissible_adjoinInclusion H _)) _)

theorem admissible_toricInclusion (t : Ts H) : IsAdmissible H (ιT H t) := by
  induction t using MvPolynomial.induction_on with
  | C b =>
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero]; exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.admissible_zero H
    | add f g hf hg => rw [RingHom.map_add, RingHom.map_add, RingHom.map_add]; exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.admissible_add H hf hg
    | single q o =>
      change IsAdmissible H (ιT H (cT H _))
      rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.mk_single_eq_algebraMap_mul_character, map_mul]
      exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.admissible_mul H (by rw [← Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.baseMap_one_tmul]; exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.admissible_baseMap H _) (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.admissible_toricInclusion_character H q)
  | add p q hp hq => rw [RingHom.map_add]; exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.admissible_add H hp hq
  | mul_X p j hp =>
    rw [map_mul]
    exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.admissible_mul H hp (by rw [show (MvPolynomial.X j : Ts H) = zT H j from rfl, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.toricInclusion_smoothCoord]; exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.admissible_adjoinInclusion H _)

theorem admissible (z : Cs H) : IsAdmissible H z := by
  induction z using TensorProduct.induction_on with
  | zero => exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.admissible_zero H
  | tmul t b =>
    rw [show t ⊗ₜ[Ps H] b = ιT H t * ιA H b by rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.toricInclusion_apply, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.adjoinInclusion_apply, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul]]
    exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.admissible_mul H (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.admissible_toricInclusion H t) (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.admissible_adjoinInclusion H b)
  | add z w hz hw => exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.admissible_add H hz hw

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts
