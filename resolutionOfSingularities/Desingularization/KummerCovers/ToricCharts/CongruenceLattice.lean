import Desingularization.KummerCovers.ToricChart

universe u

set_option linter.unusedSimpArgs false

namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts

open Finset

variable {r : ℕ} (Mi : Fin r → ℕ) (a' : Fin r → ℕ) (c : Fin r → ℤ)

def weightedSumHom : (Fin r → ℤ) →+ ℤ where
  toFun μ := ∑ i, c i * a' i * μ i
  map_zero' := by simp
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]

theorem weightedSum_apply (μ : Fin r → ℤ) : weightedSumHom a' c μ = ∑ i, c i * a' i * μ i := rfl

def lat : Submodule ℤ (Fin r → ℤ) where
  carrier := {μ | ∀ i, (Mi i : ℤ) ∣ μ i - weightedSumHom a' c μ}
  add_mem' {x y} hx hy i := by
    have := dvd_add (hx i) (hy i)
    rw [show (x + y) i - weightedSumHom a' c (x + y) = (x i - weightedSumHom a' c x) + (y i - weightedSumHom a' c y) by
      simp only [Pi.add_apply, map_add]; ring]
    exact this
  zero_mem' i := by simp
  smul_mem' k x hx i := by
    have := dvd_mul_of_dvd_right (hx i) k
    rw [show (k • x) i - weightedSumHom a' c (k • x) = k * (x i - weightedSumHom a' c x) by
      simp only [Pi.smul_apply, smul_eq_mul, map_zsmul]; ring]
    exact this

theorem mem_lattice_iff {μ : Fin r → ℤ} : μ ∈ lat Mi a' c ↔ ∀ i, (Mi i : ℤ) ∣ μ i - weightedSumHom a' c μ := Iff.rfl

variable {M : ℕ} (hM : ∀ i, a' i * Mi i = M) (hc : ∑ i, c i * (a' i : ℤ) = 1)

include hc in
theorem weightedSum_one : weightedSumHom a' c (fun _ => 1) = 1 := by
  rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.weightedSum_apply]; simp only [mul_one]; exact hc

include hc in
theorem one_mem_lattice : (fun _ => (1 : ℤ)) ∈ lat Mi a' c := fun i => by
  rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.weightedSum_one a' c hc]; simp

include hM in
theorem weightedSum_single (i : Fin r) : weightedSumHom a' c (Pi.single i (Mi i : ℤ)) = c i * M := by
  rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.weightedSum_apply, Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same]; rw [← hM i]; push_cast; ring
  · intro b _ hb; simp [hb]
  · simp

include hM in
theorem single_mem_lattice (i : Fin r) : Pi.single i (Mi i : ℤ) ∈ lat Mi a' c := fun k => by
  rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.weightedSum_single Mi a' c hM]
  have hk : (Mi k : ℤ) ∣ (M : ℤ) := ⟨a' k, by rw [← hM k]; push_cast; ring⟩
  by_cases h : k = i
  · subst h; simp only [Pi.single_eq_same]
    exact dvd_sub (dvd_refl _) (dvd_mul_of_dvd_right hk _)
  · simp only [Pi.single_apply, h, if_false, zero_sub]
    exact (dvd_neg).2 (dvd_mul_of_dvd_right hk _)

noncomputable def latticeRank : ℕ := (Submodule.basisOfPid (Pi.basisFun ℤ (Fin r)) (lat Mi a' c)).1

noncomputable def bL : Module.Basis (Fin (latticeRank Mi a' c)) ℤ (lat Mi a' c) :=
  (Submodule.basisOfPid (Pi.basisFun ℤ (Fin r)) (lat Mi a' c)).2

noncomputable def Φ : (Fin (latticeRank Mi a' c) → ℤ) →ₗ[ℤ] (Fin r → ℤ) :=
  (lat Mi a' c).subtype ∘ₗ (bL Mi a' c).equivFun.symm.toLinearMap

theorem latticeMap_injective : Function.Injective (Φ Mi a' c) := by
  intro x y h
  exact (bL Mi a' c).equivFun.symm.injective (Subtype.ext h)

theorem latticeMap_mem_lattice (q : Fin (latticeRank Mi a' c) → ℤ) : Φ Mi a' c q ∈ lat Mi a' c :=
  ((bL Mi a' c).equivFun.symm q).2

theorem exists_latticeMap_eq_of_mem_lattice {μ : Fin r → ℤ} (hμ : μ ∈ lat Mi a' c) : ∃ q, Φ Mi a' c q = μ :=
  ⟨(bL Mi a' c).equivFun ⟨μ, hμ⟩, by simp [Φ]⟩

noncomputable def nr (i : Fin r) : (Fin (latticeRank Mi a' c) → ℤ) →+ ℤ :=
  ((LinearMap.proj i : (Fin r → ℤ) →ₗ[ℤ] ℤ) ∘ₗ Φ Mi a' c).toAddMonoidHom

theorem coordinate_apply (i : Fin r) (q : Fin (latticeRank Mi a' c) → ℤ) : nr Mi a' c i q = Φ Mi a' c q i := rfl

theorem mem_coneMonoid_iff_latticeMap_nonneg {q : Fin (latticeRank Mi a' c) → ℤ} : q ∈ monomialCone (nr Mi a' c) ↔ ∀ i, 0 ≤ Φ Mi a' c q i := Iff.rfl

theorem eq_zero_of_coordinate_eq_zero (q : Fin (latticeRank Mi a' c) → ℤ) (h : ∀ i, nr Mi a' c i q = 0) : q = 0 :=
  Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.latticeMap_injective Mi a' c (by rw [map_zero]; funext i; exact h i)

noncomputable def q₀ : Fin (latticeRank Mi a' c) → ℤ := (bL Mi a' c).equivFun ⟨fun _ => 1, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.one_mem_lattice Mi a' c hc⟩

theorem latticeMap_oneGen : Φ Mi a' c (q₀ Mi a' c hc) = fun _ => 1 := by simp [Φ, q₀]

theorem coordinate_oneGen (i : Fin r) : nr Mi a' c i (q₀ Mi a' c hc) = 1 := by rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.coordinate_apply, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.latticeMap_oneGen]

noncomputable def ε (i : Fin r) : Fin (latticeRank Mi a' c) → ℤ :=
  (bL Mi a' c).equivFun ⟨Pi.single i (Mi i : ℤ), Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.single_mem_lattice Mi a' c hM i⟩

theorem latticeMap_basisGen (i : Fin r) : Φ Mi a' c (ε Mi a' c hM i) = Pi.single i (Mi i : ℤ) := by simp [Φ, ε]

theorem basisGen_mem_coneMonoid (i : Fin r) : ε Mi a' c hM i ∈ monomialCone (nr Mi a' c) := fun k => by
  rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.coordinate_apply, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.latticeMap_basisGen, Pi.single_apply]; split_ifs <;> simp

theorem oneGen_mem_coneMonoid : q₀ Mi a' c hc ∈ monomialCone (nr Mi a' c) := Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.coordinate_oneGen Mi a' c hc)

theorem sum_smul_basisGen : ∑ i, a' i • ε Mi a' c hM i = M • q₀ Mi a' c hc := by
  apply Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.latticeMap_injective Mi a' c
  simp only [map_sum, map_nsmul, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.latticeMap_oneGen, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.latticeMap_basisGen]
  funext k
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_one]
  simp only [nsmul_eq_mul, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, mul_one]
  exact_mod_cast hM k

noncomputable def J : (Fin (latticeRank Mi a' c) → ℤ) →+ ℤ := (weightedSumHom a' c).comp (Φ Mi a' c).toAddMonoidHom

theorem level_apply (q : Fin (latticeRank Mi a' c) → ℤ) : J Mi a' c q = weightedSumHom a' c (Φ Mi a' c q) := rfl

noncomputable def K (i : Fin r) : (Fin (latticeRank Mi a' c) → ℤ) →+ ℤ where
  toFun q := (Φ Mi a' c q i - J Mi a' c q) / Mi i
  map_zero' := by simp
  map_add' x y := by
    have hy := Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.latticeMap_mem_lattice Mi a' c y i
    simp only [map_add, Pi.add_apply, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.level_apply]
    rw [show Φ Mi a' c x i + Φ Mi a' c y i - (weightedSumHom a' c (Φ Mi a' c x) + weightedSumHom a' c (Φ Mi a' c y)) =
      (Φ Mi a' c x i - weightedSumHom a' c (Φ Mi a' c x)) + (Φ Mi a' c y i - weightedSumHom a' c (Φ Mi a' c y)) by ring]
    exact Int.add_ediv_of_dvd_right hy

theorem divQuot_apply (i : Fin r) (q : Fin (latticeRank Mi a' c) → ℤ) :
    K Mi a' c i q = (Φ Mi a' c q i - J Mi a' c q) / Mi i := rfl

theorem latticeMap_eq_level_add_divQuot_mul (q : Fin (latticeRank Mi a' c) → ℤ) (i : Fin r) :
    Φ Mi a' c q i = J Mi a' c q + K Mi a' c i q * Mi i := by
  have h := Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.latticeMap_mem_lattice Mi a' c q i
  rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.divQuot_apply, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.level_apply, Int.ediv_mul_cancel h]; ring

theorem level_oneGen : J Mi a' c (q₀ Mi a' c hc) = 1 := by rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.level_apply, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.latticeMap_oneGen, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.weightedSum_one a' c hc]

theorem divQuot_oneGen (i : Fin r) : K Mi a' c i (q₀ Mi a' c hc) = 0 := by
  rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.divQuot_apply, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.level_oneGen Mi a' c hc, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.latticeMap_oneGen]; simp

theorem level_basisGen (i : Fin r) : J Mi a' c (ε Mi a' c hM i) = c i * M := by
  rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.level_apply, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.latticeMap_basisGen, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.weightedSum_single Mi a' c hM]

theorem divQuot_basisGen (hMi : ∀ i, 0 < Mi i) (i k : Fin r) :
    K Mi a' c k (ε Mi a' c hM i) = (if k = i then 1 else 0) - c i * a' k := by
  rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.divQuot_apply, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.level_basisGen, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.latticeMap_basisGen]
  have hk : (Mi k : ℤ) ≠ 0 := by exact_mod_cast (hMi k).ne'
  rw [Int.ediv_eq_iff_eq_mul_left hk]
  · rw [← hM k, Pi.single_apply]; push_cast
    split_ifs with h
    · subst h; ring
    · ring
  · rw [← hM k, Pi.single_apply]; push_cast
    split_ifs with h
    · subst h; exact ⟨1 - c k * a' k, by ring⟩
    · exact ⟨- (c i * a' k), by ring⟩

theorem exists_add_nsmul_oneGen_eq (ha : ∀ i, 0 < a' i) (q : Fin (latticeRank Mi a' c) → ℤ) :
    ∃ (N j : ℕ) (k : Fin r → ℕ), q + N • q₀ Mi a' c hc = j • q₀ Mi a' c hc + ∑ i, k i • ε Mi a' c hM i := by
  set K0 : ℕ := ∑ i, (K Mi a' c i q).natAbs
  have hK0 : ∀ i, 0 ≤ K Mi a' c i q + K0 * a' i := by
    intro i
    have h1 : (K Mi a' c i q).natAbs ≤ K0 :=
      Finset.single_le_sum (f := fun i => (K Mi a' c i q).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : (1 : ℤ) ≤ a' i := by exact_mod_cast ha i
    have h3 : ((K Mi a' c i q).natAbs : ℤ) ≤ K0 := by exact_mod_cast h1
    have h4 : -(K Mi a' c i q) ≤ (K Mi a' c i q).natAbs := by
      rw [Int.natCast_natAbs]; exact neg_le_abs _
    nlinarith
  refine ⟨(K0 * M - J Mi a' c q).toNat, (J Mi a' c q + (K0 * M - J Mi a' c q).toNat - K0 * M).toNat,
    fun i => (K Mi a' c i q + K0 * a' i).toNat, ?_⟩
  apply Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.latticeMap_injective Mi a' c
  funext k
  simp only [map_add, map_sum, map_nsmul, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.latticeMap_oneGen, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.latticeMap_basisGen]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  simp only [nsmul_eq_mul, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, mul_one]
  rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.latticeMap_eq_level_add_divQuot_mul Mi a' c q k]
  have e1 : ((K Mi a' c k q + K0 * a' k).toNat : ℤ) = K Mi a' c k q + K0 * a' k := Int.toNat_of_nonneg (hK0 k)
  have e2 : ((J Mi a' c q + (K0 * M - J Mi a' c q).toNat - K0 * M).toNat : ℤ) =
      J Mi a' c q + (K0 * M - J Mi a' c q).toNat - K0 * M := by
    apply Int.toNat_of_nonneg
    have := Int.self_le_toNat (K0 * M - J Mi a' c q)
    linarith
  push_cast
  rw [e1, e2]
  have := hM k
  have e3 : (M : ℤ) = a' k * Mi k := by exact_mod_cast this.symm
  rw [e3]; ring

theorem exists_box (hMi : ∀ i, 0 < Mi i) {q : Fin (latticeRank Mi a' c) → ℤ} (hq : q ∈ monomialCone (nr Mi a' c)) :
    ∃ (β : Fin (latticeRank Mi a' c) → ℤ) (k : Fin r → ℕ), β ∈ monomialCone (nr Mi a' c) ∧ (∀ i, Φ Mi a' c β i < Mi i) ∧
      q = β + ∑ i, k i • ε Mi a' c hM i := by
  set k : Fin r → ℕ := fun i => (Φ Mi a' c q i / Mi i).toNat
  have hΦ : ∀ i, Φ Mi a' c (q - ∑ i, k i • ε Mi a' c hM i) i = Φ Mi a' c q i % Mi i := by
    intro i
    simp only [map_sub, map_sum, map_nsmul, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.latticeMap_basisGen]
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
      Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, k]
    simp only [nsmul_eq_mul, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, mul_one]
    have h0 : 0 ≤ Φ Mi a' c q i / Mi i := Int.ediv_nonneg (hq i) (by positivity)
    rw [Int.toNat_of_nonneg h0, Int.emod_def]; ring
  refine ⟨q - ∑ i, k i • ε Mi a' c hM i, k, fun i => ?_, fun i => ?_, by abel⟩
  · rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.coordinate_apply, hΦ]; exact Int.emod_nonneg _ (by exact_mod_cast (hMi i).ne')
  · rw [hΦ]; exact Int.emod_lt_of_pos _ (by exact_mod_cast hMi i)

theorem box_finite : {β : Fin (latticeRank Mi a' c) → ℤ | β ∈ monomialCone (nr Mi a' c) ∧ ∀ i, Φ Mi a' c β i < Mi i}.Finite := by
  have h : (Set.univ.pi fun i : Fin r => Set.Ico (0 : ℤ) (Mi i)).Finite :=
    Set.Finite.pi fun i => Set.finite_Ico _ _
  refine (h.preimage (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.latticeMap_injective Mi a' c).injOn).subset ?_
  rintro β ⟨h1, h2⟩
  exact fun i _ => ⟨h1 i, h2 i⟩

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts
