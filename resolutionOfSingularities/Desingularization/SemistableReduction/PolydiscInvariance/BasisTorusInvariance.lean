import Desingularization.SemistableReduction.PolydiscInvariance.MultiplicativeGroupLaw
import Desingularization.SemistableReduction.PolydiscInvariance.PolydiscBoundedSeries
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.WeightLattice
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : Desingularization.LogRegularModels.TorusGrading k K j) (hA : CoeffSpanProperties k) (hB : DeformationExtensionProperties k)

lemma exists_basisTorus_eq_C_mul_zpow_of_mem_component (a : Fin (weightLatticeRank G)) {l : Fin j → ℤ} {f : K} (hf : f ∈ G.pc l) :
    ∃ n : ℤ, basisTorus G hB a f = C f * ((oneAddXUnit 0 ^ n : (MvPowerSeries (Fin 1) K)ˣ) : MvPowerSeries (Fin 1) K) := by
  by_cases hf0 : f = 0
  · exact ⟨0, by simp [hf0]⟩
  · obtain ⟨n, -, h⟩ := basisDeformation_eq_C_mul_oneAddXUnit_zpow G hB a hf hf0
    exact ⟨n a, h⟩

include hA in
lemma basisTorus_mapsToUnitMultiple_of_isHomogeneous (a : Fin (weightLatticeRank G)) (f : K) (hf : Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G f) : MapsToUnitMultiple ((⊥ : Subalgebra k K) : Set K) (basisTorus G hB a) f := by
  obtain ⟨l, hl⟩ := hf
  obtain ⟨n, h⟩ := exists_basisTorus_eq_C_mul_zpow_of_mem_component G hB a hl
  exact ⟨_, hasCoeffsIn_oneAddXUnit_zpow hA ⊥ 0 n, constantCoeff_oneAddXUnit_zpow 0 n, h⟩

lemma exists_coeff_eq_algebraMap_of_hasCoeffsIn_bot {σ : Type} {U : MvPowerSeries σ K} (hU : HasCoeffsIn ((⊥ : Subalgebra k K) : Set K) U) (d : σ →₀ ℕ) :
    ∃ c : k, coeff d U = algebraMap k K c := by
  have := hU d
  rw [SetLike.mem_coe, Algebra.mem_bot (R := k) (A := K)] at this
  obtain ⟨c, hc⟩ := this
  exact ⟨c, hc.symm⟩

include hA in
lemma hasCoeffsIn_basisTorus_of_mem_component (a : Fin (weightLatticeRank G)) (S : Subalgebra k K) {l : Fin j → ℤ} {f : K} (hf : f ∈ G.pc l) (hfS : f ∈ S) :
    HasCoeffsIn (S : Set K) (basisTorus G hB a f) := by
  obtain ⟨n, h⟩ := exists_basisTorus_eq_C_mul_zpow_of_mem_component G hB a hf
  intro d
  rw [h, coeff_C_mul]
  obtain ⟨c, hc⟩ := exists_coeff_eq_algebraMap_of_hasCoeffsIn_bot (hasCoeffsIn_oneAddXUnit_zpow hA (⊥ : Subalgebra k K) (0 : Fin 1) n) d
  rw [hc]
  exact S.mul_mem hfS (S.algebraMap_mem c)

include hA in
lemma basisTorus_preservesCoeffs_of_isInvariant (a : Fin (weightLatticeRank G)) (S : Subalgebra k K) (hS : G.IsInvariant S) : PreservesCoeffs (basisTorus G hB a) (S : Set K) := by
  intro f hf
  have hf' : f ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule S := hS hf
  refine Submodule.iSup_induction (fun l => G.pc l ⊓ Subalgebra.toSubmodule S)
    (motive := fun f => HasCoeffsIn (S : Set K) (basisTorus G hB a f)) hf' ?_ ?_ ?_
  · intro l x hx
    exact hasCoeffsIn_basisTorus_of_mem_component G hA hB a S hx.1 hx.2
  · intro d; simp [S.zero_mem]
  · intro x y hx hy d
    rw [map_add, map_add]; exact S.add_mem (hx d) (hy d)
end

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : Desingularization.LogRegularModels.TorusGrading k K j) (hA : CoeffSpanProperties k) (hB : DeformationExtensionProperties k)

lemma isUnitIn_one (R : Subalgebra k K) : Desingularization.LogRegularModels.IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by simp [R.one_mem]⟩

lemma one_add_X_mem_polynomialSubalgebra (S : Subalgebra k K) : (1 + X 0 : MvPowerSeries (Fin 1) K) ∈ polynomialSubalgebra S (Fin 1) :=
  Subalgebra.add_mem _ (Subalgebra.one_mem _) (Algebra.subset_adjoin (Or.inr ⟨0, rfl⟩))

lemma C_mem_polynomialSubalgebra (S : Subalgebra k K) {x : K} (hx : x ∈ S) : (C x : MvPowerSeries (Fin 1) K) ∈ polynomialSubalgebra S (Fin 1) :=
  Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩)

lemma one_add_X_pow_mul_oneAddXUnit_zpow (M : ℕ) (n : ℤ) (h : 0 ≤ (M : ℤ) + n) :
    (1 + X 0 : MvPowerSeries (Fin 1) K) ^ M * ((oneAddXUnit 0 ^ n : (MvPowerSeries (Fin 1) K)ˣ) : MvPowerSeries (Fin 1) K) =
      (1 + X 0) ^ ((M : ℤ) + n).toNat := by
  have e1 : ((1 : MvPowerSeries (Fin 1) K) + X 0) = (oneAddXUnit (K := K) (0 : Fin 1) : MvPowerSeries (Fin 1) K) := rfl
  rw [e1, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add,
    ← zpow_natCast, Int.toNat_of_nonneg h]

include hA in
lemma exists_one_add_X_pow_mul_basisTorus_mem_polynomialSubalgebra (a : Fin (weightLatticeRank G)) (S : Subalgebra k K) (hS : G.IsInvariant S) :
    ∀ f ∈ S, ∃ M : ℕ, ∀ M' ≥ M, (1 + X 0 : MvPowerSeries (Fin 1) K) ^ M' * basisTorus G hB a f ∈ polynomialSubalgebra S (Fin 1) := by
  intro f hf
  have hf' : f ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule S := hS hf
  refine Submodule.iSup_induction (fun l => G.pc l ⊓ Subalgebra.toSubmodule S)
    (motive := fun f => ∃ M : ℕ, ∀ M' ≥ M, (1 + X 0 : MvPowerSeries (Fin 1) K) ^ M' * basisTorus G hB a f ∈ polynomialSubalgebra S (Fin 1))
    hf' ?_ ?_ ?_
  · intro l x hx
    obtain ⟨n, h⟩ := exists_basisTorus_eq_C_mul_zpow_of_mem_component G hB a hx.1
    refine ⟨(-n).toNat, fun M' hM' => ?_⟩
    rw [h, mul_left_comm, one_add_X_pow_mul_oneAddXUnit_zpow M' n (by omega)]
    exact Subalgebra.mul_mem _ (C_mem_polynomialSubalgebra S hx.2) (Subalgebra.pow_mem _ (one_add_X_mem_polynomialSubalgebra S) _)
  · exact ⟨0, fun M' _ => by simp⟩
  · rintro x y ⟨M₁, h₁⟩ ⟨M₂, h₂⟩
    refine ⟨max M₁ M₂, fun M' hM' => ?_⟩
    rw [map_add, mul_add]
    exact Subalgebra.add_mem _ (h₁ M' (le_of_max_le_left hM')) (h₂ M' (le_of_max_le_right hM'))

include hA in
lemma basisTorus_inHenselization (a : Fin (weightLatticeRank G)) (S R : Subalgebra k K) (hS : G.IsInvariant S) (hSR : S ≤ R) : InHenselization R S (basisTorus G hB a) := by
  refine ⟨hSR, basisTorus_preservesCoeffs_of_isInvariant G hA hB a S hS, 0, 0, 1, Polynomial.X, fun d => by simp [S.zero_mem],
    Polynomial.monic_X, fun i => ?_, by simp, ?_, Subalgebra.zero_mem _, Subalgebra.one_mem _,
    ⟨0, by simpa using isUnitIn_one R⟩, fun d => by simp [R.zero_mem, Desingularization.LogRegularModels.nonUnits, Desingularization.LogRegularModels.IsUnitIn], fun f hf => ?_⟩
  · rw [Polynomial.coeff_X]; split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _
  · exact ⟨0, by simpa using isUnitIn_one R⟩
  · obtain ⟨M, hM⟩ := exists_one_add_X_pow_mul_basisTorus_mem_polynomialSubalgebra G hA hB a S hS f hf
    refine ⟨_, le_sup_left (a := polynomialSubalgebra S (Fin 1)) (hM M le_rfl), (1 + X 0) ^ M,
      le_sup_left (a := polynomialSubalgebra S (Fin 1)) (Subalgebra.pow_mem _ (one_add_X_mem_polynomialSubalgebra S) _), ⟨0, ?_⟩, rfl⟩
    simpa using isUnitIn_one R
end

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : Desingularization.LogRegularModels.TorusGrading k K j) (hB : DeformationExtensionProperties k)

lemma toFun_sum_le_of_forall_le (η : Desingularization.LogRegularModels.SeminormPoint k K) (hη : η.R = ⊤) {ι : Type} (s : Finset ι) (x : ι → K) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i ∈ s, η.v (x i) ≤ t) : η.v (∑ i ∈ s, x i) ≤ t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have : η.v 0 = 0 := (η.supp 0 η.R.zero_mem).2 (fun h => h.2.1 rfl)
    rw [this]; exact ht
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine (η.add _ (by rw [hη]; trivial) _ (by rw [hη]; trivial)).trans (max_le ?_ ?_)
    · exact h i (Finset.mem_insert_self i s)
    · exact ih fun b hb => h b (Finset.mem_insert_of_mem hb)

lemma basisTorus_isInvariantUnderUnitPolydisc (hWeightedBoundProperties : WeightedBoundProperties k) (hA : CoeffSpanProperties k) (a : Fin (weightLatticeRank G)) (tor : LocalPresentation k K) (hT : IsTorusPresentation G tor) (η : Desingularization.LogRegularModels.SeminormPoint k K)
    (hη : η.R = ⊤) (hfix : IsInvariantUnderUnitPolydisc η tor.τ) : IsInvariantUnderUnitPolydisc η (basisTorus G hB a) := by
  classical
  let A : Subalgebra k K := Algebra.adjoin k (⋃ l, (G.pc l : Set K))
  have hle : (⨆ l, G.pc l) ≤ Subalgebra.toSubmodule A :=
    iSup_le fun l x hx => Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨l, hx⟩)
  have hsup : ∀ f ∈ A, f ∈ ⨆ l, G.pc l := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hx
      exact (le_iSup G.pc l) hl
    | algebraMap c =>
      refine (le_iSup G.pc 0) ?_
      rw [Algebra.algebraMap_eq_smul_one]; exact (G.pc 0).smul_mem c G.one
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | mul x y _ _ hx hy =>
      refine Submodule.iSup_induction G.pc (motive := fun x => x * y ∈ ⨆ l, G.pc l) hx ?_ (by simp) ?_
      · intro l x' hx'
        refine Submodule.iSup_induction G.pc (motive := fun y => x' * y ∈ ⨆ l, G.pc l) hy ?_ (by simp) ?_
        · intro l' y' hy'; exact (le_iSup G.pc (l + l')) (G.mul _ _ _ _ hx' hy')
        · intro y₁ y₂ h₁ h₂; rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
      · intro x₁ x₂ h₁ h₂; rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
  have hloc : IsLocalizationOf A η.R := by
    rw [hη]
    refine ⟨le_top, fun x _ => ?_⟩
    obtain ⟨p, hp, q, hq, hq0, rfl⟩ := G.frac x
    exact ⟨p, hle hp, q, hle hq, ⟨trivial, hq0, trivial⟩, rfl⟩
  refine hWeightedBoundProperties.frac (basisTorus G hB a) (fun _ => zero_le_one) (isMove_basisDeformation G hB a) hloc fun f hf => ?_
  obtain ⟨g, hg, hgf⟩ := (Submodule.mem_iSup_iff_exists_finsupp G.pc f).1 (hsup f hf)
  have hf' : f = ∑ l ∈ g.support, g l := by rw [← hgf]; rfl
  refine ⟨fun d => by rw [hη]; trivial, fun d => ?_⟩
  rw [hWeightedBoundProperties.rp_const, one_pow, mul_one]
  have hcomp := ShiftedVariableBounds.toFun_component_le_toFun_sum hWeightedBoundProperties G tor hT η hη hfix g.support g (fun l _ => hg l)
  rw [← hf'] at hcomp
  rw [hf', map_sum, map_sum]
  refine toFun_sum_le_of_forall_le η hη _ _ (η.nonneg _) fun l hl => ?_
  obtain ⟨n, h⟩ := exists_basisTorus_eq_C_mul_zpow_of_mem_component G hB a (hg l)
  rw [h, coeff_C_mul]
  obtain ⟨c, hc⟩ := exists_coeff_eq_algebraMap_of_hasCoeffsIn_bot (hasCoeffsIn_oneAddXUnit_zpow hA (⊥ : Subalgebra k K) (0 : Fin 1) n) d
  rw [hc, η.mul _ (by rw [hη]; trivial) _ (by rw [hη]; trivial)]
  calc η.v (g l) * η.v (algebraMap k K c) ≤ η.v (g l) * 1 :=
        mul_le_mul_of_nonneg_left (η.triv c) (η.nonneg _)
    _ = η.v (g l) := mul_one _
    _ ≤ η.v (∑ l ∈ g.support, g l) := by rw [← hf']; exact hcomp l hl
end

end Desingularization.SemistableReduction.CubeTranslations.WeightLattice
