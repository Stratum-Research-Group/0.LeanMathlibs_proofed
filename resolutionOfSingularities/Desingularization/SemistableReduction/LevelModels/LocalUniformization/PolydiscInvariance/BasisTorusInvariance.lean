import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.BasisTorusGroupLaw
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.BoundedOnPolydiscPolynomials
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightLattice
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading vk K j) (hA : CoeffSpanProperties vk) (hB : PowerSeriesExtensionProperties vk)

lemma exists_basisTorus_apply_eq_C_mul_zpow (a : Fin (weightLatticeRank G)) {l : Fin j → ℤ} {f : K} (hf : f ∈ G.pc l) :
    ∃ n : ℤ, basisTorus G hB a f = C f * ((oneAddXUnit 0 ^ n : (MvPowerSeries (Fin 1) K)ˣ) : MvPowerSeries (Fin 1) K) := by
  by_cases hf0 : f = 0
  · exact ⟨0, by simp [hf0]⟩
  · obtain ⟨n, -, h⟩ := exists_exponent_basisTorus_apply_eq_C_mul_zpow G hB a hf hf0
    exact ⟨n a, h⟩

include hA in
lemma scalesByUnit_basisTorus (a : Fin (weightLatticeRank G)) (f : K) (hf : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G f) : ScalesByUnit ((⊥ : Subalgebra vk.integer K) : Set K) (basisTorus G hB a) f := by
  obtain ⟨l, hl⟩ := hf
  obtain ⟨n, h⟩ := exists_basisTorus_apply_eq_C_mul_zpow G hB a hl
  exact ⟨_, hasCoeffsIn_oneAddXUnit_zpow hA ⊥ 0 n, constantCoeff_oneAddXUnit_zpow 0 n, h⟩

lemma exists_coeff_eq_algebraMap_of_hasCoeffsIn_bot {σ : Type} {U : MvPowerSeries σ K} (hU : HasCoeffsIn ((⊥ : Subalgebra vk.integer K) : Set K) U) (d : σ →₀ ℕ) :
    ∃ c : vk.integer, coeff d U = algebraMap vk.integer K c := by
  have := hU d
  rw [SetLike.mem_coe, Algebra.mem_bot (R := vk.integer) (A := K)] at this
  obtain ⟨c, hc⟩ := this
  exact ⟨c, hc.symm⟩

include hA in
lemma hasCoeffsIn_basisTorus_of_mem_component (a : Fin (weightLatticeRank G)) (S : Subalgebra vk.integer K) {l : Fin j → ℤ} {f : K} (hf : f ∈ G.pc l) (hfS : f ∈ S) :
    HasCoeffsIn (S : Set K) (basisTorus G hB a f) := by
  obtain ⟨n, h⟩ := exists_basisTorus_apply_eq_C_mul_zpow G hB a hf
  intro d
  rw [h, coeff_C_mul]
  obtain ⟨c, hc⟩ := exists_coeff_eq_algebraMap_of_hasCoeffsIn_bot (hasCoeffsIn_oneAddXUnit_zpow hA (⊥ : Subalgebra vk.integer K) (0 : Fin 1) n) d
  rw [hc]
  exact S.mul_mem hfS (S.algebraMap_mem c)

include hA in
lemma mapsCoeffsInto_basisTorus (a : Fin (weightLatticeRank G)) (S : Subalgebra vk.integer K) (hS : G.IsHomogeneousSubalgebra S) : MapsCoeffsInto (basisTorus G hB a) (S : Set K) := by
  intro f hf
  have hf' : f ∈ ⨆ l, (G.pc l).restrictScalars vk.integer ⊓ Subalgebra.toSubmodule S := hS hf
  refine Submodule.iSup_induction (fun l => (G.pc l).restrictScalars vk.integer ⊓ Subalgebra.toSubmodule S)
    (motive := fun f => HasCoeffsIn (S : Set K) (basisTorus G hB a f)) hf' ?_ ?_ ?_
  · intro l x hx
    exact hasCoeffsIn_basisTorus_of_mem_component G hA hB a S ((Submodule.restrictScalars_mem _ _ _).1 hx.1) hx.2
  · intro d; simp [S.zero_mem]
  · intro x y hx hy d
    rw [map_add, map_add]; exact S.add_mem (hx d) (hy d)
end

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading vk K j) (hA : CoeffSpanProperties vk) (hB : PowerSeriesExtensionProperties vk)

lemma isUnitIn_one (R : Subalgebra vk.integer K) : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by simp [R.one_mem]⟩

lemma one_add_X_mem_polynomialSubalgebra (S : Subalgebra vk.integer K) : (1 + X 0 : MvPowerSeries (Fin 1) K) ∈ polynomialSubalgebra S (Fin 1) :=
  Subalgebra.add_mem _ (Subalgebra.one_mem _) (Algebra.subset_adjoin (Or.inr ⟨0, rfl⟩))

lemma C_mem_polynomialSubalgebra (S : Subalgebra vk.integer K) {x : K} (hx : x ∈ S) : (C x : MvPowerSeries (Fin 1) K) ∈ polynomialSubalgebra S (Fin 1) :=
  Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩)

lemma one_add_X_pow_mul_oneAddXUnit_zpow (M : ℕ) (n : ℤ) (h : 0 ≤ (M : ℤ) + n) :
    (1 + X 0 : MvPowerSeries (Fin 1) K) ^ M * ((oneAddXUnit 0 ^ n : (MvPowerSeries (Fin 1) K)ˣ) : MvPowerSeries (Fin 1) K) =
      (1 + X 0) ^ ((M : ℤ) + n).toNat := by
  have e1 : ((1 : MvPowerSeries (Fin 1) K) + X 0) = (oneAddXUnit (K := K) (0 : Fin 1) : MvPowerSeries (Fin 1) K) := rfl
  rw [e1, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add,
    ← zpow_natCast, Int.toNat_of_nonneg h]

include hA in
lemma exists_one_add_X_pow_mul_basisTorus_mem_polynomialSubalgebra (a : Fin (weightLatticeRank G)) (S : Subalgebra vk.integer K) (hS : G.IsHomogeneousSubalgebra S) :
    ∀ f ∈ S, ∃ M : ℕ, ∀ M' ≥ M, (1 + X 0 : MvPowerSeries (Fin 1) K) ^ M' * basisTorus G hB a f ∈ polynomialSubalgebra S (Fin 1) := by
  intro f hf
  have hf' : f ∈ ⨆ l, (G.pc l).restrictScalars vk.integer ⊓ Subalgebra.toSubmodule S := hS hf
  refine Submodule.iSup_induction (fun l => (G.pc l).restrictScalars vk.integer ⊓ Subalgebra.toSubmodule S)
    (motive := fun f => ∃ M : ℕ, ∀ M' ≥ M, (1 + X 0 : MvPowerSeries (Fin 1) K) ^ M' * basisTorus G hB a f ∈ polynomialSubalgebra S (Fin 1))
    hf' ?_ ?_ ?_
  · intro l x hx
    obtain ⟨n, h⟩ := exists_basisTorus_apply_eq_C_mul_zpow G hB a ((Submodule.restrictScalars_mem _ _ _).1 hx.1)
    refine ⟨(-n).toNat, fun M' hM' => ?_⟩
    rw [h, mul_left_comm, one_add_X_pow_mul_oneAddXUnit_zpow M' n (by omega)]
    exact Subalgebra.mul_mem _ (C_mem_polynomialSubalgebra S hx.2) (Subalgebra.pow_mem _ (one_add_X_mem_polynomialSubalgebra S) _)
  · exact ⟨0, fun M' _ => by simp⟩
  · rintro x y ⟨M₁, h₁⟩ ⟨M₂, h₂⟩
    refine ⟨max M₁ M₂, fun M' hM' => ?_⟩
    rw [map_add, mul_add]
    exact Subalgebra.add_mem _ (h₁ M' (le_of_max_le_left hM')) (h₂ M' (le_of_max_le_right hM'))

include hA in
lemma isInHenselization_basisTorus (a : Fin (weightLatticeRank G)) (S R : Subalgebra vk.integer K) (hS : G.IsHomogeneousSubalgebra S) (hSR : S ≤ R)
    (hlev : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀) : IsInHenselization R S (basisTorus G hB a) := by
  refine ⟨hSR, mapsCoeffsInto_basisTorus G hA hB a S hS, 0, 0, 1, Polynomial.X, fun d => by simp [S.zero_mem],
    Polynomial.monic_X, fun i => ?_, by simp, ?_, Subalgebra.zero_mem _, Subalgebra.one_mem _,
    ⟨0, by simpa using isUnitIn_one R⟩, fun d => by simp [R.zero_mem, nonunitsIn, IsUnitIn], fun f hf => ?_,
    hlev.imp fun K₀ h => ⟨h, fun d => by rw [map_zero]; exact K₀.zero_mem⟩⟩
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
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading vk K j) (hB : PowerSeriesExtensionProperties vk)

lemma toFun_algebraMap_integer_le_one (η : SeminormPoint vk K) (c : vk.integer) : η.v (algebraMap vk.integer K c) ≤ 1 := by
  rw [IsScalarTower.algebraMap_apply vk.integer k K]
  rcases η.triv with h1 | h1
  · rw [h1]; exact_mod_cast (Valuation.mem_integer_iff _ _).mp c.2
  · by_cases h0 : algebraMap vk.integer k c = 0
    · rw [h0, map_zero]
      have h2 := η.mul 0 η.R.zero_mem 0 η.R.zero_mem
      rw [mul_zero] at h2
      nlinarith [η.nonneg 0]
    · exact (h1 _ h0).le

lemma toFun_sum_le (η : SeminormPoint vk K) (hη : η.R = ⊤) {ι : Type} (s : Finset ι) (x : ι → K) {t : ℝ} (ht : 0 ≤ t)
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

lemma isInvariantUnderUnitPolydisc_basisTorus (hWeightedBoundProperties : WeightedBoundProperties vk) (hA : CoeffSpanProperties vk) (a : Fin (weightLatticeRank G)) (tor : LocalPresentation vk K) (hT : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsTorusPresentation G tor) (η : SeminormPoint vk K)
    (hη : η.R = ⊤) (hfix : IsInvariantUnderUnitPolydisc η tor.τ) : IsInvariantUnderUnitPolydisc η (basisTorus G hB a) := by
  classical
  let A : Subalgebra vk.integer K := Algebra.adjoin vk.integer (⋃ l, (G.pc l : Set K))
  have hle : ∀ {x : K}, x ∈ ⨆ l, G.pc l → x ∈ A := by
    intro x hx
    refine Submodule.iSup_induction G.pc (motive := fun x => x ∈ A) hx ?_ A.zero_mem ?_
    · intro l x hx; exact Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨l, hx⟩)
    · intro x y hx hy; exact A.add_mem hx hy
  have hsup : ∀ f ∈ A, f ∈ ⨆ l, G.pc l := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hx
      exact (le_iSup G.pc l) hl
    | algebraMap c =>
      refine (le_iSup G.pc 0) ?_
      rw [IsScalarTower.algebraMap_apply vk.integer k K, Algebra.algebraMap_eq_smul_one]
      exact (G.pc 0).smul_mem _ G.one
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
  refine hWeightedBoundProperties.frac (basisTorus G hB a) (fun _ => zero_le_one) (isDeformationMap_basisTorus G hB a) hloc fun f hf => ?_
  obtain ⟨g, hg, hgf⟩ := (Submodule.mem_iSup_iff_exists_finsupp G.pc f).1 (hsup f hf)
  have hf' : f = ∑ l ∈ g.support, g l := by rw [← hgf]; rfl
  refine ⟨fun d => by rw [hη]; trivial, fun d => ?_⟩
  rw [hWeightedBoundProperties.rp_const, one_pow, mul_one]
  have hcomp := TorusPolydiscBounds.toFun_le_toFun_sum_of_mem_component hWeightedBoundProperties G tor hT η hη hfix g.support g (fun l _ => hg l)
  rw [← hf'] at hcomp
  rw [hf', map_sum, map_sum]
  refine toFun_sum_le η hη _ _ (η.nonneg _) fun l hl => ?_
  obtain ⟨n, h⟩ := exists_basisTorus_apply_eq_C_mul_zpow G hB a (hg l)
  rw [h, coeff_C_mul]
  obtain ⟨c, hc⟩ := exists_coeff_eq_algebraMap_of_hasCoeffsIn_bot (hasCoeffsIn_oneAddXUnit_zpow hA (⊥ : Subalgebra vk.integer K) (0 : Fin 1) n) d
  rw [hc, η.mul _ (by rw [hη]; trivial) _ (by rw [hη]; trivial)]
  calc η.v (g l) * η.v (algebraMap vk.integer K c) ≤ η.v (g l) * 1 :=
        mul_le_mul_of_nonneg_left (toFun_algebraMap_integer_le_one η c) (η.nonneg _)
    _ = η.v (g l) := mul_one _
    _ ≤ η.v (∑ l ∈ g.support, g l) := by rw [← hf']; exact hcomp l hl
end

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightLattice
