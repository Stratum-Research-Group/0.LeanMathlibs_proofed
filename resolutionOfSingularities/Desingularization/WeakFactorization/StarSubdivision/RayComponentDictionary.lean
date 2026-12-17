import Desingularization.WeakFactorization.ToroidalFans.SimplicialComplexes
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionProperties
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.GoodLocusProperties
import Desingularization.SemistableReduction.SncBlowups.FacePointTranscendence
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators

namespace Desingularization.WeakFactorization.StarSubdivision
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.WeakFactorization Desingularization.WeakFactorization

universe u

section
variable (k : Type u) [Field k]

open Classical in
def ExistsDivisorCoordinates : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (m : ℕ)
  (ξ : Fin m → Subalgebra k K), _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ → ∀ R₀ ∈ X, ∃ x : Fin m → Kˣ,
    (∀ i, ¬ R₀ ≤ ξ i → (x i : K) = 1) ∧ (∀ i, (x i : K) ∈ _root_.Desingularization.LogRegularModels.monomials D R₀) ∧
    (∀ i j, R₀ ≤ ξ j → Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ j) (x i : K) = if i = j then 1 else 0) ∧
    ∀ a ∈ _root_.Desingularization.LogRegularModels.monomials D R₀, _root_.Desingularization.LogRegularModels.IsUnitIn R₀ (a / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (fun i => if R₀ ≤ ξ i then Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) a else 0))

def RayComponentDictionary : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (m : ℕ)
  (ξ : Fin m → Subalgebra k K) (Δ₀ Δ : RegularFan m), _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ → _root_.Desingularization.WeakFactorization.ToroidalFans.IsFanOf X ξ Δ₀ → Δ.IsRefinement Δ₀ →
  Δ.IsProjectiveOver Δ₀ → ∀ R₀ ∈ X, ∀ σ ∈ Δ.cones, rationalCone σ ⊆ rationalCone (_root_.Desingularization.WeakFactorization.ToroidalFans.coneAt ξ R₀) →
  ∀ R', R' ∈ _root_.Desingularization.LogRegularModels.spec (Algebra.adjoin k ((R₀ : Set K) ∪ _root_.Desingularization.WeakFactorization.ToroidalFans.dualConeMonomials D ξ R₀ σ)) → _root_.Desingularization.LogRegularModels.Dominates R' R₀ →
  (∀ ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ) (_root_.Desingularization.LogRegularModels.pullback X D) R', ∃ g ∈ σ,
      ∀ a ∈ _root_.Desingularization.LogRegularModels.monomials D R₀, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X D) ζ a = ∑ i, g i * Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) a) ∧
  ∀ ζ₁ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ) (_root_.Desingularization.LogRegularModels.pullback X D) R', ∀ ζ₂ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ) (_root_.Desingularization.LogRegularModels.pullback X D) R', ∀ g ∈ σ,
    (∀ a ∈ _root_.Desingularization.LogRegularModels.monomials D R₀, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X D) ζ₁ a = ∑ i, g i * Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) a) →
    (∀ a ∈ _root_.Desingularization.LogRegularModels.monomials D R₀, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X D) ζ₂ a = ∑ i, g i * Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) a) → ζ₁ = ζ₂

end

def pairing {m : ℕ} (a b : Fin m → ℤ) : ℤ := ∑ i, a i * b i

theorem pairing_add_left {m : ℕ} (a a' b : Fin m → ℤ) : pairing (a + a') b = pairing a b + pairing a' b := by
  simp only [pairing, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem pairing_sub_left {m : ℕ} (a a' b : Fin m → ℤ) : pairing (a - a') b = pairing a b - pairing a' b := by
  simp only [pairing, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem pairing_smul_left {m : ℕ} (c : ℤ) (a b : Fin m → ℤ) : pairing (c • a) b = c * pairing a b := by
  simp only [pairing, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem pairing_sum_left {m : ℕ} {ι : Type*} (s : Finset ι) (a : ι → Fin m → ℤ) (b : Fin m → ℤ) :
    pairing (∑ j ∈ s, a j) b = ∑ j ∈ s, pairing (a j) b := by
  simp only [pairing, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem pairing_sum_right {m : ℕ} {ι : Type*} (s : Finset ι) (a : Fin m → ℤ) (b : ι → Fin m → ℤ) :
    pairing a (∑ j ∈ s, b j) = ∑ j ∈ s, pairing a (b j) := by
  simp only [pairing, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

noncomputable def dualBasisVector {m : ℕ} (b : Module.Basis (Fin m) ℤ (Fin m → ℤ)) (j : Fin m) : Fin m → ℤ :=
  fun i => b.coord j (Pi.single i 1)

theorem vector_eq_sum_single {m : ℕ} (v : Fin m → ℤ) : v = ∑ i, v i • (Pi.single i (1 : ℤ) : Fin m → ℤ) := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

theorem pairing_dualBasisVector {m : ℕ} (b : Module.Basis (Fin m) ℤ (Fin m → ℤ)) (j : Fin m) (v : Fin m → ℤ) :
    pairing (dualBasisVector b j) v = b.coord j v := by
  conv_rhs => rw [vector_eq_sum_single v]
  rw [map_sum]
  unfold pairing dualBasisVector
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

theorem pairing_dualBasisVector_basis {m : ℕ} (b : Module.Basis (Fin m) ℤ (Fin m → ℤ)) (j j' : Fin m) :
    pairing (dualBasisVector b j) (b j') = if j' = j then 1 else 0 := by
  rw [pairing_dualBasisVector]
  simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

noncomputable def dualVectorOf {m : ℕ} (b : Module.Basis (Fin m) ℤ (Fin m → ℤ)) (v : Fin m → ℤ) : Fin m → ℤ := by
  classical
  exact if h : ∃ j, b j = v then dualBasisVector b h.choose else 0

theorem pairing_dualVectorOf {m : ℕ} (b : Module.Basis (Fin m) ℤ (Fin m → ℤ)) {v w : Fin m → ℤ}
    (hv : v ∈ Set.range b) (hw : w ∈ Set.range b) : pairing (dualVectorOf b v) w = if w = v then 1 else 0 := by
  classical
  obtain ⟨j, rfl⟩ := hv
  obtain ⟨j', rfl⟩ := hw
  have h : ∃ i, b i = b j := ⟨j, rfl⟩
  have hc : h.choose = j := b.injective h.choose_spec
  unfold dualVectorOf
  simp only [dif_pos h]
  rw [hc, pairing_dualBasisVector_basis]
  simp [b.injective.eq_iff]

def ratVector {m : ℕ} (v : Fin m → ℤ) : Fin m → ℚ := fun i => (v i : ℚ)

theorem ratVector_mem_cone {m : ℕ} {σ : Finset (Fin m → ℤ)} {v : Fin m → ℤ} (hv : v ∈ σ) : ratVector v ∈ rationalCone σ := by
  classical
  simp only [rationalCone, Set.mem_ofPred_eq]
  refine ⟨fun u => if u = v then 1 else 0, fun u => by dsimp only; split_ifs <;> norm_num, ?_⟩
  rw [Finset.sum_eq_single v]
  · ext i; simp [ratVector]
  · intro u _ hu; simp [hu]
  · intro h; exact absurd hv h

theorem coord_of_mem_cone_localCone {k K : Type u} [Field k] [Field K] [Algebra k K] {m : ℕ}
    (ξ : Fin m → Subalgebra k K) (R : Subalgebra k K) {x : Fin m → ℚ} (hx : x ∈ rationalCone (_root_.Desingularization.WeakFactorization.ToroidalFans.coneAt ξ R)) (i : Fin m) :
    0 ≤ x i ∧ (¬ R ≤ ξ i → x i = 0) := by
  classical
  simp only [rationalCone, Set.mem_ofPred_eq] at hx
  obtain ⟨c, hc, rfl⟩ := hx
  rw [Finset.sum_apply]
  constructor
  · apply Finset.sum_nonneg
    intro v hv
    simp only [_root_.Desingularization.WeakFactorization.ToroidalFans.coneAt, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨j, _, rfl⟩ := hv
    simp only [Pi.smul_apply, smul_eq_mul]
    apply mul_nonneg (hc _)
    simp only [Pi.single_apply]
    split_ifs <;> norm_num
  · intro hi
    apply Finset.sum_eq_zero
    intro v hv
    simp only [_root_.Desingularization.WeakFactorization.ToroidalFans.coneAt, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    have hij : i ≠ j := by
      intro h
      subst h
      exact hi hj
    simp [Pi.single_apply, hij]

theorem generator_coord_of_cone_subset_localCone {k K : Type u} [Field k] [Field K] [Algebra k K] {m : ℕ}
    {ξ : Fin m → Subalgebra k K} {R : Subalgebra k K} {σ : Finset (Fin m → ℤ)} (hσ : rationalCone σ ⊆ rationalCone (_root_.Desingularization.WeakFactorization.ToroidalFans.coneAt ξ R))
    {v : Fin m → ℤ} (hv : v ∈ σ) (i : Fin m) : 0 ≤ v i ∧ (¬ R ≤ ξ i → v i = 0) := by
  obtain ⟨h1, h2⟩ := coord_of_mem_cone_localCone ξ R (hσ (ratVector_mem_cone hv)) i
  simp only [ratVector] at h1 h2
  exact ⟨by exact_mod_cast h1, fun h => by exact_mod_cast h2 h⟩

section
variable {K : Type u} [Field K] {m : ℕ}

theorem laurent_monomial_add (x : Fin m → Kˣ) (a b : Fin m → ℤ) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (a + b) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x a * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x b := by
  simp only [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem laurent_monomial_zero (x : Fin m → Kˣ) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x 0 = 1 := by
  simp only [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial, Pi.zero_apply, zpow_zero, Finset.prod_const_one, Units.val_one]

theorem laurent_monomial_ne_zero (x : Fin m → Kˣ) (a : Fin m → ℤ) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x a ≠ 0 := by
  simp only [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial]
  exact Units.ne_zero _

theorem laurent_monomial_sub (x : Fin m → Kˣ) (a b : Fin m → ℤ) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (a - b) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x a / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x b := by
  rw [eq_div_iff (laurent_monomial_ne_zero x b), ← laurent_monomial_add, sub_add_cancel]

theorem laurent_monomial_nsmul (x : Fin m → Kˣ) (n : ℕ) (a : Fin m → ℤ) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (n • a) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x a ^ n := by
  induction n with
  | zero => simp [laurent_monomial_zero]
  | succ n ih => rw [succ_nsmul, laurent_monomial_add, ih, pow_succ]

theorem laurent_monomial_sum {ι : Type*} (x : Fin m → Kˣ) (s : Finset ι) (a : ι → Fin m → ℤ) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (∑ j ∈ s, a j) = ∏ j ∈ s, Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (a j) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [laurent_monomial_zero]
  · intro j t hj ih
    rw [Finset.sum_insert hj, Finset.prod_insert hj, laurent_monomial_add, ih]

end

theorem mem_star_chart {k K : Type u} [Field k] [Field K] [Algebra k K] {m : ℕ} (R'' : Subalgebra k K)
    (x : Fin m → Kˣ) (w : (Fin m → ℤ) → (Fin m → ℤ)) {σ τ : Finset (Fin m → ℤ)} (hτσ : τ ⊆ σ)
    (hw : ∀ ρ ∈ σ, ∀ v ∈ σ, pairing (w ρ) v = if v = ρ then 1 else 0) {ρ₀ : Fin m → ℤ} (hρ₀ : ρ₀ ∈ τ)
    (hA : ∀ χ, (∀ v ∈ σ, 0 ≤ pairing χ v) → Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x χ ∈ R'')
    (hq : ∀ ρ ∈ τ, Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (w ρ - w ρ₀) ∈ R'') (χ : Fin m → ℤ)
    (hχ : ∀ v ∈ insert (∑ v ∈ τ, v) (σ.erase ρ₀), 0 ≤ pairing χ v) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x χ ∈ R'' := by
  classical
  have hρ₀σ : ρ₀ ∈ σ := hτσ hρ₀
  obtain ⟨χ₀, hχ₀⟩ : ∃ χ₀ : Fin m → ℤ, χ₀ = χ - ∑ ρ ∈ τ.erase ρ₀, pairing χ ρ • (w ρ - w ρ₀) := ⟨_, rfl⟩
  have hterm : ∀ v ∈ σ, ∀ ρ ∈ τ.erase ρ₀, pairing (pairing χ ρ • (w ρ - w ρ₀)) v =
      pairing χ ρ * ((if v = ρ then 1 else 0) - (if v = ρ₀ then 1 else 0)) := by
    intro v hv ρ hρ
    rw [pairing_smul_left, pairing_sub_left, hw ρ (hτσ (Finset.mem_of_mem_erase hρ)) v hv, hw ρ₀ hρ₀σ v hv]
  have hχ₀v : ∀ v ∈ σ, pairing χ₀ v = pairing χ v -
      ∑ ρ ∈ τ.erase ρ₀, pairing χ ρ * ((if v = ρ then 1 else 0) - (if v = ρ₀ then 1 else 0)) := by
    intro v hv
    rw [hχ₀, pairing_sub_left, pairing_sum_left, Finset.sum_congr rfl (hterm v hv)]
  have hnonneg : ∀ v ∈ σ, 0 ≤ pairing χ₀ v := by
    intro v hv
    rw [hχ₀v v hv]
    by_cases h0 : v = ρ₀
    · rw [h0]
      have hs : ∑ ρ ∈ τ.erase ρ₀, pairing χ ρ * ((if ρ₀ = ρ then 1 else 0) - (if ρ₀ = ρ₀ then 1 else 0)) =
          - ∑ ρ ∈ τ.erase ρ₀, pairing χ ρ := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun ρ hρ => ?_
        have hne : ρ₀ ≠ ρ := fun h => (Finset.ne_of_mem_erase hρ) h.symm
        simp [hne]
      have h1 := Finset.add_sum_erase τ (fun ρ => pairing χ ρ) hρ₀
      beta_reduce at h1
      have h2 := hχ _ (Finset.mem_insert_self _ _)
      rw [pairing_sum_right] at h2
      rw [hs]
      linarith
    · have hs : ∑ ρ ∈ τ.erase ρ₀, pairing χ ρ * ((if v = ρ then 1 else 0) - (if v = ρ₀ then 1 else 0)) =
          if v ∈ τ.erase ρ₀ then pairing χ v else 0 := by
        simp only [h0, ↓reduceIte, sub_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
      rw [hs]
      have hv0 := hχ v (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h0, hv⟩))
      split_ifs <;> linarith
  have hχeq : χ = χ₀ + ∑ ρ ∈ τ.erase ρ₀, pairing χ ρ • (w ρ - w ρ₀) := by
    rw [hχ₀, sub_add_cancel]
  rw [hχeq, laurent_monomial_add, laurent_monomial_sum]
  refine mul_mem (hA χ₀ hnonneg) (prod_mem fun ρ hρ => ?_)
  have hnn : 0 ≤ pairing χ ρ := hχ ρ (Finset.mem_insert_of_mem
    (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hρ, hτσ (Finset.mem_of_mem_erase hρ)⟩))
  rw [← Int.toNat_of_nonneg hnn, natCast_zsmul, laurent_monomial_nsmul]
  exact pow_mem (hq ρ (Finset.mem_of_mem_erase hρ)) _

end Desingularization.WeakFactorization.StarSubdivision
