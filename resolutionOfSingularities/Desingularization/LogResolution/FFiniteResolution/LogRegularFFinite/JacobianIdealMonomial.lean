import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.NullPresentation
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.LogChartsOverPerfectField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.FFiniteReduction
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSeriesCoeffSpan
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.JacobianIdealStability
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.MonomialJacobianIdeal
open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

variable (k : Type u) [Field k]

def TaylorMapPreservesJacobianIdeal : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {e : ℕ} {s : Fin e → k}
  {δ : Fin e → Derivation ℤ k k} {D : ℕ}, IsPBasisWithDualDerivations K s δ D → ∀ {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K),
  (∀ f, MvPowerSeries.constantCoeff (τ f) = f) → ∀ (R : Subalgebra k K), Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.Preserves τ R →
  Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.Preserves τ (jacobianIdeal δ D R)

section
variable {k} {K : Type u} [Field K] [Algebra k K]

private theorem spanIn_subset (R : Subalgebra k K) {S : Set K} (hS : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem x h => exact hS h
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def]; exact R.mul_mem r.2 hx

private theorem aeval_mem_adjoin_range {q : ℕ} {θ : Fin q → K} (P : MvPolynomial (Fin q) k) :
    MvPolynomial.aeval θ P ∈ Algebra.adjoin k (Set.range θ) := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨P, rfl⟩

private theorem det_mem (A : Subalgebra k K) {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (hM : ∀ i j, M i j ∈ A) :
    M.det ∈ A := by
  have hEq : M = (A.val : A →+* K).mapMatrix (Matrix.of fun i j => (⟨M i j, hM i j⟩ : A)) := by
    ext i j
    rfl
  rw [hEq, ← RingHom.map_det]
  exact (Matrix.det (Matrix.of fun i j => (⟨M i j, hM i j⟩ : A))).2

private theorem jacobianMinors_subset_adjoin {e q : ℕ} (δ : Fin e → Derivation ℤ k k) (θ : Fin q → K) (D : ℕ) :
    jacobianMinors δ θ D ⊆ Algebra.adjoin k (Set.range θ) := by
  rintro x ⟨g, C, -, -, rfl⟩
  apply det_mem
  intro i j
  simp only [Matrix.submatrix_apply, id]
  cases h : C j with
  | inl a => simp only [jacobianAt]; exact aeval_mem_adjoin_range _
  | inr m => simp only [jacobianAt]; exact aeval_mem_adjoin_range _

private theorem le_localizationAt (A : Subalgebra k K) (p : Ideal A) : A ≤ localizationAt A p := fun x hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem jacobianIdeal_subset {e : ℕ} (δ : Fin e → Derivation ℤ k k) (D : ℕ) (R : Subalgebra k K) : jacobianIdeal δ D R ⊆ R := by
  apply spanIn_subset
  rintro _x ⟨q, θ, -, ⟨p, -, rfl⟩, hx⟩
  exact le_localizationAt _ p (jacobianMinors_subset_adjoin δ θ D hx)

theorem spanIn_jacobianIdeal {e : ℕ} (δ : Fin e → Derivation ℤ k k) (D : ℕ) (R : Subalgebra k K) :
    spanIn R (jacobianIdeal δ D R) = jacobianIdeal δ D R := by
  show ((Submodule.span R ((Submodule.span R _ : Submodule R K) : Set K) : Submodule R K) : Set K) = _
  rw [Submodule.span_eq]
  rfl

private theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    Desingularization.LogResolution.BirationalAlgebra.LogCharts.laurentMonomial e (a + b) = Desingularization.LogResolution.BirationalAlgebra.LogCharts.laurentMonomial e a * Desingularization.LogResolution.BirationalAlgebra.LogCharts.laurentMonomial e b := by
  unfold Desingularization.LogResolution.BirationalAlgebra.LogCharts.laurentMonomial
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.add_apply, zpow_add]

private theorem laurentMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) (n : ℕ) :
    Desingularization.LogResolution.BirationalAlgebra.LogCharts.laurentMonomial e (n • a) = Desingularization.LogResolution.BirationalAlgebra.LogCharts.laurentMonomial e a ^ n := by
  induction n with
  | zero => simp [Desingularization.LogResolution.BirationalAlgebra.LogCharts.laurentMonomial]
  | succ n ih => rw [succ_nsmul, laurentMonomial_add, ih, pow_succ]

theorem laurentMonomial_mem_subalgebra {R : Subalgebra k K} {πR : Set K} (C : LogCoordinatesFFinite R πR) {a : Fin C.r → ℤ} (ha : a ∈ C.Q) :
    Desingularization.LogResolution.BirationalAlgebra.LogCharts.laurentMonomial C.e a ∈ R := by
  by_cases h0 : a = 0
  · subst h0
    simp [Desingularization.LogResolution.BirationalAlgebra.LogCharts.laurentMonomial, R.one_mem]
  · have hmem : Desingularization.LogResolution.BirationalAlgebra.LogCharts.laurentMonomial C.e a ∈ Desingularization.LogRegularModels.nonUnits R := by
      rw [C.maxl]
      exact Submodule.subset_span (Or.inl ⟨a, ha, h0, rfl⟩)
    exact hmem.1

theorem laurentMonomial_mem_monomials (π : IdealSheaf k K) (R : Subalgebra k K) (hπ : π R ⊆ R) (C : LogCoordinatesFFinite R (π R))
    {a : Fin C.r → ℤ} (ha : a ∈ C.Q) : Desingularization.LogResolution.BirationalAlgebra.LogCharts.laurentMonomial C.e a ∈ monomials π R := by
  refine ⟨laurentMonomial_mem_subalgebra C ha, Units.ne_zero _, ?_⟩
  obtain ⟨a₀, ha₀, hdom, hrad⟩ := C.bdry
  intro f hf
  have hf1 : f ∈ Desingularization.LogRegularModels.radical R (π R) := ⟨hπ hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  rw [hrad] at hf1
  obtain ⟨hfR, n, hn⟩ := hf1
  obtain ⟨m, hm⟩ := hdom a ha
  refine ⟨hfR, n * m, ?_⟩
  have hn' : f ^ n ∈ Submodule.span R {Desingularization.LogResolution.BirationalAlgebra.LogCharts.laurentMonomial C.e a₀} := hn
  rw [Submodule.mem_span_singleton] at hn'
  obtain ⟨t, ht⟩ := hn'
  have hsplit : Desingularization.LogResolution.BirationalAlgebra.LogCharts.laurentMonomial C.e a₀ ^ m = Desingularization.LogResolution.BirationalAlgebra.LogCharts.laurentMonomial C.e (m • a₀ - a) * Desingularization.LogResolution.BirationalAlgebra.LogCharts.laurentMonomial C.e a := by
    rw [← laurentMonomial_nsmul, ← laurentMonomial_add, sub_add_cancel]
  show f ^ (n * m) ∈ Submodule.span R {Desingularization.LogResolution.BirationalAlgebra.LogCharts.laurentMonomial C.e a}
  rw [Submodule.mem_span_singleton]
  refine ⟨t ^ m * ⟨_, laurentMonomial_mem_subalgebra C hm⟩, ?_⟩
  rw [pow_mul, ← ht]
  simp only [Subalgebra.smul_def, smul_eq_mul, Subalgebra.coe_mul, Subalgebra.coe_pow]
  rw [mul_pow, hsplit]
  ring

end

theorem jacobianIdealMonomialAtGood_of_taylorMapPreserves [Desingularization.LogResolution.FFiniteCharPos k] (hK : TaylorMapPreservesJacobianIdeal k) : JacobianIdealMonomialAtGood k := by
  intro K _ _ e s δ D hG j F R hR hgood
  obtain ⟨C⟩ := hgood
  obtain ⟨⟨S, -, -, hS, hX⟩, -⟩ := F.var
  have hR' := hR
  rw [hX] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  have hpt : Desingularization.LogResolution.BirationalAlgebra.IsPoint R := ⟨A, hS A hA, hRA⟩
  have hπ : F.π R ⊆ R := by
    obtain ⟨T, -, hTA, -, hT⟩ := F.idl A (hS A hA) (fun R' hR' => by
      rw [hX]; exact Set.mem_biUnion hA hR')
    rw [hT R hRA]
    apply spanIn_subset
    obtain ⟨p, -, rfl⟩ := hRA
    exact fun x hx => le_localizationAt A p (hTA hx)
  obtain ⟨τ, h0, hT, hkeep⟩ :=
    (Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.GoodPointProperties.taylorMapExistsUnique k K F.π R hpt (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.ReductionToFFinite.forgetExpChar C)).1 1
  have hkR : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.Preserves τ R := hkeep R.one_mem
  have hJ := hK hG τ h0 R hkR
  have hML := Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.GoodPointProperties.taylorStableIdealIsMonomial k K F.π R hpt (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.ReductionToFFinite.forgetExpChar C) τ (jacobianIdeal δ D R) h0 hT
    (jacobianIdeal_subset δ D R) (spanIn_jacobianIdeal δ D R) hJ
  unfold IsMonomialIdeal
  apply Set.Subset.antisymm
  · intro x hx
    rw [hML] at hx
    refine Submodule.span_mono ?_ hx
    rintro m ⟨hmI, a, ha, rfl⟩
    exact ⟨hmI, laurentMonomial_mem_monomials F.π R hπ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.ReductionToFFinite.forgetExpChar C) ha⟩
  · intro x hx
    rw [← spanIn_jacobianIdeal δ D R]
    exact Submodule.span_mono Set.inter_subset_left hx

theorem jacobianIdealMonomialAtGood [Desingularization.LogResolution.FFiniteCharPos k] : JacobianIdealMonomialAtGood k :=
  jacobianIdealMonomialAtGood_of_taylorMapPreserves k (fun hG => Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianIdealStability.preserves_jacobianIdeal_of_preserves hG)

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.MonomialJacobianIdeal
