import Desingularization.CommutativeAlgebra.Saturation
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartExistence
import Desingularization.SemistableReduction.LogChartAlgebra.BoundaryComponentValuation
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogBlowupPoints
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem laurentMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (n : ℕ) (a : Fin r → ℤ) : laurentMonomial e (n • a) = laurentMonomial e a ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact laurentMonomial_zero e
  | succ n ih => rw [succ_nsmul, laurentMonomial_add, ih, pow_succ]

def monomialSubmonoid {r : ℕ} (e : Fin r → Kˣ) (D : Subalgebra k K) : AddSubmonoid (Fin r → ℤ) where
  carrier := {a | laurentMonomial e a ∈ D}
  zero_mem' := by show laurentMonomial e 0 ∈ D; rw [laurentMonomial_zero]; exact D.one_mem
  add_mem' := by
    intro a b ha hb
    show laurentMonomial e (a + b) ∈ D
    rw [laurentMonomial_add]; exact D.mul_mem ha hb

theorem mem_monomialSubmonoid {r : ℕ} {e : Fin r → Kˣ} {D : Subalgebra k K} {a : Fin r → ℤ} :
    a ∈ monomialSubmonoid e D ↔ laurentMonomial e a ∈ D := Iff.rfl

theorem isIntegral_of_mem (D : Subalgebra k K) {x : K} (hx : x ∈ D) : IsIntegral D x :=
  isIntegral_algebraMap (R := D) (A := K) (x := (⟨x, hx⟩ : D))

theorem isIntegral_laurentMonomial_of_mem_saturation {r : ℕ} {D : Subalgebra k K} {e : Fin r → Kˣ} {M : AddSubmonoid (Fin r → ℤ)}
    (hM : M ≤ monomialSubmonoid e D) {a : Fin r → ℤ} (ha : a ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation M) : IsIntegral D (laurentMonomial e a) := by
  obtain ⟨n, hn, hna⟩ := ha
  have h1 : IsIntegral D (laurentMonomial e a ^ n) := by
    rw [← laurentMonomial_nsmul]; exact isIntegral_of_mem D (hM hna)
  exact IsIntegral.of_pow hn h1

theorem le_normalize (D : Subalgebra k K) : D ≤ Desingularization.LogRegularModels.normalization D :=
  fun _ hx => Algebra.subset_adjoin (isIntegral_of_mem D hx)

theorem spanIn_subset_of_subset (R : Subalgebra k K) {X : Set K} (hX : X ⊆ R) : Desingularization.LogRegularModels.spanIn R X ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hX hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx => rw [Subalgebra.smul_def]; exact R.mul_mem a.2 hx

def logCoordOfRadEq {R : Subalgebra k K} {πR πR' : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) (h : Desingularization.LogRegularModels.radical R πR = Desingularization.LogRegularModels.radical R πR') :
    Desingularization.LogRegularModels.LogCoordinates R πR' :=
  { C with bdry := (by obtain ⟨a, ha, h1, h2⟩ := C.bdry; exact ⟨a, ha, h1, h.symm.trans h2⟩) }

theorem radical_boundary_eq_radical_singleton_of_le {π : Desingularization.LogRegularModels.IdealSheaf k K} {R S : Subalgebra k K} {m : K} (hRS : R ≤ S) (hπR : π R ⊆ R)
    (h1 : ∀ f ∈ π R, f ∈ π S) (h2 : π S ⊆ Desingularization.LogRegularModels.spanIn S (π R)) (hm : m ∈ R) (h : Desingularization.LogRegularModels.radical R (π R) = Desingularization.LogRegularModels.radical R {m}) :
    Desingularization.LogRegularModels.radical S (π S) = Desingularization.LogRegularModels.radical S {m} := by
  have hπRS : π R ⊆ (S : Set K) := fun x hx => hRS (hπR hx)
  have hπS : π S ⊆ (S : Set K) := h2.trans (spanIn_subset_of_subset S hπRS)
  have hmS : ({m} : Set K) ⊆ S := by
    intro x hx; rw [Set.mem_singleton_iff.1 hx]; exact hRS hm
  apply rad_eq_of_mem_rad hπS hmS
  · intro t ht
    have hR : π R ⊆ Desingularization.LogRegularModels.radical S {m} := by
      intro f hf
      have : f ∈ Desingularization.LogRegularModels.radical R (π R) := ToricResolution.MonomialGenerators.subset_radical hπR hf
      rw [h] at this
      exact ToricResolution.MonomialGenerators.radical_subset_of_le hRS _ this
    exact ToricResolution.MonomialGenerators.spanIn_subset_radical hR (h2 ht)
  · intro t ht
    rw [Set.mem_singleton_iff.1 ht]
    have : m ∈ Desingularization.LogRegularModels.radical R (π R) := by
      rw [h]; exact ToricResolution.MonomialGenerators.subset_radical (by intro x hx; rw [Set.mem_singleton_iff.1 hx]; exact hm) rfl
    obtain ⟨_, N, hN⟩ := this
    refine ⟨hRS hm, N, ?_⟩
    have := ToricResolution.MonomialGenerators.spanIn_subset_of_le hRS _ hN
    exact Submodule.span_mono h1 this

theorem le_of_mem_spec_of_dominates (hB : SubalgebraSpectrumProperties k) {A R R' S : Subalgebra k K} (hRA : R ∈ Desingularization.LogRegularModels.spec A) (hAR' : A ≤ R') (hRS : R ≤ S)
    (hdom : Desingularization.LogRegularModels.Dominates S R') : R ≤ R' := by
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := (hB.spec_iff.1 hRA).2.2 x hx
  have hbS : Desingularization.LogRegularModels.IsUnitIn S b := ToricResolution.MonomialGenerators.isUnit_of_le hRS hbu
  have hbR' : Desingularization.LogRegularModels.IsUnitIn R' b := by
    by_contra hc
    exact (hdom.2 ⟨hAR' hb, hc⟩).2 hbS
  rw [div_eq_mul_inv]; exact R'.mul_mem (hAR' ha) hbR'.2.2

theorem mem_spec_of_le_normalize (hB : SubalgebraSpectrumProperties k) {A' D S : Subalgebra k K} (hA' : Desingularization.LogRegularModels.IsAffineChart A') (hS : S ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization D))
    (hA'B : A' ≤ Desingularization.LogRegularModels.normalization D) (hDR : ∀ R', R' ∈ Desingularization.LogRegularModels.spec A' → Desingularization.LogRegularModels.Dominates S R' → D ≤ R') : S ∈ Desingularization.LogRegularModels.spec A' := by
  have hSl : IsLocalSubalgebra S := (hB.spec_iff.1 hS).1
  have hBS : Desingularization.LogRegularModels.normalization D ≤ S := le_of_mem_spec hB hS
  obtain ⟨R', ⟨hR'A', hdom⟩, -⟩ := hB.centre hSl (hA'B.trans hBS)
  have hN : IsNormal R' := (hB.pt ⟨A', hA', hR'A'⟩).2.1
  have hDR' : D ≤ R' := hDR R' hR'A' hdom
  have hBR' : Desingularization.LogRegularModels.normalization D ≤ R' := by
    apply Algebra.adjoin_le
    intro x hx
    apply hN x
    rw [hB.normal_val]
    intro O hO hR'O
    exact hB.normal_val.1 hx O hO (hDR'.trans hR'O)
  have hR'B : R' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization D) := hB.mid hR'A' hA'B hBR'
  obtain ⟨R0, -, huniq⟩ := hB.centre hSl hBS
  have e1 : R' = R0 := huniq R' ⟨hR'B, hdom⟩
  have e2 : S = R0 := huniq S ⟨hS, le_rfl, fun _ hx => hx⟩
  rw [e2, ← e1]; exact hR'A'
end

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogBlowupPoints
