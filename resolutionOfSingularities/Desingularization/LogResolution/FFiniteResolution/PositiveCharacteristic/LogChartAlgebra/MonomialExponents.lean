import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.MonoidSaturation
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.RadicalSpanIn
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.BoundaryComponentDvr
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogBlowupPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.GradedCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem laurentMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (n : ℕ) (a : Fin r → ℤ) : laurentMonomial e (n • a) = laurentMonomial e a ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact laurentMonomial_zero e
  | succ n ih => rw [succ_nsmul, laurentMonomial_add, ih, pow_succ]

def monomialExponents {r : ℕ} (e : Fin r → Kˣ) (D : Subalgebra k K) : AddSubmonoid (Fin r → ℤ) where
  carrier := {a | laurentMonomial e a ∈ D}
  zero_mem' := by show laurentMonomial e 0 ∈ D; rw [laurentMonomial_zero]; exact D.one_mem
  add_mem' := by
    intro a b ha hb
    show laurentMonomial e (a + b) ∈ D
    rw [laurentMonomial_add]; exact D.mul_mem ha hb

theorem mem_monomialExponents_iff {r : ℕ} {e : Fin r → Kˣ} {D : Subalgebra k K} {a : Fin r → ℤ} :
    a ∈ monomialExponents e D ↔ laurentMonomial e a ∈ D := Iff.rfl

theorem isIntegral_of_mem (D : Subalgebra k K) {x : K} (hx : x ∈ D) : IsIntegral D x :=
  isIntegral_algebraMap (R := D) (A := K) (x := (⟨x, hx⟩ : D))

theorem isIntegral_laurentMonomial_of_mem_saturation {r : ℕ} {D : Subalgebra k K} {e : Fin r → Kˣ} {M : AddSubmonoid (Fin r → ℤ)}
    (hM : M ≤ monomialExponents e D) {a : Fin r → ℤ} (ha : a ∈ saturation M) : IsIntegral D (laurentMonomial e a) := by
  obtain ⟨n, hn, hna⟩ := ha
  have h1 : IsIntegral D (laurentMonomial e a ^ n) := by
    rw [← laurentMonomial_nsmul]; exact isIntegral_of_mem D (hM hna)
  exact IsIntegral.of_pow hn h1

theorem le_normalization (D : Subalgebra k K) : D ≤ GlobalPresentations.normalization D :=
  fun _ hx => Algebra.subset_adjoin (isIntegral_of_mem D hx)

theorem spanIn_subset (R : Subalgebra k K) {X : Set K} (hX : X ⊆ R) : spanIn R X ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hX hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx => rw [Subalgebra.smul_def]; exact R.mul_mem a.2 hx

def ofRadicalEq {R : Subalgebra k K} {πR πR' : Set K} (C : LogCoordinates R πR) (h : radicalIn R πR = radicalIn R πR') :
    LogCoordinates R πR' :=
  { C with bdry := (by obtain ⟨a, ha, h1, h2⟩ := C.bdry; exact ⟨a, ha, h1, h.symm.trans h2⟩) }

theorem radicalIn_eq_radicalIn_singleton_of_le {π : IdealSheaf k K} {R S : Subalgebra k K} {m : K} (hRS : R ≤ S) (hπR : π R ⊆ R)
    (h1 : ∀ f ∈ π R, f ∈ π S) (h2 : π S ⊆ spanIn S (π R)) (hm : m ∈ R) (h : radicalIn R (π R) = radicalIn R {m}) :
    radicalIn S (π S) = radicalIn S {m} := by
  have hπRS : π R ⊆ (S : Set K) := fun x hx => hRS (hπR hx)
  have hπS : π S ⊆ (S : Set K) := h2.trans (spanIn_subset S hπRS)
  have hmS : ({m} : Set K) ⊆ S := by
    intro x hx; rw [Set.mem_singleton_iff.1 hx]; exact hRS hm
  apply radicalIn_eq_of_mem hπS hmS
  · intro t ht
    have hR : π R ⊆ radicalIn S {m} := by
      intro f hf
      have : f ∈ radicalIn R (π R) := ToricModels.BoundaryComponents.subset_radicalIn hπR hf
      rw [h] at this
      exact ToricModels.BoundaryComponents.radicalIn_subset_of_le hRS _ this
    exact ToricModels.BoundaryComponents.spanIn_subset_radicalIn hR (h2 ht)
  · intro t ht
    rw [Set.mem_singleton_iff.1 ht]
    have : m ∈ radicalIn R (π R) := by
      rw [h]; exact ToricModels.BoundaryComponents.subset_radicalIn (by intro x hx; rw [Set.mem_singleton_iff.1 hx]; exact hm) rfl
    obtain ⟨_, N, hN⟩ := this
    refine ⟨hRS hm, N, ?_⟩
    have := ToricModels.BoundaryComponents.spanIn_subset_of_le hRS _ hN
    exact Submodule.span_mono h1 this

theorem le_of_mem_spec_of_dominates (hB : SubalgebraSpecProperties k) {A R R' S : Subalgebra k K} (hRA : R ∈ spec A) (hAR' : A ≤ R') (hRS : R ≤ S)
    (hdom : Dominates S R') : R ≤ R' := by
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := (hB.spec_iff.1 hRA).2.2 x hx
  have hbS : IsUnitIn S b := ToricModels.BoundaryComponents.isUnitIn_of_le hRS hbu
  have hbR' : IsUnitIn R' b := by
    by_contra hc
    exact (hdom.2 ⟨hAR' hb, hc⟩).2 hbS
  rw [div_eq_mul_inv]; exact R'.mul_mem (hAR' ha) hbR'.2.2

theorem mem_spec_of_mem_spec_normalization (hB : SubalgebraSpecProperties k) {A' D S : Subalgebra k K} (hA' : IsAffineChart A') (hS : S ∈ spec (GlobalPresentations.normalization D))
    (hA'B : A' ≤ GlobalPresentations.normalization D) (hDR : ∀ R', R' ∈ spec A' → Dominates S R' → D ≤ R') : S ∈ spec A' := by
  have hSl : IsLocalSubalgebra S := (hB.spec_iff.1 hS).1
  have hBS : GlobalPresentations.normalization D ≤ S := le_of_mem_spec hB hS
  obtain ⟨R', ⟨hR'A', hdom⟩, -⟩ := hB.centre hSl (hA'B.trans hBS)
  have hN : IsNormal R' := (hB.pt ⟨A', hA', hR'A'⟩).2.1
  have hDR' : D ≤ R' := hDR R' hR'A' hdom
  have hBR' : GlobalPresentations.normalization D ≤ R' := by
    apply Algebra.adjoin_le
    intro x hx
    apply hN x
    rw [hB.normal_val]
    intro O hO hR'O
    exact hB.normal_val.1 hx O hO (hDR'.trans hR'O)
  have hR'B : R' ∈ spec (GlobalPresentations.normalization D) := hB.mid hR'A' hA'B hBR'
  obtain ⟨R0, -, huniq⟩ := hB.centre hSl hBS
  have e1 : R' = R0 := huniq R' ⟨hR'B, hdom⟩
  have e2 : S = R0 := huniq S ⟨hS, le_rfl, fun _ hx => hx⟩
  rw [e2, ← e1]; exact hR'A'
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogBlowupPoints
