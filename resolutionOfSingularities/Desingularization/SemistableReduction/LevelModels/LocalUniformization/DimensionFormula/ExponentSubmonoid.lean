import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.MonoidSaturation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartNearGoodPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.BoundaryComponents
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.SaturatedExponents
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem laurentMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (n : ℕ) (a : Fin r → ℤ) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e (n • a) = Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e a ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.laurentMonomial_zero e
  | succ n ih => rw [succ_nsmul, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.laurentMonomial_add, ih, pow_succ]

def exponentSubmonoid {r : ℕ} (e : Fin r → Kˣ) (D : Subalgebra vk.integer K) : AddSubmonoid (Fin r → ℤ) where
  carrier := {a | laurentMonomial e a ∈ D}
  zero_mem' := by show Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e 0 ∈ D; rw [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.laurentMonomial_zero]; exact D.one_mem
  add_mem' := by
    intro a b ha hb
    show Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e (a + b) ∈ D
    rw [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.laurentMonomial_add]; exact D.mul_mem ha hb

theorem mem_exponentSubmonoid {r : ℕ} {e : Fin r → Kˣ} {D : Subalgebra vk.integer K} {a : Fin r → ℤ} :
    a ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.SaturatedExponents.exponentSubmonoid e D ↔ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e a ∈ D := Iff.rfl

theorem isIntegral_of_mem (D : Subalgebra vk.integer K) {x : K} (hx : x ∈ D) : IsIntegral D x :=
  isIntegral_algebraMap (R := D) (A := K) (x := (⟨x, hx⟩ : D))

theorem isIntegral_laurentMonomial_of_mem_saturation {r : ℕ} {D : Subalgebra vk.integer K} {e : Fin r → Kˣ} {M : AddSubmonoid (Fin r → ℤ)}
    (hM : M ≤ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.SaturatedExponents.exponentSubmonoid e D) {a : Fin r → ℤ} (ha : a ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.SaturatedExponents.saturation M) : IsIntegral D (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e a) := by
  obtain ⟨n, hn, hna⟩ := ha
  have h1 : IsIntegral D (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e a ^ n) := by
    rw [← Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.SaturatedExponents.laurentMonomial_nsmul]; exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.SaturatedExponents.isIntegral_of_mem D (hM hna)
  exact IsIntegral.of_pow hn h1

theorem le_normalization (D : Subalgebra vk.integer K) : D ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization D :=
  fun _ hx => Algebra.subset_adjoin (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.SaturatedExponents.isIntegral_of_mem D hx)

theorem span_subset_of_subset (R : Subalgebra vk.integer K) {X : Set K} (hX : X ⊆ R) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R X ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hX hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx => rw [Subalgebra.smul_def]; exact R.mul_mem a.2 hx

def logCoordOfRadicalEq {R : Subalgebra vk.integer K} {πR πR' : Set K} (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR) (h : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R πR = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R πR') :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR' :=
  { C with bdry := (by obtain ⟨a, ha, h1, h2⟩ := C.bdry; exact ⟨a, ha, h1, h.symm.trans h2⟩) }

theorem radical_eq_radical_singleton_of_le {π : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K} {R S : Subalgebra vk.integer K} {m : K} (hRS : R ≤ S) (hπR : π R ⊆ R)
    (h1 : ∀ f ∈ π R, f ∈ π S) (h2 : π S ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S (π R)) (hm : m ∈ R) (h : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R (π R) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R {m}) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical S (π S) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical S {m} := by
  have hπRS : π R ⊆ (S : Set K) := fun x hx => hRS (hπR hx)
  have hπS : π S ⊆ (S : Set K) := h2.trans (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.SaturatedExponents.span_subset_of_subset S hπRS)
  have hmS : ({m} : Set K) ⊆ S := by
    intro x hx; rw [Set.mem_singleton_iff.1 hx]; exact hRS hm
  apply Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.radical_eq_of_mem_radical hπS hmS
  · intro t ht
    have hR : π R ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical S {m} := by
      intro f hf
      have : f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R (π R) := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialGenerators.subset_radical hπR hf
      rw [h] at this
      exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialGenerators.radical_subset_of_le hRS _ this
    exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialGenerators.span_subset_radical hR (h2 ht)
  · intro t ht
    rw [Set.mem_singleton_iff.1 ht]
    have : m ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R (π R) := by
      rw [h]; exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialGenerators.subset_radical (by intro x hx; rw [Set.mem_singleton_iff.1 hx]; exact hm) rfl
    obtain ⟨_, N, hN⟩ := this
    refine ⟨hRS hm, N, ?_⟩
    have := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialGenerators.span_subset_of_le hRS _ hN
    exact Submodule.span_mono h1 this

theorem le_of_dominates_of_mem_spec (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) {A R R' S : Subalgebra vk.integer K} (hRA : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) (hAR' : A ≤ R') (hRS : R ≤ S)
    (hdom : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates S R') : R ≤ R' := by
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := (hB.spec_iff.1 hRA).2.2 x hx
  have hbS : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S b := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialGenerators.isUnitIn_of_le hRS hbu
  have hbR' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R' b := by
    by_contra hc
    exact (hdom.2 ⟨hAR' hb, hc⟩).2 hbS
  rw [div_eq_mul_inv]; exact R'.mul_mem (hAR' ha) hbR'.2.2

theorem mem_spec_of_le_normalization (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) {A' D S : Subalgebra vk.integer K} (hA' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A') (hS : S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization D))
    (hA'B : A' ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization D) (hDR : ∀ R', R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A' → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates S R' → D ≤ R') : S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A' := by
  have hSl : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra S := (hB.spec_iff.1 hS).1
  have hBS : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization D ≤ S := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.le_of_mem_spec hB hS
  obtain ⟨R', ⟨hR'A', hdom⟩, -⟩ := hB.centre hSl (hA'B.trans hBS)
  have hN : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsNormal R' := (hB.pt ⟨A', hA', hR'A'⟩).2.1
  have hDR' : D ≤ R' := hDR R' hR'A' hdom
  have hBR' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization D ≤ R' := by
    apply Algebra.adjoin_le
    intro x hx
    apply hN x
    rw [hB.normal_val]
    intro O hO hR'O
    exact hB.normal_val.1 hx O hO (hDR'.trans hR'O)
  have hR'B : R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization D) := hB.mid hR'A' hA'B hBR'
  obtain ⟨R0, -, huniq⟩ := hB.centre hSl hBS
  have e1 : R' = R0 := huniq R' ⟨hR'B, hdom⟩
  have e2 : S = R0 := huniq S ⟨hS, le_rfl, fun _ hx => hx⟩
  rw [e2, ← e1]; exact hR'A'
end

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.SaturatedExponents
