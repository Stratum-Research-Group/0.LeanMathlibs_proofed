import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.UnitFaceAndNormalityDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  unfold laurentMonomial
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 2; funext i; rw [Pi.add_apply, zpow_add]

theorem laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by
  unfold laurentMonomial; simp

theorem laurentMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e a ≠ 0 := by
  unfold laurentMonomial; exact Units.ne_zero _

theorem laurentMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (n : ℕ) (a : Fin r → ℤ) : laurentMonomial e (n • a) = laurentMonomial e a ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact laurentMonomial_zero e
  | succ n ih => rw [succ_nsmul, laurentMonomial_add, ih, pow_succ]

def monomialExponents {r : ℕ} (e : Fin r → Kˣ) (D : Subalgebra vk.integer K) : AddSubmonoid (Fin r → ℤ) where
  carrier := {a | laurentMonomial e a ∈ D}
  zero_mem' := by show laurentMonomial e 0 ∈ D; rw [laurentMonomial_zero]; exact D.one_mem
  add_mem' := by
    intro a b ha hb
    show laurentMonomial e (a + b) ∈ D
    rw [laurentMonomial_add]; exact D.mul_mem ha hb

theorem isIntegral_of_mem (D : Subalgebra vk.integer K) {x : K} (hx : x ∈ D) : IsIntegral D x :=
  isIntegral_algebraMap (R := D) (A := K) (x := (⟨x, hx⟩ : D))

theorem le_normalize (D : Subalgebra vk.integer K) : D ≤ GlobalPrincipalization.normalization D :=
  fun _ hx => Algebra.subset_adjoin (isIntegral_of_mem D hx)

theorem span_subset_of_subset (R : Subalgebra vk.integer K) {X : Set K} (hX : X ⊆ R) : span R X ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hX hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx => rw [Subalgebra.smul_def]; exact R.mul_mem a.2 hx

theorem span_span (R : Subalgebra vk.integer K) (X : Set K) : span R (span R X) = span R X := by
  unfold span; rw [Submodule.span_eq]

theorem mem_span_singleton {R : Subalgebra vk.integer K} {m x : K} : x ∈ span R {m} ↔ ∃ r ∈ R, x = r * m := by
  unfold span
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

theorem le_of_mem_spec (hB : SpecLocalizationProperties vk) {A R : Subalgebra vk.integer K} (h : R ∈ spec A) : A ≤ R := (hB.spec_iff.1 h).2.1

def ofRadicalEq {R : Subalgebra vk.integer K} {πR πR' : Set K} (C : LogCoordinates R πR) (h : radical R πR = radical R πR') :
    LogCoordinates R πR' :=
  { C with bdry := (by obtain ⟨a, ha, h1, h2⟩ := C.bdry; exact ⟨a, ha, h1, h.symm.trans h2⟩) }

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood
