import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.WeightZeroSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousLogCoordinates
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsHomogeneousLogCoord Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'} {E : Subalgebra vk.integer K'}

theorem hasWeight_mul_of_hasWeight_zero {l : ℤ} {c x : K'} (hc : HasWeight i μ 0 c) (hx : HasWeight i μ l x) : HasWeight i μ l (c * x) := by
  obtain ⟨g, rfl⟩ := hc
  obtain ⟨g', rfl⟩ := hx
  exact ⟨g * g', by rw [map_mul, zpow_zero]; ring⟩

variable (i μ) in
def weightSubmodule (R' : Subalgebra vk.integer K') (l : ℤ) : Submodule (weightZeroSubalgebra i R') K' where
  carrier := {f | f ∈ R' ∧ HasWeight i μ l f}
  add_mem' := fun ha hb => ⟨R'.add_mem ha.1 hb.1, hasWeight_add i ha.2 hb.2⟩
  zero_mem' := ⟨R'.zero_mem, hasWeight_zero i l⟩
  smul_mem' := fun c x hx => by
    rw [Subalgebra.smul_def]
    exact ⟨R'.mul_mem (weightZeroSubalgebra_le R' c.2) hx.1, hasWeight_mul_of_hasWeight_zero ((mem_weightZeroSubalgebra (μ := μ)).1 c.2).2 hx.2⟩

theorem exists_isUnitIn_weight_generator (hμ : μ ≠ 0) (R' : Subalgebra vk.integer K') : ∃ (lam : ℤ) (ν : K'), IsUnitIn R' ν ∧ HasWeight i μ lam ν ∧
    ∀ a w, IsUnitIn R' a → HasWeight i μ w a → ∃ n : ℤ, w = n * lam := by
  let L : AddSubgroup ℤ :=
    { carrier := {w | ∃ a, IsUnitIn R' a ∧ HasWeight i μ w a}
      zero_mem' := ⟨1, isUnitIn_one R', hasWeight_one i⟩
      add_mem' := fun ⟨a, ha, hwa⟩ ⟨b, hb, hwb⟩ => ⟨a * b, isUnitIn_mul ha hb, hasWeight_mul i hμ hwa hwb⟩
      neg_mem' := fun ⟨a, ha, hwa⟩ => ⟨a⁻¹, isUnitIn_inv ha, hasWeight_inv i hwa⟩ }
  obtain ⟨lam, hL⟩ := L.isAddCyclic.exists_zsmul_surjective
  obtain ⟨ν, hν, hνw⟩ := lam.2
  refine ⟨lam, ν, hν, hνw, fun a w ha hw => ?_⟩
  obtain ⟨n, hn⟩ := hL ⟨w, a, ha, hw⟩
  exact ⟨n, (congrArg Subtype.val hn).symm⟩

theorem exists_weightZero_mul_zpow_of_isUnitIn {R' : Subalgebra vk.integer K'} {lam : ℤ} {ν : K'} (hμ : μ ≠ 0) (hν : IsUnitIn R' ν) (hνw : HasWeight i μ lam ν)
    (hL : ∀ a w, IsUnitIn R' a → HasWeight i μ w a → ∃ n : ℤ, w = n * lam) {a : K'} {w : ℤ} (ha : IsUnitIn R' a)
    (hw : HasWeight i μ w a) : ∃ n : ℤ, w = n * lam ∧ a * ν ^ (-n) ∈ weightZeroSubalgebra i R' ∧ a = a * ν ^ (-n) * ν ^ n := by
  obtain ⟨n, rfl⟩ := hL a w ha hw
  refine ⟨n, rfl, (mem_weightZeroSubalgebra (μ := μ)).2 ⟨R'.mul_mem ha.1 (WeightGenerators.zpow_mem_of_isUnitIn hν _), ?_⟩, ?_⟩
  · have := hasWeight_mul i hμ hw (hasWeight_zpow i hμ hνw (-n))
    convert this using 1; ring
  · rw [mul_assoc, ← zpow_add₀ hν.2.1, neg_add_cancel, zpow_zero, mul_one]

theorem weightSubmodule_fg (hb : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (hGL : InvariantChartComapIsChart vk) (ht : Transcendental i.fieldRange μ)
    (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) {M : ℕ} (hM : 0 < M) (hE : GlobalPrincipalization.IsAffineChart E)
    (hinv : IsWeightInvariant i μ E) {c : K} (hu : IsUnitIn E (μ ^ M * i c)) {R' : Subalgebra vk.integer K'} (hR : R' ∈ spec E) (l : ℤ) :
    (weightSubmodule i μ R' l).FG := by
  classical
  obtain ⟨-, hcl2, -, -⟩ := hGL K K' i μ E M c ht htop hM hE hinv hu
  obtain ⟨S, hSf, hSE, hSw, hSspan⟩ := hcl2 l
  have hle : E ≤ R' := (hb.spec_iff.1 hR).2.1
  refine ⟨hSf.toFinset, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro s hs
    rw [Set.Finite.coe_toFinset] at hs
    exact ⟨hle (hSE hs), hSw s hs⟩
  · intro f hf
    have h1 : f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R' S := by
      rw [← hSspan R' hR]; exact subset_span _ _ hf
    have h2 := mem_span_weightZeroSubalgebra_of_mem_span hb hG ht htop hinv hR (fun s hs => ⟨l, hSw s hs⟩) hf.2 h1
    rw [Set.Finite.coe_toFinset]
    refine Submodule.span_le.2 ?_ h2
    rintro z ⟨s, hs, a, ha, hah, hz, rfl⟩
    by_cases h0 : a * s = 0
    · rw [h0]; exact Submodule.zero_mem _
    · have hw0 : HasWeight i μ (l - l) a := hasWeight_sub_of_mul i ht (by rwa [mul_comm]) (hSw s hs) (by rwa [mul_comm]) hah
      rw [sub_self] at hw0
      have haA : a ∈ weightZeroSubalgebra i R' := (mem_weightZeroSubalgebra (μ := μ)).2 ⟨ha, hw0⟩
      have := Submodule.smul_mem (Submodule.span (weightZeroSubalgebra i R') S) (⟨a, haA⟩ : weightZeroSubalgebra i R') (Submodule.subset_span hs)
      rwa [Subalgebra.smul_def] at this

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousLogCoordinates
