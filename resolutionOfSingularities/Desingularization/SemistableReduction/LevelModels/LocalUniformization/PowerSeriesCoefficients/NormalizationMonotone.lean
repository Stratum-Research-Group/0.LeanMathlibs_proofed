import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.DominanceAndUnits
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedAdjoinedUnits
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

lemma isIntegral_of_le (hB : SpecLocalizationProperties vk) {X Y : Subalgebra vk.integer K} (h : X ≤ Y) {x : K} (hx : IsIntegral X x) :
    IsIntegral Y x := by
  rw [hB.normal_val] at hx ⊢
  exact fun O hO hYO => hx O hO (h.trans hYO)

lemma normalization_le (hB : SpecLocalizationProperties vk) {X L : Subalgebra vk.integer K} (hL : IsNormal L) (h : X ≤ L) :
    GlobalPrincipalization.normalization X ≤ L := by
  refine Algebra.adjoin_le ?_
  intro x hx
  exact hL x (isIntegral_of_le hB h hx)

lemma normalization_mono (hB : SpecLocalizationProperties vk) {X Y : Subalgebra vk.integer K} (h : X ≤ Y) :
    GlobalPrincipalization.normalization X ≤ GlobalPrincipalization.normalization Y := by
  refine Algebra.adjoin_le ?_
  intro x hx
  exact Algebra.subset_adjoin (isIntegral_of_le hB h hx)

lemma isNormal_normalization (hB : SpecLocalizationProperties vk) (X : Subalgebra vk.integer K) : IsNormal (GlobalPrincipalization.normalization X) := by
  intro x hx
  apply Algebra.subset_adjoin
  show IsIntegral X x
  rw [hB.normal_val] at hx ⊢
  intro O hO hXO
  apply hx O hO
  refine Algebra.adjoin_le ?_
  intro y hy
  have hy' : IsIntegral X y := hy
  rw [hB.normal_val] at hy'
  exact hy' O hO hXO

lemma normalization_eq_self (hB : SpecLocalizationProperties vk) {C : Subalgebra vk.integer K} (hC : IsNormal C) : GlobalPrincipalization.normalization C = C :=
  le_antisymm (normalization_le hB hC le_rfl) (le_normalization C)

lemma isUnitIn_of_dominates {R' L : Subalgebra vk.integer K} (hd : Dominates R' L) {b : K} (hb : b ∈ L) (hu : IsUnitIn R' b) :
    IsUnitIn L b := by
  by_contra hn
  exact (hd.2 ⟨hb, hn⟩).2 hu

lemma le_of_mem_spec_of_dominates (hB : SpecLocalizationProperties vk) {A R R' L : Subalgebra vk.integer K} (hR : R ∈ spec A) (hAL : A ≤ L)
    (hd : Dominates R' L) (hRR' : R ≤ R') : R ≤ L := by
  obtain ⟨-, -, hfr⟩ := hB.spec_iff.mp hR
  intro x hx
  obtain ⟨a, ha, b, hb, hU, rfl⟩ := hfr x hx
  have hU' : IsUnitIn R' b := ⟨hRR' hU.1, hU.2.1, hRR' hU.2.2⟩
  have hUL := isUnitIn_of_dominates hd (hAL hb) hU'
  rw [div_eq_mul_inv]
  exact L.mul_mem (hAL ha) hUL.2.2

lemma mem_of_pow_mem {L : Subalgebra vk.integer K} (hL : IsNormal L) {x : K} {n : ℕ} (hn : 0 < n) (h : x ^ n ∈ L) : x ∈ L := by
  apply hL
  have hI : IsIntegral L (x ^ n) := isIntegral_algebraMap (R := L) (A := K) (x := ⟨_, h⟩)
  exact IsIntegral.of_pow hn hI

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedAdjoinedUnits
