import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CoordinateShiftExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.NonunitNormBound
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SeminormPointLocalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CenterLocalization
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem essFiniteType_of_fg_of_isFractionSubalgebra {A : Subalgebra vk.integer K} (hfg : A.FG) (hfr : IsFractionSubalgebra A) : Algebra.EssFiniteType k K := by
  obtain ⟨s, hs⟩ := hfg
  rw [Algebra.essFiniteType_iff]
  refine ⟨s, fun x => ?_⟩
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfr x
  have hsub : ∀ y ∈ A, y ∈ Algebra.adjoin k (s : Set K) := fun y hy => by
    rw [← hs] at hy
    exact (Algebra.adjoin_le (show (s : Set K) ⊆ ((Algebra.adjoin k (s : Set K)).restrictScalars vk.integer) from
      Algebra.subset_adjoin) : Algebra.adjoin vk.integer (s : Set K) ≤ _) hy
  refine ⟨b, hsub b hb, isUnit_iff_ne_zero.2 hb0, ?_⟩
  rw [div_mul_cancel₀ a hb0]
  exact hsub a ha

theorem isUnitIn_localizationAt_div {A : Subalgebra vk.integer K} {p : Ideal A} (hp : p.IsPrime) {a b : A} (ha : a ∉ p) (hb : b ∉ p) :
    IsUnitIn (localizationAt A p) ((a : K) / b) :=
  ⟨(Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeminormPoints.mem_localizationAt_iff hp).2 ⟨a, b, hb, rfl⟩,
    div_ne_zero (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeminormPoints.coe_ne_zero_of_notMem ha) (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeminormPoints.coe_ne_zero_of_notMem hb),
    (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeminormPoints.mem_localizationAt_iff hp).2 ⟨b, a, ha, by rw [inv_div]⟩⟩

theorem isLocalSubalgebra_localizationAt {A : Subalgebra vk.integer K} {p : Ideal A} (hp : p.IsPrime) : IsLocalSubalgebra (localizationAt A p) := by
  intro x hx
  obtain ⟨a, b, hb, rfl⟩ := (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeminormPoints.mem_localizationAt_iff hp).1 hx
  by_cases ha : a ∈ p
  · right
    have hba : b - a ∉ p := fun h => hb (by simpa using p.add_mem h ha)
    have := isUnitIn_localizationAt_div hp hba hb
    rwa [show (((b - a : A) : K) / b) = 1 - (a : K) / b by
      push_cast; rw [sub_div, div_self (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeminormPoints.coe_ne_zero_of_notMem hb)]] at this
  · exact Or.inl (isUnitIn_localizationAt_div hp ha hb)

theorem localizationAt_le_of_hasCenter {η : SeminormPoint vk K} {A R : Subalgebra vk.integer K} {p : Ideal A} (hp : p.IsPrime)
    (hc : η.HasCenter (localizationAt A p)) (hR : η.HasCenter R) (hAR : A ≤ R) : localizationAt A p ≤ R := by
  unfold localizationAt
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact hAR hx
  · have hbR : (b : K) ∈ R := hAR b.2
    have h1 : ¬ η.v b < 1 := fun h =>
      ((hc.2 _ (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeminormPoints.le_localizationAt A p b.2)).2.1 h) ((Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeminormPoints.isUnitIn_localizationAt_iff hp b).2 hb)
    by_contra hn
    exact h1 ((hR.2 _ hbR).2.2 (fun hu => hn hu.2.2))

theorem nonunitsBoundedAwayFromOne_localizationAt (hML : NormBoundOfNonunitsAtLocalization vk) {η : SeminormPoint vk K} {A : Subalgebra vk.integer K} {p : Ideal A} (hp : p.IsPrime)
    (hR : η.R = ⊤) (hfg : A.FG) (hc : η.HasCenter (localizationAt A p)) : NonunitsBoundedAwayFromOne η (localizationAt A p) :=
  hML η A p hfg hp hc

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CenterLocalization
