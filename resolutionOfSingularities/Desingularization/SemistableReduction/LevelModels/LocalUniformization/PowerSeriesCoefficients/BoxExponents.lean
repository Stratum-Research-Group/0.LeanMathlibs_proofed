import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SeriesWithCoefficientsIn
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.UnitDeterminant
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.BoxExponents
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isUnit_iff_isUnitIn {z : Subalgebra vk.integer K} (a : z) : IsUnit a ↔ IsUnitIn z (a : K) := by
  constructor
  · intro ha
    obtain ⟨b, hb⟩ := ha.exists_right_inv
    have hb' : (a : K) * (b : K) = 1 := by
      have := congrArg (fun x : z => (x : K)) hb
      simpa using this
    have ha0 : (a : K) ≠ 0 := left_ne_zero_of_mul_eq_one hb'
    refine ⟨a.2, ha0, ?_⟩
    rw [inv_eq_of_mul_eq_one_right hb']
    exact b.2
  · intro h
    exact isUnit_iff_exists_inv.2 ⟨⟨(a : K)⁻¹, h.2.2⟩, Subtype.ext (by simp [mul_inv_cancel₀ h.2.1])⟩

theorem isLocalRing_of_hasCenter {w : SeminormPoint vk K} {z : Subalgebra vk.integer K} (hc : w.HasCenter z) : IsLocalRing z := by
  refine IsLocalRing.of_nonunits_add ?_
  intro a b ha hb
  have ha' : w.v a < 1 := toFun_lt_one_of_not_isUnitIn hc a.2 (fun h => ha ((isUnit_iff_isUnitIn a).2 h))
  have hb' : w.v b < 1 := toFun_lt_one_of_not_isUnitIn hc b.2 (fun h => hb ((isUnit_iff_isUnitIn b).2 h))
  intro hab
  have h1 := toFun_eq_one_of_isUnitIn hc ((isUnit_iff_isUnitIn _).1 hab)
  have h2 := w.add _ (hc.1 a.2) _ (hc.1 b.2)
  simp only [Subalgebra.coe_add] at h1
  rw [h1] at h2
  exact absurd h2 (not_le.2 (max_lt ha' hb'))

noncomputable def boxExponent {ρ D : ℕ} (b : Fin ρ → Fin (D + 1)) : Fin ρ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (b i : ℕ))

theorem boxExponent_apply {ρ D : ℕ} (b : Fin ρ → Fin (D + 1)) (i : Fin ρ) : boxExponent b i = b i := by
  simp [boxExponent]

theorem boxExponent_injective {ρ D : ℕ} {b b' : Fin ρ → Fin (D + 1)} (h : boxExponent b = boxExponent b') : b = b' := by
  funext i
  apply Fin.ext
  have := congrArg (fun α => α i) h
  simpa [boxExponent_apply] using this

theorem exists_boxExponent_eq {ρ D : ℕ} {α : Fin ρ →₀ ℕ} (h : ∀ i, α i ≤ D) :
    ∃ b : Fin ρ → Fin (D + 1), boxExponent b = α :=
  ⟨fun i => ⟨α i, Nat.lt_succ_of_le (h i)⟩, by ext i; simp [boxExponent_apply]⟩

theorem sum_support_eq_sum_boxExponent {ρ D : ℕ} {X : Type*} [AddCommMonoid X] (q : MvPolynomial (Fin ρ) K)
    (f : (Fin ρ →₀ ℕ) → X) (hf : ∀ α, q.coeff α = 0 → f α = 0)
    (hb : ∀ α ∈ q.support, ∀ i, α i ≤ D) :
    ∑ α ∈ q.support, f α = ∑ b : Fin ρ → Fin (D + 1), f (boxExponent b) := by
  classical
  rw [← Finset.sum_image (s := Finset.univ) (g := boxExponent) (fun b _ b' _ h => boxExponent_injective h)]
  refine Finset.sum_subset ?_ ?_
  · intro α hα
    obtain ⟨b, hb'⟩ := exists_boxExponent_eq (hb α hα)
    exact Finset.mem_image.2 ⟨b, Finset.mem_univ _, hb'⟩
  · intro α _ hα
    exact hf α (by simpa [MvPolynomial.mem_support_iff] using hα)

theorem le_of_mem_support_of_degreeOf_le {ρ D : ℕ} (q : MvPolynomial (Fin ρ) K) (hdeg : ∀ i, q.degreeOf i ≤ D) :
    ∀ α ∈ q.support, ∀ i, α i ≤ D :=
  fun α hα i => (MvPolynomial.monomial_le_degreeOf i hα).trans (hdeg i)

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.BoxExponents
