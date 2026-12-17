import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u w

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (V : PerfectCompleteValuation p O)

noncomputable def constantCoeffAlgHom (n : ℕ) : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O :=
  { MvPowerSeries.constantCoeff (σ := Fin n) (R := WittVector p O) with
    commutes' := fun a => by
      show MvPowerSeries.constantCoeff _ = a
      rw [MvPowerSeries.algebraMap_apply]; simp }

theorem constantCoeffAlgHom_apply {n : ℕ} (f : MvPowerSeries (Fin n) (WittVector p O)) :
    constantCoeffAlgHom (p := p) (O := O) n f = MvPowerSeries.constantCoeff f := rfl

theorem isOpenUnitBallPoint_constantCoeffAlgHom (n : ℕ) : IsOpenUnitBallPoint V (0 : Fin n → O) (constantCoeffAlgHom n) := by
  refine ⟨fun i => by simp, fun i => ?_⟩
  rw [constantCoeffAlgHom_apply]; simp

theorem untiltNorm_congr_of_span_eq {ξ ξ' : WittVector p O} (h : Ideal.span {ξ} = Ideal.span {ξ'}) (x : WittVector p O) :
    untiltNorm V ξ x = untiltNorm V ξ' x := by
  unfold untiltNorm
  have : ∀ c : O, Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) =
      Ideal.span ({WittVector.teichmuller p c, ξ'} : Set (WittVector p O)) := by
    intro c
    rw [Set.insert_eq, Set.insert_eq, Ideal.span_union, Ideal.span_union, h]
  simp_rw [this]
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (V : PerfectCompleteValuation p O)

theorem untiltNorm_prod {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {ι : Type*} (s : Finset ι) (f : ι → WittVector p O) :
    untiltNorm V ξ (∏ i ∈ s, f i) = ∏ i ∈ s, untiltNorm V ξ (f i) := by
  classical
  have UN := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  induction s using Finset.induction_on with
  | empty => simpa using UN.2.2.2.2.2.2.2.2.2.1 1 isUnit_one
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, UN.2.1, ih]

theorem untiltNorm_pow {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x : WittVector p O) (m : ℕ) :
    untiltNorm V ξ (x ^ m) = untiltNorm V ξ x ^ m := by
  have h := untiltNorm_prod V hξ (Finset.range m) (fun _ => x)
  simpa using h

theorem untiltNorm_neg {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x : WittVector p O) :
    untiltNorm V ξ (-x) = untiltNorm V ξ x := by
  have UN := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  rw [neg_eq_neg_one_mul, UN.2.1, UN.2.2.2.2.2.2.2.2.2.1 _ isUnit_one.neg, one_mul]

theorem untiltNorm_eq_of_untiltNorm_sub_lt {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {a b : WittVector p O}
    (h : untiltNorm V ξ (a - b) < untiltNorm V ξ b) :
    untiltNorm V ξ a = untiltNorm V ξ b := by
  have UN := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  have h1 : untiltNorm V ξ a ≤ untiltNorm V ξ b := by
    have := UN.2.2.1 (a - b) b
    rw [sub_add_cancel] at this
    exact this.trans (max_le h.le le_rfl)
  have h2 : untiltNorm V ξ b ≤ max (untiltNorm V ξ (b - a)) (untiltNorm V ξ a) := by
    have := UN.2.2.1 (b - a) a; rwa [sub_add_cancel] at this
  rw [← neg_sub, untiltNorm_neg V hξ] at h2
  rcases le_max_iff.1 h2 with h3 | h3
  · exact absurd (lt_of_lt_of_le h h3) (lt_irrefl _)
  · exact le_antisymm h1 h3
end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma
