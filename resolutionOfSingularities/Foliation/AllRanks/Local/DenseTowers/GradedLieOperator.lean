import Foliation.AllRanks.Local.DenseTowers.LieDerivativeEstimates
import Foliation.AllRanks.Local.DenseTowers.SplittingFieldsInThickTower
import Foliation.Curves.Local.ThickTowers.GradedLieOperator

open Foliation.Curves.Local.Derivations Foliation.Curves.Local.ThickTowers

universe u

namespace Foliation.AllRanks.Local.DenseTowers

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem exists_unique_gradedLieOperator (F : MonomialFrame K) (S : CyclicBlockSetting K) : GradedOperatorExistsUnique F S := by
  intro hS C m hSj
  classical
  have hB := hSj.1
  have hD : S.splitDerivation ∈ Curves.Local.Derivations.boundedDerivations k Ω := hS.splitting_mem_boundedDerivations
  have hDL : ∀ x ∈ S.tieField, S.splitDerivation x ∈ S.tieField := hS.splitting_mapsTo
  have hφ : ((S.φ' : ℝ) : EReal) ≤ derivationOrder S.splitDerivation := le_of_eq hS.derivationOrder_splitting_eq.symm
  have hp : IsThickTowerPair F S.tieField (C.levelField S.tieField m) := isThickTowerPair_lev hS hB (Nat.zero_le m) le_rfl
  have hLM : S.tieField ≤ C.levelField S.tieField m := cyclicBlocks_level_mono C S.tieField (Nat.zero_le m)
  have hker : ∀ ω : BoundedDifferentials S.tieField, restrictForm S.tieField (C.levelField S.tieField m) ω = 0 → ω ∈ spanDifferentials S.tieField (C.levelField S.tieField m) :=
    fun ω h => by rw [← (restrictForm_surjective_ker_eq_spanDifferentials hS.differentialFormFacts hp).2.1]; exact h
  obtain ⟨μh, hμh0, hμh_le, hμh_w⟩ : ∃ μh : ℝ, 0 < μh ∧ (∀ i < m, μh ≤ C.μ i) ∧
      (0 < m → ∃ i < m, C.μ i = μh) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨1, one_pos, fun i hi => absurd hi (Nat.not_lt_zero i), fun h => absurd h (lt_irrefl 0)⟩
    · have hne : (Finset.range m).Nonempty := ⟨0, Finset.mem_range.mpr hm⟩
      obtain ⟨l0, hl0, hμ0⟩ := Finset.exists_mem_eq_inf' hne C.μ
      have hle : ∀ i < m, C.μ l0 ≤ C.μ i := fun i hi => by
        rw [← hμ0]; exact Finset.inf'_le _ (Finset.mem_range.mpr hi)
      exact ⟨C.μ l0, (hB l0 (Finset.mem_range.mp hl0)).2.2.2.2.2.2.1, hle,
        fun _ => ⟨l0, Finset.mem_range.mp hl0, rfl⟩⟩
  have hμs : ((μh : ℝ) : EReal) ≤ C.muMin m := by
    unfold CyclicBlockData.muMin
    exact le_iInf₂ fun l hl => EReal.coe_le_coe_iff.mpr (hμh_le l hl)
  have LAx : ∀ δ ∈ spanDifferentials S.tieField (C.levelField S.tieField m), ∀ c : ℝ,
      (∀ i < m, ((c - C.μ i / 2 : ℝ) : EReal) < differentialVal S.tieField δ) →
      ((c + S.φ' + μh / 2 : ℝ) : EReal) <
        differentialVal (C.levelField S.tieField m) (restrictForm S.tieField (C.levelField S.tieField m) (lieDerivative S.tieField S.splitDerivation δ)) := by
    intro δ hδ c hG
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h' : δ ∈ spanDifferentials S.tieField S.tieField := hδ
      rw [spanDifferentials_self_eq_bot] at h'
      rw [(Submodule.mem_bot Ω).mp h', lieDerivative_zero hD hDL, map_zero, Curves.Local.ThickTowers.differentialVal_zero]
      exact EReal.coe_lt_top _
    · obtain ⟨i, hi, hμi⟩ := hμh_w hm
      have h1 := hG i hi
      rw [hμi] at h1
      obtain ⟨z, hz1, hz2⟩ := EReal.exists_between_coe_real h1
      have h2 := lieDerivative_spanDifferential_estimate F S hS C m hSj δ hδ z hz2.le
      have h3 : (z : EReal) + (S.φ' : EReal) + ((μh : ℝ) : EReal) ≤
          (z : EReal) + (S.φ' : EReal) + C.muMin m := add_le_add le_rfl hμs
      rw [← EReal.coe_add, ← EReal.coe_add] at h3
      rw [EReal.coe_lt_coe_iff] at hz1
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) (h3.trans h2)
  have P1 : ∀ (ω : BoundedDifferentials S.tieField) (a : ℝ), (a : EReal) ≤ differentialVal S.tieField ω →
      ((a + S.φ' : ℝ) : EReal) ≤ differentialVal (C.levelField S.tieField m) (restrictForm S.tieField (C.levelField S.tieField m) (lieDerivative S.tieField S.splitDerivation ω)) :=
    fun ω a ha => le_trans (le_differentialVal_lieDerivative hD hDL ha hφ) (formValuation_le_of_le hLM _)
  have hlift0 : ∀ (ω' : BoundedDifferentials (C.levelField S.tieField m)) (lam e : ℝ), (lam : EReal) ≤ differentialVal (C.levelField S.tieField m) ω' →
      0 < e → ∃ ω, restrictForm S.tieField (C.levelField S.tieField m) ω = ω' ∧ ((lam - e : ℝ) : EReal) < differentialVal S.tieField ω :=
    fun ω' lam e hl he => exists_lift_sub_lt_differentialVal hS.differentialFormFacts hp hl he
  have Eadd : ∀ ω1 ω2 : BoundedDifferentials S.tieField, lieDerivative S.tieField S.splitDerivation (ω1 + ω2) = lieDerivative S.tieField S.splitDerivation ω1 + lieDerivative S.tieField S.splitDerivation ω2 :=
    lieDerivative_add hD hDL
  have Esub : ∀ ω1 ω2 : BoundedDifferentials S.tieField, lieDerivative S.tieField S.splitDerivation (ω1 - ω2) = lieDerivative S.tieField S.splitDerivation ω1 - lieDerivative S.tieField S.splitDerivation ω2 :=
    fun ω1 ω2 => by
      have := Eadd (ω1 - ω2) ω2
      rw [sub_add_cancel] at this
      rw [this, add_sub_cancel_right]
  have E0 : lieDerivative S.tieField S.splitDerivation 0 = 0 := lieDerivative_zero hD hDL
  have Esmul : ∀ (g : Ω) (ω : BoundedDifferentials S.tieField),
      lieDerivative S.tieField S.splitDerivation (g • ω) = S.splitDerivation g • ω + g • lieDerivative S.tieField S.splitDerivation ω := lieDerivative_smul hD hDL
  exact existsUnique_isInducedGradedOperator m C.μ S.φ' μh S.splitDerivation (restrictForm S.tieField (C.levelField S.tieField m)) (lieDerivative S.tieField S.splitDerivation) hμh0 hμh_le
    Eadd Esub E0 Esmul hker hlift0 LAx P1

end

end Foliation.AllRanks.Local.DenseTowers
