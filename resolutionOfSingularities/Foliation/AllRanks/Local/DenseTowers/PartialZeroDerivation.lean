import Foliation.Curves.Local.ThickTowers.MonomialsAndChartRings
import Foliation.AllRanks.Local.DenseTowers.ChartSplittingSteps
import Foliation.AllRanks.Local.DenseTowers.AdaptedTowerStatement

open Foliation.Curves.Local.Derivations Finset
open Foliation.Curves.Local.ThickTowers
open Foliation.Curves.Local.ThickTowers

universe u

namespace Foliation.AllRanks.Local.DenseTowers

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

section Step6
variable {D : Derivation k Ω Ω} (A : AdaptedTowerData F D)

def yIndices : Finset A.tower.Index := univ.filter (fun s : A.tower.Index => A.tieLength ≤ s.1.val)

def yIndicesBelow (b : ℕ) : Finset A.tower.Index := (yIndices A).filter (fun s : A.tower.Index => s.1.val < b)

def removeYComponents (R0 : TowerChart F A.tower) (E : Derivation k Ω Ω) : Derivation k Ω Ω :=
  E - ∑ s ∈ yIndices A, E (chartRemainder R0 s) • dualCoordDerivation R0 s

theorem removeYComponents_apply (R0 : TowerChart F A.tower) (E : Derivation k Ω Ω) (z : Ω) :
    removeYComponents A R0 E z = E z - ∑ s ∈ yIndices A, E (chartRemainder R0 s) * dualCoordDerivation R0 s z := by
  have e := Curves.Local.ThickTowers.derivation_finsetSum_apply (yIndices A) (fun s => E (chartRemainder R0 s) • dualCoordDerivation R0 s) z
  simp only [removeYComponents, Derivation.coe_sub, Pi.sub_apply, e, Derivation.smul_apply, smul_eq_mul]

variable {A}

theorem removeYComponents_eq_on_tieField (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) (R0 : TowerChart F A.tower)
    (hR0 : R0.IsTowerChart) (E : Derivation k Ω Ω) : ∀ a ∈ A.tieField, removeYComponents A R0 E a = E a := fun a ha => by
  rw [removeYComponents_apply, sum_eq_zero, sub_zero]
  intro s hs
  rw [dualCoordDerivation_eq_zero_of_mem_L hStd hC hO A.maxThick R0 hR0 s A.tieLength_le (mem_filter.mp hs).2 a ha, mul_zero]

theorem removeYComponents_centredElt_eq_zero (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) (R0 : TowerChart F A.tower)
    (hR0 : R0.IsTowerChart) (E : Derivation k Ω Ω) {s' : A.tower.Index} (hs' : s' ∈ yIndices A) :
    removeYComponents A R0 E (chartRemainder R0 s') = 0 := by
  rw [removeYComponents_apply, sum_eq_single s']
  · rw [dualCoordDerivation_chartRemainder hStd hC hO A.maxThick R0 hR0, if_pos rfl, mul_one, sub_self]
  · intro s _ hne; rw [dualCoordDerivation_chartRemainder hStd hC hO A.maxThick R0 hR0, if_neg hne, mul_zero]
  · intro h; exact absurd hs' h

theorem removeYComponents_unique (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) (R0 : TowerChart F A.tower)
    (hR0 : R0.IsTowerChart) (E : Derivation k Ω Ω) (θ : Derivation k Ω Ω)
    (hθL : ∀ a ∈ A.tieField, θ a = E a) (hθy : ∀ s ∈ yIndices A, θ (chartRemainder R0 s) = 0) :
    ∀ z ∈ A.topField, θ z = removeYComponents A R0 E z := by
  have := charZero_valuedField_of_std hStd
  have hF := hStd.2
  let δ : Derivation k Ω Ω := θ - removeYComponents A R0 E
  have hδ : ∀ z, δ z = θ z - removeYComponents A R0 E z := fun z => by simp [δ]
  have hδL : ∀ a ∈ A.tieField, δ a = 0 := fun a ha => by
    rw [hδ, hθL a ha, removeYComponents_eq_on_tieField hStd hC hO R0 hR0 E a ha, sub_self]
  have hk : ∀ z ∈ A.topField, δ z = 0 := derivation_eq_zero_on_L_of_coord hF hO.tower_basic_facts A.maxThick.1 R0 hR0 le_rfl δ (by
    intro e _
    by_cases he : BasisIndexAtLevel F A.tower A.tieLength e
    · exact hδL _ (coord_mem_L hO.tower_basic_facts A.maxThick.1 R0 hR0 he)
    · rcases e with i | j | s
      · exact absurd trivial he
      · exact absurd trivial he
      · have hs : A.tieLength ≤ s.1.val := by simp only [BasisIndexAtLevel] at he; omega
        have hsy : s ∈ yIndices A := by simp [yIndices, hs]
        have hγ : R0.radius s ∈ divisibleValueGroup K := (hR0.isBlockData s.1 s.2).2.1
        have e1 : R0.coord (.inr (.inr s)) = F.valuePow (-R0.radius s) * chartRemainder R0 s := by
          show R0.normalizedCoord s = _
          rw [chartRemainder_eq_xpow_rho_mul_u hF R0 hR0 s, ← mul_assoc, frame_xpow_neg_mul_xpow hF hγ, one_mul]
        rw [e1, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hδ (chartRemainder R0 s), hθy s hsy,
          removeYComponents_centredElt_eq_zero hStd hC hO R0 hR0 E hsy,
          hδL _ (frame_xpow_mem_L hO.tower_basic_facts A.maxThick.1 (neg_mem hγ) A.tieLength)]
        ring)
  intro z hz
  have := hk z hz
  rw [hδ] at this
  exact sub_eq_zero.mp this

theorem derivation_eq_removeYComponents_add_sum (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) (R0 : TowerChart F A.tower)
    (hR0 : R0.IsTowerChart) (E : Derivation k Ω Ω) {b : ℕ} (hb : b ≤ A.tower.numBlocks) :
    ∀ a ∈ A.tower.stageField F b, E a = removeYComponents A R0 E a + ∑ s ∈ yIndicesBelow A b, dualCoordDerivation R0 s a * E (chartRemainder R0 s) := by
  intro a ha
  have hsplit : ∑ s ∈ (yIndices A).filter (fun s : A.tower.Index => s.1.val < b), E (chartRemainder R0 s) * dualCoordDerivation R0 s a +
      ∑ s ∈ (yIndices A).filter (fun s : A.tower.Index => ¬ s.1.val < b), E (chartRemainder R0 s) * dualCoordDerivation R0 s a =
      ∑ s ∈ yIndices A, E (chartRemainder R0 s) * dualCoordDerivation R0 s a := sum_filter_add_sum_filter_not _ _ _
  have h2 : ∑ s ∈ (yIndices A).filter (fun s : A.tower.Index => ¬ s.1.val < b), E (chartRemainder R0 s) * dualCoordDerivation R0 s a = 0 := by
    refine sum_eq_zero fun s hs => ?_
    have := (mem_filter.mp hs).2
    rw [dualCoordDerivation_eq_zero_of_mem_L hStd hC hO A.maxThick R0 hR0 s hb (by omega) a ha, mul_zero]
  rw [h2, add_zero] at hsplit
  have h3 : ∑ s ∈ yIndicesBelow A b, dualCoordDerivation R0 s a * E (chartRemainder R0 s) =
      ∑ s ∈ (yIndices A).filter (fun s : A.tower.Index => s.1.val < b), E (chartRemainder R0 s) * dualCoordDerivation R0 s a :=
    sum_congr rfl fun s _ => mul_comm _ _
  rw [removeYComponents_apply, ← hsplit, h3]
  ring

end Step6

end

end Foliation.AllRanks.Local.DenseTowers
