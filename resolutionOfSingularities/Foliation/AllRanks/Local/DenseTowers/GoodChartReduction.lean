import Foliation.Curves.Local.ThickTowers.AdaptedChartConclusion
import Foliation.AllRanks.Local.DenseTowers.AdaptedTowerStatement
import Foliation.AllRanks.Local.DenseTowers.ChartSplittingComposed
import Foliation.Curves.Local.ThickTowers.AdmissibleChartExists
import Foliation.AllRanks.Local.DenseTowers.StarFormulaValues
import Foliation.Curves.Local.Derivations.ValueGroup
import Foliation.AllRanks.Local.DenseTowers.TieBlocks
import Foliation.Curves.Local.ThickTowers.GoodnessOfRescaledDerivation
import Foliation.AllRanks.Local.DenseTowers.LieDerivativeEstimates

open scoped NNReal
open Foliation.Curves.Local.Derivations Finset

universe u

namespace Foliation.AllRanks.Local.DenseTowers

open Curves.Local.ThickTowers
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

def GoodChartConclusion {F : MonomialFrame K} {D : Derivation k Ω Ω} (A : AdaptedTowerData F D)
    (Dsh : Derivation k A.topField A.topField) (e₀ : ℝ) (Q : ℝ → RequirementRules A.tower) : Prop :=
  ∃ R : TowerChart F A.tower, R.IsTowerChart ∧ ∃ γ : ℝ, γ ∈ divisibleValueGroup K ∧ γ ∈ R.lattice ∧ A.φ ≤ γ ∧ γ < A.φ + e₀ ∧
    (Q γ).Meets R ∧
    (∃ V : Derivation k A.topField A.topField, (∀ h : A.topField, (V h : Ω) = F.valuePow (-γ) * (Dsh h : Ω)) ∧
      IsGoodLogDerivation R V) ∧
    (A.tieLength = 0 → γ = 0 ∧
      ((∃ (l : Fin F.valueRank) (s : A.topField), (s : Ω) = R.monomial l ∧ (Dsh s : Ω) ≠ 0 ∧
          (Dsh s : Ω) / s ≠ 0 ∧ (Dsh s : Ω) / s ∈ R.stageRing A.tower.numBlocks ∧ ((Dsh s : Ω) / s)⁻¹ ∈ R.stageRing A.tower.numBlocks) ∨
       (∃ (j : Fin F.residueTrdeg) (s : A.topField), (s : Ω) = F.residueCoord j ∧ (Dsh s : Ω) ≠ 0 ∧
          (Dsh s : Ω) ≠ 0 ∧ (Dsh s : Ω) ∈ R.stageRing A.tower.numBlocks ∧ ((Dsh s : Ω))⁻¹ ∈ R.stageRing A.tower.numBlocks))) ∧
    (0 < A.tieLength → γ = A.φ ∨
      (A.φ < γ ∧
        (∀ (hw : A.tieLength - 1 < A.tower.numBlocks) (t : Fin (A.tower.blockLen ⟨A.tieLength - 1, hw⟩)),
          (γ : EReal) = (A.φ : EReal) + (A.tower.breadthAt F ⟨⟨A.tieLength - 1, hw⟩, t⟩ - ((R.radius ⟨⟨A.tieLength - 1, hw⟩, t⟩ : ℝ) : EReal))) ∧
        ∃ s : A.topField, (s : Ω) ∈ R.stageRing A.tower.numBlocks ∧ ¬ ‖F.valuePow (-γ) * (Dsh s : Ω)‖ < 1))

theorem goodChartExists_of_conclusion (F : MonomialFrame K)
    (h : IsStandardFramedSetup K F → ∀ (D : Derivation k Ω Ω) (A : AdaptedTowerData F D), IsAdapted A →
      ∀ Dsh : Derivation k A.topField A.topField,
        ((A.φ + A.τ + 1 : ℝ) : EReal) ≤ derivationOrderOn A.topField (fun h => D h - (Dsh h : Ω)) →
      ∀ e₀ : ℝ, 0 < e₀ →
      ∀ Q : ℝ → RequirementRules A.tower, (∀ γ, (Q γ).IsAdmissible F) →
        (∀ γ γ' j, 1 ≤ j → (Q γ).required j = (Q γ').required j ∧ (Q γ).latticeExponents j = (Q γ').latticeExponents j ∧
          (Q γ).maxIdealExponents j = (Q γ').maxIdealExponents j ∧ (Q γ).residueConstants j = (Q γ').residueConstants j) →
        GoodChartConclusion A Dsh e₀ Q) : GoodChartExists K F := h

theorem exists_divisibleValueGroup_mem_Ioc (hΓ : divisibleValueGroup K ≠ ⊥) {x y : ℝ} (h : x < y) :
    ∃ N : ℝ, N ∈ divisibleValueGroup K ∧ x < N ∧ N ≤ y := by
  obtain ⟨N, hN, h1, h2⟩ := exists_mem_Ioc_of_ne_bot (divisibleValueGroup K) hΓ h
  exact ⟨N, hN, h1, h2⟩

section Rx
variable {F : MonomialFrame K} {T : BlockTower Ω}

theorem mem_localizedChartRing_of_xpow_mul_mem (hF : F.IsMonomialFrame) (hT : T.IsBlockTower F) (hCF : ChartFacts K F) {c : TowerChart F T}
    (hc : c.IsTowerChart) {C : ℝ} (hC : C ∈ c.lattice) {j : ℕ} {h : Ω} (hh : F.valuePow C * h ∈ c.stageRing j) :
    h ∈ c.ringLocalizedMonomial j := by
  classical
  have hxm := frame_xpow_add_of_mem_Lat hF c hc
  have hxR : ∀ i, c.monomial i ∈ c.stageRing j := fun i =>
    chart_ring_mono c (Nat.zero_le j) (xp_mem_R_of_le hT hc hCF (Nat.zero_le _) i)
  have hx0 : ∀ i, c.monomial i ≠ 0 := fun i => hF.valuePow_ne_zero _ (mem_divisibleValueGroup_of_mem_lat' c hc
    (AddSubgroup.subset_closure (Set.mem_range_self i)))
  have hprod : c.monomialProd ∈ c.stageRing j := prod_mem fun i _ => hxR i
  let P : ℝ → Prop := fun C => (∃ n : ℕ, c.monomialProd ^ n * F.valuePow (-C) ∈ c.stageRing j) ∧
    (∃ n : ℕ, c.monomialProd ^ n * F.valuePow C ∈ c.stageRing j)
  have hP : P C := by
    refine AddSubgroup.closure_induction (p := fun C _ => P C) ?_ ?_ ?_ ?_ hC
    · rintro _ ⟨i, rfl⟩
      refine ⟨⟨1, ?_⟩, ⟨0, ?_⟩⟩
      · have hγ : c.toBaseChart.exponent i ∈ divisibleValueGroup K := mem_divisibleValueGroup_of_mem_lat' c hc (AddSubgroup.subset_closure ⟨i, rfl⟩)
        rw [xpow_neg hF hγ, pow_one, TowerChart.monomialProd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        have e : c.monomial i * (∏ l ∈ Finset.univ.erase i, c.monomial l) * (F.valuePow (c.toBaseChart.exponent i))⁻¹ =
            ∏ l ∈ Finset.univ.erase i, c.monomial l := by
          have : c.monomial i = F.valuePow (c.toBaseChart.exponent i) := rfl
          rw [this]; field_simp [this ▸ hx0 i]
        rw [e]; exact prod_mem fun l _ => hxR l
      · rw [pow_zero, one_mul]; exact hxR i
    · refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩⟩ <;> simp [xpow_zero hF, (c.stageRing j).one_mem]
    · rintro a b ha hb ⟨⟨n1, h1⟩, ⟨m1, g1⟩⟩ ⟨⟨n2, h2⟩, ⟨m2, g2⟩⟩
      refine ⟨⟨n1 + n2, ?_⟩, ⟨m1 + m2, ?_⟩⟩
      · rw [neg_add, hxm _ (neg_mem ha) _ (neg_mem hb), pow_add]
        have e : c.monomialProd ^ n1 * c.monomialProd ^ n2 * (F.valuePow (-a) * F.valuePow (-b)) =
            (c.monomialProd ^ n1 * F.valuePow (-a)) * (c.monomialProd ^ n2 * F.valuePow (-b)) := by ring
        rw [e]; exact mul_mem h1 h2
      · rw [hxm _ ha _ hb, pow_add]
        have e : c.monomialProd ^ m1 * c.monomialProd ^ m2 * (F.valuePow a * F.valuePow b) =
            (c.monomialProd ^ m1 * F.valuePow a) * (c.monomialProd ^ m2 * F.valuePow b) := by ring
        rw [e]; exact mul_mem g1 g2
    · rintro a ha ⟨h1, h2⟩
      exact ⟨by simpa using h2, by simpa using h1⟩
  obtain ⟨⟨n, hn⟩, -⟩ := hP
  refine ⟨n, ?_⟩
  have hγ : C ∈ divisibleValueGroup K := mem_divisibleValueGroup_of_mem_lat' c hc hC
  have e : c.monomialProd ^ n * h = (c.monomialProd ^ n * F.valuePow (-C)) * (F.valuePow C * h) := by
    rw [xpow_neg hF hγ]; field_simp [hF.valuePow_ne_zero _ hγ]
  rw [e]; exact mul_mem hn hh

end Rx

end Foliation.AllRanks.Local.DenseTowers
