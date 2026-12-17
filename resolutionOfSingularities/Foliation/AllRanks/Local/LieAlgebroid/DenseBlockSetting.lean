import Foliation.AllRanks.Local.GradedData.GradedSetting
import Foliation.AllRanks.Local.RuleLists.GradedTowerCharts
import Foliation.Curves.LocalToGlobal.ResidueLifts

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open Curves.Local.Derivations Curves.Local.BoundedCase Curves.LocalToGlobal GradedData

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

noncomputable def residueLift (S : StrictHenselianSetting k Ω E) (y : Ω) : E := by
  classical exact
  if h : ∃ ab : S.affineRing × S.affineRing, ab.1 ∉ S.centrePrime ∧ ab.2 ∉ S.centrePrime ∧ S.residueMap ((ab.1 : E) / (ab.2 : E)) = y
  then ((h.choose.1 : E) / (h.choose.2 : E)) else 0

theorem residueLift_spec (S : StrictHenselianSetting k Ω E) (hS : S.IsStandardRings) {y : Ω} (hy : y ∈ S.residueField) (hy0 : y ≠ 0) :
    ∃ a b : S.affineRing, a ∉ S.centrePrime ∧ b ∉ S.centrePrime ∧ residueLift S y = (a : E) / (b : E) ∧ S.residueMap (residueLift S y) = y := by
  classical
  obtain ⟨a, b, ha, hb, he⟩ := exists_lift_div_of_ne_zero S hS.centrePrime_isPrime hS.localRing_eq hS.residueMap_surj hS.residueMap_eq_zero_iff hy hy0
  have h : ∃ ab : S.affineRing × S.affineRing, ab.1 ∉ S.centrePrime ∧ ab.2 ∉ S.centrePrime ∧ S.residueMap ((ab.1 : E) / (ab.2 : E)) = y :=
    ⟨(a, b), ha, hb, he⟩
  have e : residueLift S y = (h.choose.1 : E) / (h.choose.2 : E) := by unfold residueLift; rw [dif_pos h]
  exact ⟨h.choose.1, h.choose.2, h.choose_spec.1, h.choose_spec.2.1, e, e ▸ h.choose_spec.2.2⟩

noncomputable def withDenseBlock (S : StrictHenselianSetting k Ω E) {n : ℕ} (z : Fin n → Ω) : StrictHenselianSetting k Ω E :=
  { S with denseBlockLength := n, denseBlock := z, extendedTower := S.thickTower.snoc z, towerCoordLift := fun p => residueLift S ((S.thickTower.snoc z).elemAt p) }

theorem withDenseBlock_T' (S : StrictHenselianSetting k Ω E) {n : ℕ} (z : Fin n → Ω) : (withDenseBlock S z).extendedTower = S.thickTower.snoc z := rfl

theorem sameBaseData_withDenseBlock (S : StrictHenselianSetting k Ω E) {n : ℕ} (z : Fin n → Ω) : RuleLists.SameBaseData S (withDenseBlock S z) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, fun i i' h _ => by
    have : i = i' := Fin.ext h
    subst this; rfl⟩

theorem toIsStandardRings_withDenseBlock {S : StrictHenselianSetting k Ω E} (hS : S.IsStandardRings) {n : ℕ} (z : Fin n → Ω) (hn : 0 < n)
    (hzK : ∀ l, z l ∈ S.residueField) (hzb : IsBreadthBlock S.residueField (S.thickTower.stageField S.frame S.thickTower.numBlocks) z)
    (htop : (S.thickTower.snoc z).stageField S.frame (S.thickTower.snoc z).numBlocks = algClosureInCompletion S.residueField) : (withDenseBlock S z).IsStandardRings := by
  have hT4 : IsMaxThickTowerWithDenseBlock S.residueField S.frame S.thickTower z (S.thickTower.snoc z) :=
    ⟨hS.extendedTower_spec.1, hS.extendedTower_spec.2.1, hzK, fun h => absurd h hn.ne', fun _ => rfl,
      (S.thickTower.isTower_snoc_iff z S.frame).2 ⟨hS.extendedTower_spec.1.1, hzb⟩, htop⟩
  have hlift : ∀ p : (S.thickTower.snoc z).Index, ∃ a b : S.affineRing, a ∉ S.centrePrime ∧ b ∉ S.centrePrime ∧
      residueLift S ((S.thickTower.snoc z).elemAt p) = (a : E) / (b : E) ∧ S.residueMap (residueLift S ((S.thickTower.snoc z).elemAt p)) = (S.thickTower.snoc z).elemAt p :=
    fun p => residueLift_spec S hS (yy_mem_ne_zero hT4 p).1 (yy_mem_ne_zero hT4 p).2
  refine { hS with extendedTower_spec := hT4, residueCoordLift_fraction := ?_, residueMap_residueCoordLift := ?_ }
  · rintro (i | j | p)
    · exact hS.residueCoordLift_fraction (Sum.inl i)
    · exact hS.residueCoordLift_fraction (Sum.inr (Sum.inl j))
    · obtain ⟨a, b, ha, hb, he, -⟩ := hlift p
      exact ⟨a, b, ha, hb, he⟩
  · rintro (i | j | p)
    · exact hS.residueMap_residueCoordLift (Sum.inl i)
    · exact hS.residueMap_residueCoordLift (Sum.inr (Sum.inl j))
    · obtain ⟨a, b, -, -, -, h⟩ := hlift p
      exact h

theorem isGradedStandard_withDenseBlock {S : StrictHenselianSetting k Ω E} (hSG : IsGradedStandard S) {n : ℕ} (z : Fin n → Ω) (hn : 0 < n)
    (hzK : ∀ l, z l ∈ S.residueField) (hzb : IsBreadthBlock S.residueField (S.thickTower.stageField S.frame S.thickTower.numBlocks) z)
    (htop : (S.thickTower.snoc z).stageField S.frame (S.thickTower.snoc z).numBlocks = algClosureInCompletion S.residueField) : IsGradedStandard (withDenseBlock S z) :=
  { hSG with toIsStandardRings := toIsStandardRings_withDenseBlock hSG.toIsStandardRings z hn hzK hzb htop }

end Foliation.AllRanks.Local.LieAlgebroid
