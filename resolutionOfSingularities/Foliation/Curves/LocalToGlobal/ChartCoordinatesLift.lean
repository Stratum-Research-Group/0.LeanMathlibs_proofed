import Foliation.Curves.LocalToGlobal.KummerCoverEssentiallyEtale
import Foliation.Curves.LocalToGlobal.HenselianChartRings
import Foliation.Curves.LocalToGlobal.RegularSystemOfParametersIndependent
import Foliation.Curves.LocalToGlobal.ConstantCoeffKernel
import Foliation.Curves.Local.Derivations.ChartCoordinateDerivations

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase StrictHenselianSetting

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

theorem up_mem_FTaField (hS : S.IsStandard) {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) : S.residueEvalInv a ∈ FTaField hS := (StrictHenselianSetting.up_mem_liftFieldAlgClosure_and_ev_up hS ha).1

theorem ev_up_of_mem_Ka (hS : S.IsStandard) {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) : S.residueEval (S.residueEvalInv a) = a := (StrictHenselianSetting.up_mem_liftFieldAlgClosure_and_ev_up hS ha).2

theorem up_eq_of_ev_eq (hS : S.IsStandard) {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) {b : E} (hb : b ∈ S.liftFieldAlgClosure) (h : S.residueEval b = a) :
    S.residueEvalInv a = b :=
  ev_injOn_liftFieldAlgClosure hS _ (up_mem_FTaField hS ha) _ hb (by rw [ev_up_of_mem_Ka hS ha, h])

theorem up_add_of_isStandard (hS : S.IsStandard) {a b : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (hb : b ∈ algClosureInCompletion S.residueField) :
    S.residueEvalInv (a + b) = S.residueEvalInv a + S.residueEvalInv b :=
  up_eq_of_ev_eq hS ((algClosureInCompletion S.residueField).add_mem ha hb) ((FTaField hS).add_mem (up_mem_FTaField hS ha) (up_mem_FTaField hS hb))
    (by rw [hS.residueEval_add _ (up_mem_FTaField hS ha).1 _ (up_mem_FTaField hS hb).1, ev_up_of_mem_Ka hS ha, ev_up_of_mem_Ka hS hb])

theorem up_mul_of_isStandard (hS : S.IsStandard) {a b : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (hb : b ∈ algClosureInCompletion S.residueField) :
    S.residueEvalInv (a * b) = S.residueEvalInv a * S.residueEvalInv b :=
  up_eq_of_ev_eq hS ((algClosureInCompletion S.residueField).mul_mem ha hb) ((FTaField hS).mul_mem (up_mem_FTaField hS ha) (up_mem_FTaField hS hb))
    (by rw [hS.residueEval_mul _ (up_mem_FTaField hS ha).1 _ (up_mem_FTaField hS hb).1, ev_up_of_mem_Ka hS ha, ev_up_of_mem_Ka hS hb])

theorem up_algebraMap_of_isStandard (hS : S.IsStandard) (r : k) : S.residueEvalInv (algebraMap k Ω r) = algebraMap k E r :=
  up_eq_of_ev_eq hS ((algClosureInCompletion S.residueField).algebraMap_mem r) ((FTaField hS).algebraMap_mem r) (hS.residueEval_algebraMap r)

noncomputable def upAlgHom (hS : S.IsStandard) : algClosureInCompletion S.residueField →ₐ[k] FTaField hS where
  toFun a := ⟨S.residueEvalInv a, up_mem_FTaField hS a.2⟩
  map_one' := Subtype.ext (by
    show S.residueEvalInv 1 = 1
    simpa using up_algebraMap_of_isStandard hS (1 : k))
  map_mul' a b := Subtype.ext (up_mul_of_isStandard hS a.2 b.2)
  map_zero' := Subtype.ext (by
    show S.residueEvalInv 0 = 0
    simpa using up_algebraMap_of_isStandard hS (0 : k))
  map_add' a b := Subtype.ext (up_add_of_isStandard hS a.2 b.2)
  commutes' r := Subtype.ext (up_algebraMap_of_isStandard hS r)

@[simp] theorem coe_upAlgHom (hS : S.IsStandard) (a : algClosureInCompletion S.residueField) : ((upAlgHom hS a : FTaField hS) : E) = S.residueEvalInv a := rfl

theorem upAlgHom_injective (hS : S.IsStandard) : Function.Injective (upAlgHom hS) := fun a b h => by
  apply Subtype.ext
  have h' : S.residueEvalInv (a : Ω) = S.residueEvalInv (b : Ω) := congrArg Subtype.val h
  rw [← ev_up_of_mem_Ka hS a.2, ← ev_up_of_mem_Ka hS b.2, h']

theorem chart_coord_mem_Ka (hS : S.IsStandard) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    (e : Fin S.frame.valueRank ⊕ Fin S.frame.residueTrdeg ⊕ S.extendedTower.Index) : c.coord e ∈ algClosureInCompletion S.residueField := by
  rcases e with i | j | p
  · exact mem_Ka_of_mem_towerRing_top hS h7 hc
      (towerRing_mono c (Nat.zero_le _) (Local.Derivations.subset_henselizationIn' _ (Or.inr ⟨i, rfl⟩)))
  · exact Foliation.Curves.LocalToGlobal.mem_algClosureInCompletion_of_mem_residueField ((isMonomialFrame_Fr hS).residueCoord_mem j)
  · exact mem_Ka_of_mem_towerRing_top hS h7 hc (towerCoord_mem_towerRing_top c p)

noncomputable def chartCoordInKa (hS : S.IsStandard) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) :
    Fin S.frame.valueRank ⊕ Fin S.frame.residueTrdeg ⊕ S.extendedTower.Index → algClosureInCompletion S.residueField := fun e => ⟨c.coord e, chart_coord_mem_Ka hS h7 hc e⟩

theorem algebraicIndependent_omega_chartCoords (hS : S.IsStandard) (hL1 : MonomialExpansionFacts S.residueField S.frame) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u})
    {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    AlgebraicIndependent k (Sum.elim (S.scaledParam M) (fun e => S.residueEvalInv (c.coord e))) := by
  have h0 : AlgebraicIndependent k c.coord := c.algebraicIndependent_coord hS.frame_standard hL1 (StrictHenselianSetting.isTower_T' hS) hc
  have e0 : ((algClosureInCompletion S.residueField).val : algClosureInCompletion S.residueField →ₐ[k] Ω) ∘ chartCoordInKa hS h7 hc = c.coord := rfl
  have h1 : AlgebraicIndependent k (chartCoordInKa hS h7 hc) := by
    apply AlgebraicIndependent.of_comp (algClosureInCompletion S.residueField).val
    rw [e0]; exact h0
  have h2 : AlgebraicIndependent k (upAlgHom hS ∘ chartCoordInKa hS h7 hc) := h1.map' (upAlgHom_injective hS)
  have h3 := AlgebraicIndependent.sumElim_comp h2 (algebraicIndependent_omega_FTaField hS hReg hM)
  have e3 : (algebraMap (FTaField hS) E ∘ (upAlgHom hS ∘ chartCoordInKa hS h7 hc)) = fun e => S.residueEvalInv (c.coord e) := rfl
  rw [e3] at h3
  exact h3

end Foliation.Curves.LocalToGlobal
