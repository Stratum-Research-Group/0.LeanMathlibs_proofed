import Mathlib
import Foliation.EquivariantResolution.OrderReductionLiftStatement

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace Foliation.EquivariantResolution

open Statement Hironaka

def withStructMap' {k : Type u} [Field k] {X : Scheme.{u}} {p p' : X ⟶ Spec (CommRingCat.of k)} (h : p = p')
    (θ : SchemeDerivation k X p) : SchemeDerivation k X p' where
  der := θ.der
  isDerivation := by subst h; exact θ.isDerivation
  map_restrict := θ.map_restrict

@[simp] theorem withStructMap'_der {k : Type u} [Field k] {X : Scheme.{u}} {p p' : X ⟶ Spec (CommRingCat.of k)}
    (h : p = p') (θ : SchemeDerivation k X p) : (withStructMap' h θ).der = θ.der := rfl

theorem liftsAlongBlowupDataIffSeq : LiftsAlongBlowupDataIffSeq.{u} := by
  intro k _ X p θ
  refine ⟨fun d => ⟨?_, ?_⟩, fun s => ⟨?_, ?_⟩⟩
  · rintro ⟨θs, h0, hs⟩
    refine ⟨fun i => withStructMap' (congrArg (· ≫ p) (BlowupData.toSeq_structMap d i)) (θs i), h0, fun i hi => ⟨(hs i hi).1, ?_⟩⟩
    have := (hs i hi).2
    rw [BlowupData.toSeq_blowupMap] at this
    exact this
  · rintro ⟨θs, h0, hs⟩
    refine ⟨fun i => withStructMap' (congrArg (· ≫ p) (BlowupData.toSeq_structMap d i).symm) (θs i), h0, fun i hi => ⟨(hs i hi).1, ?_⟩⟩
    have := (hs i hi).2
    show (θs (i + 1)).IsLift (d.toSeq.blowupMap i) (θs i)
    rw [BlowupData.toSeq_blowupMap]
    exact this
  · rintro ⟨θs, h0, hs⟩
    exact ⟨fun i => withStructMap' (congrArg (· ≫ p) (BlowupData.ofSeq_proj s i)) (θs i), h0, fun i hi => hs i hi⟩
  · rintro ⟨θs, h0, hs⟩
    exact ⟨fun i => withStructMap' (congrArg (· ≫ p) (BlowupData.ofSeq_proj s i).symm) (θs i), h0, fun i hi => hs i hi⟩

theorem isMaxOrderRedSpec_stageIn_maxOrderRed (B : AlgorithmRules.{u}) (hB : B.Correct) (n : ℕ) :
    IsMaxOrderRedSpec (fun d => d < n) (B.stageIn n).maxOrderRed (B.stageIn n).orderRed := by
  induction n with
  | zero => exact isMaxOrderRedSpec_of_empty _ (fun m => Nat.not_lt_zero m) _ _
  | succ n ih =>
      have hord : IsOrderRedSpec (fun d => d ≤ n) (B.stageOut n).orderRed
          (B.stageIn n).maxOrderRed :=
        hB.orderSpec n (fun j => B.divisorFamily (B.stageIn n).maxOrderRed j)
          (B.stageIn n).maxOrderRed (B.stageIn n).orderRed ih
          (fun j => hB.divisorSpec n (B.stageIn n).maxOrderRed (B.stageIn n).orderRed ih j)
          (hB.divisorShift n (B.stageIn n).maxOrderRed (B.stageIn n).orderRed ih)
      have hmax : IsMaxOrderRedSpec (fun d => d ≤ n) (B.stageOut n).maxOrderRed
          (B.stageOut n).orderRed :=
        hB.maxOrderSpec n (B.stageOut n).orderRed (B.stageIn n).maxOrderRed hord
      exact hmax.mono (fun d => d < n + 1) (fun m hm => Nat.lt_succ_iff.mp hm)

theorem stageDivisorIsDivisorRedSpec : StageDivisorIsDivisorRedSpec.{u} := by
  intro hres n j
  have hB : (kollarRules hres).Correct := kollarRules_correct
  exact hB.divisorSpec n _ _ (isMaxOrderRedSpec_stageIn_maxOrderRed _ hB n) j

theorem locallyInIdealDerivations_withStructMap' {k : Type u} [Field k] {X : Scheme.{u}} {p p' : X ⟶ Spec (CommRingCat.of k)}
    (h : p = p') (θ : SchemeDerivation k X p) (N : X.IdealSheafData) :
    LocallyInIdealDerivations θ N → LocallyInIdealDerivations (withStructMap' h θ) N := by
  subst h
  intro H
  have : withStructMap' rfl θ = θ := by cases θ; rfl
  rw [this]; exact H

theorem locallyInIdealDerivations_congr_der {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
    (θ θ' : SchemeDerivation k X p) (h : θ'.der = θ.der) (N : X.IdealSheafData) :
    LocallyInIdealDerivations θ N → LocallyInIdealDerivations θ' N := by
  have : θ' = θ := by cases θ; cases θ'; cases h; rfl
  subst this; exact id

end Foliation.EquivariantResolution
