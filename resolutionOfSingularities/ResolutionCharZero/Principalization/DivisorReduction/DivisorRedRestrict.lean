import Mathlib
import Foliation.Compat.Blowups.BlowupProperties
import ResolutionCharZero.Blowup.BlowupPropertiesExtra
import ResolutionCharZero.Blowup.SeqRel
import ResolutionCharZero.Blowup.Sequence
import Foliation.Compat.Blowups.StrictTransform
import ResolutionCharZero.Charts.ControlledTransform
import Foliation.Compat.Blowups.IdealSheafData
import Foliation.Compat.Blowups.SchemeMorphismProperties
import ResolutionCharZero.Principalization.AlgorithmSpec
import ResolutionCharZero.Principalization.DivisorReduction.DivisorRedStep
import ResolutionCharZero.Principalization.DivisorReduction.DivisorRedStepFacts
import ResolutionCharZero.Principalization.Seq.AmbientTower
import ResolutionCharZero.Principalization.Seq.BlowupData
import ResolutionCharZero.Principalization.Seq.ControlledFamily
import ResolutionCharZero.Principalization.Seq.MarkedSeq
import ResolutionCharZero.Principalization.Seq.MarkedTriple
import Foliation.Compat.Blowups.BlowupUniversalProperty
import ResolutionCharZero.StatementExtra

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

theorem comap_exceptionalIdeal_of_closedImmersionSquare
    {S S' X X' : Scheme.{u}} (i : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion i]
    (i' : S' ⟶ X') (p : X' ⟶ X) (q : S' ⟶ S) (hsq : i' ≫ p = q ≫ i)
    (Z : S.IdealSheafData) :
    (Desingularization.Blowup.exceptionalIdeal p (Z.map i)).comap i' = Desingularization.Blowup.exceptionalIdeal q Z := by
  rw [Desingularization.Blowup.exceptionalIdeal_eq_comap, Desingularization.Blowup.exceptionalIdeal_eq_comap, ← Scheme.IdealSheafData.comap_comp, hsq,
    Scheme.IdealSheafData.comap_comp, Desingularization.Blowup.comap_map_of_isClosedImmersion]

theorem comap_controlledTransform_of_closedImmersionSquare
    {S S' X X' : Scheme.{u}} (i : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion i]
    (i' : S' ⟶ X') (p : X' ⟶ X) (q : S' ⟶ S) (hsq : i' ≫ p = q ≫ i)
    (Z : S.IdealSheafData) (hcart : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (Desingularization.Blowup.exceptionalIdeal q Z))
    (m : ℕ) (A : X.IdealSheafData) (A' : X'.IdealSheafData) (J' : S'.IdealSheafData)
    (hA : Desingularization.Blowup.exceptionalIdeal p (Z.map i) ^ m * A' = A.comap p)
    (hJ : Desingularization.Blowup.exceptionalIdeal q Z ^ m * J' = (A.comap i).comap q) :
    A'.comap i' = J' := by
  have h1 : (Desingularization.Blowup.exceptionalIdeal p (Z.map i) ^ m * A').comap i' = (A.comap p).comap i' := by
    rw [hA]
  rw [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_pow,
    comap_exceptionalIdeal_of_closedImmersionSquare i i' p q hsq Z,
    ← Scheme.IdealSheafData.comap_comp, hsq, Scheme.IdealSheafData.comap_comp] at h1
  have h2 : Desingularization.Blowup.exceptionalIdeal q Z ^ m * A'.comap i' = Desingularization.Blowup.exceptionalIdeal q Z ^ m * J' := by
    rw [h1, hJ]
  exact (Hironaka.IsEffectiveCartier.eq_of_mul_eq_mul (hF := ((Hironaka.IsEffectiveCartier.pow (hF := hcart)) m))) h2

namespace DivisorRedStep

variable (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u}) (hno : BlowupOfNoetherianIsNoetherian.{u})
    (T : MarkedTriple.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData) (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)

theorem pushedEmb_comp_map (t : ℕ) :
    pushedEmb hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
        (pushed hres hno T j hj I₀ E₀ s hpr).map t =
      s.blowupMap t ≫ pushedEmb hres hno T j hj I₀ E₀ s hpr t :=
  ambientEmb_comp_map (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupData.ofMarkedSeq s).toBlowupData hres hno hpr t

instance instIsClosedImmersionPushedEmb (t : ℕ) :
    AlgebraicGeometry.IsClosedImmersion (pushedEmb hres hno T j hj I₀ E₀ s hpr t) :=
  isClosedImmersion_ambientEmb (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupData.ofMarkedSeq s).toBlowupData hres hno hpr t

theorem pushedEmb_zero :
    pushedEmb hres hno T j hj I₀ E₀ s hpr 0 =
      s.isoZero.hom ≫ (T.boundary.get ⟨j, hj⟩).subschemeι :=
  ambientEmb_zero (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupData.ofMarkedSeq s).toBlowupData hres hno hpr

private theorem pushed_isoZero_hom :
    (pushed hres hno T j hj I₀ E₀ s hpr).isoZero.hom = 𝟙 T.scheme :=
  congrArg Iso.hom (ambientTower_isoZero (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupData.ofMarkedSeq s).toBlowupData hres hno hpr)

theorem comap_ctrlIdeal_pushedEmb (t : ℕ) (ht : t ≤ s.length)
    (hdiv : ∀ i < t, ∃ B : ((pushed hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      Desingularization.Blowup.exceptionalIdeal ((pushed hres hno T j hj I₀ E₀ s hpr).map i)
          ((pushed hres hno T j hj I₀ E₀ s hpr).center i) ^ T.mult * B =
        (((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult i).comap
          ((pushed hres hno T j hj I₀ E₀ s hpr).map i))) :
    ((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult t).comap
        (pushedEmb hres hno T j hj I₀ E₀ s hpr t) = s.ideal t := by
  revert ht hdiv
  induction t with
  | zero =>
    intro ht hdiv
    have e1 : ((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult 0).comap
        (pushedEmb hres hno T j hj I₀ E₀ s hpr 0) =
          I₀.comap (pushedEmb hres hno T j hj I₀ E₀ s hpr 0 ≫
            (pushed hres hno T j hj I₀ E₀ s hpr).isoZero.hom) := by
      rw [BlowupData.ctrlIdeal_zero]
      exact (Scheme.IdealSheafData.comap_comp ..).symm
    have e2 : pushedEmb hres hno T j hj I₀ E₀ s hpr 0 ≫
        (pushed hres hno T j hj I₀ E₀ s hpr).isoZero.hom =
          s.isoZero.hom ≫ (T.boundary.get ⟨j, hj⟩).subschemeι := by
      rw [pushed_isoZero_hom hres hno T j hj I₀ E₀ s hpr,
        pushedEmb_zero hres hno T j hj I₀ E₀ s hpr]
      exact Category.comp_id _
    have e3 : s.ideal 0 =
        I₀.comap (s.isoZero.hom ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) :=
      s.ideal_zero.trans (Scheme.IdealSheafData.comap_comp ..).symm
    exact e1.trans ((congrArg (fun f => I₀.comap f) e2).trans e3.symm)
  | succ t IH =>
    intro ht hdiv
    have hts : t < s.length := ht
    have hIH : ((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult t).comap
        (pushedEmb hres hno T j hj I₀ E₀ s hpr t) = s.ideal t :=
      IH (Nat.le_of_succ_le ht) (fun i hi => hdiv i (Nat.lt_succ_of_lt hi))
    have h0 := BlowupData.pow_mul_ctrlIdeal_succ (pushed hres hno T j hj I₀ E₀ s hpr) I₀ T.mult t
      (hdiv t (Nat.lt_succ_self t))
    rw [pushed_center_eq_imageIdeal_pushedEmb hres hno T j hj I₀ E₀ s hpr t] at h0
    have hJ : Desingularization.Blowup.exceptionalIdeal (s.blowupMap t) (s.center t) ^ T.mult * s.ideal (t + 1) =
        (((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult t).comap
          (pushedEmb hres hno T j hj I₀ E₀ s hpr t)).comap (s.blowupMap t) := by
      rw [hIH]
      exact s.ideal_succ t hts
    exact comap_controlledTransform_of_closedImmersionSquare
      (pushedEmb hres hno T j hj I₀ E₀ s hpr t)
      (pushedEmb hres hno T j hj I₀ E₀ s hpr (t + 1))
      ((pushed hres hno T j hj I₀ E₀ s hpr).map t) (s.blowupMap t)
      (pushedEmb_comp_map hres hno T j hj I₀ E₀ s hpr t) (s.center t)
      (isEffectiveCartier_exceptionalIdeal (s.isBlowup_blowupMap t hts)) T.mult
      ((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult t)
      ((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult (t + 1))
      (s.ideal (t + 1)) h0 hJ

end DivisorRedStep

end Hironaka

end
