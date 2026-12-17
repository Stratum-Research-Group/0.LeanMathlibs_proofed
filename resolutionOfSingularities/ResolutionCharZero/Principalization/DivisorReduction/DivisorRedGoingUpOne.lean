import Mathlib
import Foliation.Compat.Blowups.BlowupProperties
import ResolutionCharZero.Blowup.BlowupPropertiesExtra
import Foliation.Compat.Blowups.StrictTransform
import ResolutionCharZero.Derivations.IdealSheafOrder
import ResolutionCharZero.Derivations.OrderComap
import ResolutionCharZero.Principalization.AlgorithmSpec
import ResolutionCharZero.Principalization.DivisorReduction.DivisorRedRestrict
import ResolutionCharZero.Principalization.DivisorReduction.DivisorRedStep
import ResolutionCharZero.Principalization.DivisorReduction.DivisorRedStepFacts
import ResolutionCharZero.Principalization.DivisorReduction.DivisorRedStepRules
import ResolutionCharZero.Principalization.DivisorReduction.GoingUpTransport
import ResolutionCharZero.Principalization.Seq.AmbientTower
import ResolutionCharZero.Principalization.Seq.BlowupData
import ResolutionCharZero.Principalization.Seq.ControlledFamily
import ResolutionCharZero.Principalization.Seq.MarkedSeq
import ResolutionCharZero.Principalization.Seq.MarkedTriple
import Foliation.Compat.Blowups.BlowupUniversalProperty
import ResolutionCharZero.StatementExtra

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

namespace DivisorRedStep

theorem coSupport_inter_ker_eq_empty_of_comap
    {S X : Scheme.{u}} (ι : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion ι]
    (J : X.IdealSheafData) (m : ℕ) (h : coSupport (J.comap ι) m = ∅) :
    coSupport J m ∩ (↑(Scheme.Hom.ker ι).support : Set ↥X) = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx hker
  have hcl : IsClosed (Set.range ⇑ι.base) :=
    (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding ι).isClosed_range
  have hx1 : x ∈ closure (Set.range ⇑ι.base) := by
    rw [Scheme.Hom.support_ker ι] at hker
    exact hker
  rw [hcl.closure_eq] at hx1
  obtain ⟨y, hy⟩ := hx1
  have hxo : (m : ℕ∞) ≤ orderAt J x := hx
  have h3 : (m : ℕ∞) ≤ orderAt (J.comap ι) y := by
    refine le_trans ?_ (orderAt_le_orderAt_comap ι J y)
    rw [hy]
    exact hxo
  have h4 : y ∈ coSupport (J.comap ι) m := h3
  rw [h] at h4
  exact h4

theorem coSupport_inter_ker_eq_empty_top
    (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u}) (hno : BlowupOfNoetherianIsNoetherian.{u})
    (T : MarkedTriple.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length) (s : (lowerTop T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hdiv : ∀ i < s.length,
      ∃ B : ((pushed hres hno T j hj (lowerIdealTop T) (lowerBdryTop T) s hpr).obj
          (i + 1)).IdealSheafData,
        Desingularization.Blowup.exceptionalIdeal
            ((pushed hres hno T j hj (lowerIdealTop T) (lowerBdryTop T) s hpr).map i)
            ((pushed hres hno T j hj (lowerIdealTop T) (lowerBdryTop T) s hpr).center i) ^ T.mult *
            B =
          (((pushed hres hno T j hj (lowerIdealTop T) (lowerBdryTop T) s hpr).ctrlIdeal
              (lowerIdealTop T) T.mult i).comap
            ((pushed hres hno T j hj (lowerIdealTop T) (lowerBdryTop T) s hpr).map i)))
    (hempty : coSupport (s.ideal s.length) T.mult = ∅) :
    coSupport
          ((pushed hres hno T j hj (lowerIdealTop T) (lowerBdryTop T) s hpr).ctrlIdeal
            T.ideal T.mult s.length)
          T.mult ∩
        (↑(Scheme.Hom.ker
              (pushedEmb hres hno T j hj (lowerIdealTop T) (lowerBdryTop T) s hpr
                s.length)).support :
          Set ↥((pushed hres hno T j hj (lowerIdealTop T) (lowerBdryTop T) s hpr).obj s.length)) =
      ∅ := by
  have hid : lowerIdealTop T = T.ideal := by
    show T.ideal.comap (CategoryStruct.id T.scheme) = T.ideal
    simp
  have hcomap := comap_ctrlIdeal_pushedEmb hres hno T j hj (lowerIdealTop T) (lowerBdryTop T)
    s hpr s.length le_rfl hdiv
  have hctrl :
      (pushed hres hno T j hj (lowerIdealTop T) (lowerBdryTop T) s hpr).ctrlIdeal
          T.ideal T.mult s.length =
        (pushed hres hno T j hj (lowerIdealTop T) (lowerBdryTop T) s hpr).ctrlIdeal
          (lowerIdealTop T) T.mult s.length :=
    congrArg
      (fun I => (pushed hres hno T j hj (lowerIdealTop T) (lowerBdryTop T) s hpr).ctrlIdeal
        I T.mult s.length) hid.symm
  refine coSupport_inter_ker_eq_empty_of_comap
    (pushedEmb hres hno T j hj (lowerIdealTop T) (lowerBdryTop T) s hpr s.length) _ T.mult ?_
  rw [hctrl, hcomap]
  exact hempty

theorem coSupport_inter_ker_eq_empty_pre
    (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u}) (hno : BlowupOfNoetherianIsNoetherian.{u})
    (T : MarkedTriple.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : Desingularization.Blowup.IsBlowupAlongIdealSheaf (CategoryStruct.id T.scheme) (preIdeal T j hj))
    (s : (lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hdiv : ∀ i < s.length,
      ∃ B : ((pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr).obj
          (i + 1)).IdealSheafData,
        Desingularization.Blowup.exceptionalIdeal
            ((pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr).map i)
            ((pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr).center i) ^
              T.mult * B =
          (((pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr).ctrlIdeal
              (lowerIdealPre T j hj) T.mult i).comap
            ((pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr).map i)))
    (hone :
      (BlowupData.prepend (preIdeal T j hj) hb
            (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)).ctrlIdeal
          T.ideal T.mult 1 =
        (lowerIdealPre T j hj).comap
          (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr).isoZero.hom)
    (hempty : coSupport (s.ideal s.length) T.mult = ∅) :
    coSupport
          ((BlowupData.prepend (preIdeal T j hj) hb
                (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s
                  hpr)).ctrlIdeal
            T.ideal T.mult (s.length + 1))
          T.mult ∩
        (↑(Scheme.Hom.ker
              (pushedEmb hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr
                s.length)).support :
          Set ↥((pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr).obj
            s.length)) =
      ∅ := by
  have h1 := BlowupData.ctrlIdeal_prepend_succ (preIdeal T j hj) hb
    (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)
    T.ideal (lowerIdealPre T j hj) T.mult hone s.length
  have h2 := comap_ctrlIdeal_pushedEmb hres hno T j hj (lowerIdealPre T j hj)
    (lowerBdryPre T j hj) s hpr s.length le_rfl hdiv
  refine coSupport_inter_ker_eq_empty_of_comap
    (pushedEmb hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr s.length)
    _ T.mult ?_
  rw [h1, h2]
  exact hempty

end DivisorRedStep

end Hironaka
