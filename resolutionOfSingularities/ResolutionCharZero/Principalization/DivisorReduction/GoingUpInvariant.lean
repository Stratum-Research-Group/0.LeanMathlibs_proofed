import Mathlib
import Foliation.Compat.Blowups.BlowupExistence
import Foliation.Compat.Blowups.BlowupProperties
import ResolutionCharZero.Blowup.BlowupPropertiesExtra
import ResolutionCharZero.Blowup.SeqRel
import ResolutionCharZero.Blowup.StrictTransform
import Foliation.Compat.Blowups.StrictTransform
import ResolutionCharZero.Charts.ControlledTransform
import ResolutionCharZero.Coordinates.SNC
import ResolutionCharZero.Coordinates.SNCUnit
import ResolutionCharZero.Derivations.CenterOrderCompare
import ResolutionCharZero.Derivations.DerivativeIdealSheaf
import ResolutionCharZero.Derivations.IdealSheafOrder
import ResolutionCharZero.Derivations.LogDerivativeIdealSheaf
import Foliation.Compat.Blowups.IdealSheafData
import ResolutionCharZero.MaximalContact.BalancedInvariant
import ResolutionCharZero.Principalization.AlgorithmSpec
import ResolutionCharZero.Principalization.DivisorReduction.DivisorRedRestrict
import ResolutionCharZero.Principalization.DivisorReduction.DivisorRedStep
import ResolutionCharZero.Principalization.DivisorReduction.DivisorRedStepFacts
import ResolutionCharZero.Principalization.DivisorReduction.GoingUpBasics
import ResolutionCharZero.Principalization.DivisorReduction.GoingUpControlled
import ResolutionCharZero.Principalization.DivisorReduction.GoingUpOrderCompare
import ResolutionCharZero.Principalization.DivisorReduction.GoingUpPackage
import ResolutionCharZero.Principalization.DivisorReduction.GoingUpRestrictedPieces
import ResolutionCharZero.Principalization.DivisorReduction.GoingUpTransport
import ResolutionCharZero.Principalization.DivisorReduction.SNCMoveFront
import ResolutionCharZero.Principalization.Seq.AmbientTower
import ResolutionCharZero.Principalization.Seq.BlowupData
import ResolutionCharZero.Principalization.Seq.ControlledFamily
import ResolutionCharZero.Principalization.Seq.IsoInvariant
import ResolutionCharZero.Principalization.Seq.MarkedSeq
import ResolutionCharZero.Principalization.Seq.MarkedTriple
import Foliation.Compat.Blowups.BlowupUniversalProperty
import ResolutionCharZero.StatementExtra

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

theorem comap_hom_iso_eq_top_iff {X Y : Scheme.{u}} (e : X ≅ Y) (J : Y.IdealSheafData) :
    J.comap e.hom = ⊤ ↔ J = ⊤ := by
  constructor
  · intro h
    have h2 : J.comap (e.inv ≫ e.hom) = (J.comap e.hom).comap e.inv := by
      rw [Scheme.IdealSheafData.comap_comp]
    rw [e.inv_hom_id, Scheme.IdealSheafData.comap_id, h,
      Scheme.IdealSheafData.comap_top] at h2
    exact h2
  · rintro rfl
    exact Scheme.IdealSheafData.comap_top ..

private theorem nonUnitPart_cons_of_eq_top {X : Scheme.{u}} {D : X.IdealSheafData}
    (h : D = ⊤) (E : List X.IdealSheafData) :
    nonUnitPart (D :: E) = nonUnitPart E := by
  subst h
  simp [nonUnitPart]

private theorem nonUnitPart_cons_of_ne_top {X : Scheme.{u}} {D : X.IdealSheafData}
    (h : D ≠ ⊤) (E : List X.IdealSheafData) :
    nonUnitPart (D :: E) = D :: nonUnitPart E := by
  simp [nonUnitPart, h]

theorem nonUnitPart_map_comap_hom_iso {X Y : Scheme.{u}} (e : X ≅ Y)
    (E : List Y.IdealSheafData) :
    nonUnitPart (List.map (fun D => D.comap e.hom) E) =
      List.map (fun D => D.comap e.hom) (nonUnitPart E) := by
  induction E with
  | nil => simp [nonUnitPart]
  | cons D E ih =>
    by_cases h : D = ⊤
    · have h' : D.comap e.hom = ⊤ := (comap_hom_iso_eq_top_iff e D).mpr h
      simp only [List.map_cons, nonUnitPart_cons_of_eq_top h,
        nonUnitPart_cons_of_eq_top h', ih]
    · have h' : D.comap e.hom ≠ ⊤ := fun hc => h ((comap_hom_iso_eq_top_iff e D).mp hc)
      simp only [List.map_cons, nonUnitPart_cons_of_ne_top h,
        nonUnitPart_cons_of_ne_top h', ih]

private theorem nonUnitPart_append {Y : Scheme.{u}} (A B : List Y.IdealSheafData) :
    nonUnitPart (A ++ B) = nonUnitPart A ++ nonUnitPart B := by
  simp only [nonUnitPart, List.filter_append]

private theorem nonUnitPart_cons_congr {Y : Scheme.{u}} (a : Y.IdealSheafData)
    {L L' : List Y.IdealSheafData} (h : nonUnitPart L = nonUnitPart L') :
    nonUnitPart (a :: L) = nonUnitPart (a :: L') := by
  by_cases ha : a = ⊤
  · rw [nonUnitPart_cons_of_eq_top ha L, nonUnitPart_cons_of_eq_top ha L']
    exact h
  · rw [nonUnitPart_cons_of_ne_top ha L, nonUnitPart_cons_of_ne_top ha L', h]

private theorem nonUnitPart_map_nonUnitPart {X Y : Scheme.{u}}
    (f : X.IdealSheafData → Y.IdealSheafData) (hf : f ⊤ = ⊤) (E : List X.IdealSheafData) :
    nonUnitPart (List.map f E) = nonUnitPart (List.map f (nonUnitPart E)) := by
  induction E with
  | nil => simp [nonUnitPart]
  | cons a E ih =>
    by_cases ha : a = ⊤
    · have h1 : nonUnitPart (a :: E) = nonUnitPart E := nonUnitPart_cons_of_eq_top ha E
      have h2 : f a = ⊤ := by rw [ha]; exact hf
      have h3 : nonUnitPart (List.map f (a :: E)) = nonUnitPart (List.map f E) := by
        rw [List.map_cons]
        exact nonUnitPart_cons_of_eq_top h2 (List.map f E)
      rw [h1, h3]
      exact ih
    · have h1 : nonUnitPart (a :: E) = a :: nonUnitPart E := nonUnitPart_cons_of_ne_top ha E
      rw [h1]
      simp only [List.map_cons]
      exact nonUnitPart_cons_congr (f a) ih

theorem nonUnitPart_map_append_congr {X Y : Scheme.{u}}
    (f : X.IdealSheafData → Y.IdealSheafData) (hf : f ⊤ = ⊤) (D : Y.IdealSheafData)
    (E E' : List X.IdealSheafData) (h : nonUnitPart E = nonUnitPart E') :
    nonUnitPart (List.map f E ++ [D]) = nonUnitPart (List.map f E' ++ [D]) := by
  rw [nonUnitPart_append (List.map f E) [D], nonUnitPart_append (List.map f E') [D],
    nonUnitPart_map_nonUnitPart f hf E, nonUnitPart_map_nonUnitPart f hf E', h]

namespace DivisorRedStep

theorem ker_restrictedEmb_le_center (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (U₀ : (s.toBlowupSeq.obj 0).Opens)
    (hU : IsClosed ((U₀ : Set ↥(s.toBlowupSeq.obj 0)))) (hm : 1 ≤ T.mult)
    (hsupp : (((s.ideal 0).support : Set ↥(s.toBlowupSeq.obj 0))) ⊆
      (U₀ : Set ↥(s.toBlowupSeq.obj 0)))
    (t : ℕ) (ht : t < s.length) :
    Scheme.Hom.ker (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t) ≤
      (pushed hres hno T j hj I₀ E₀ s hpr).center t := by
  have hlt : t < s.toBlowupSeq.length := ht
  have hc := pushed_center_eq_imageIdeal_restricted T j hj I₀ E₀ s hres hno hpr U₀ hU hm hsupp t hlt
  rw [hc, imageIdeal_eq_ker_subschemeι_comp]
  exact Scheme.Hom.le_ker_comp _ _

structure GoingUpInv (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structMap]
    [AlgebraicGeometry.LocallyOfFiniteType T.structMap]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (U₀ : (s.toBlowupSeq.obj 0).Opens) (t : ℕ) : Prop where
  divDeriv : ∀ l ≤ T.mult, ∀ i < t,
    ∃ B : ((pushed hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      Desingularization.Blowup.exceptionalIdeal ((pushed hres hno T j hj I₀ E₀ s hpr).map i)
          ((pushed hres hno T j hj I₀ E₀ s hpr).center i) ^ (T.mult - l) * B =
        (pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l i).comap
          ((pushed hres hno T j hj I₀ E₀ s hpr).map i)
  idx_lt : j < ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t).length
  deriv_le : ∀ [_instFt : AlgebraicGeometry.LocallyOfFiniteType
        (pushedStructMap hres hno T j hj I₀ E₀ s hpr t)], ∀ n < T.mult,
      derivIdealSheafIter T.base (pushedStructMap hres hno T j hj I₀ E₀ s hpr t) n
          ((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult t) ≤
        ⨆ l ≤ n, logDerivIdealSheafIter T.base
          (pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
          (Scheme.Hom.ker (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t)) (n - l)
          (pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t)
  comap_eraseIdx :
    nonUnitPart (List.map (fun D => D.comap (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t))
        (((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t).eraseIdx j)) =
      nonUnitPart (List.map (fun D => D.comap (piece T j hj I₀ E₀ s U₀ t).ι) (s.boundary t))
  snc_bdry : IsSNCPosition (pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
      ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t)
  bdry_getElem : ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t)[j]'idx_lt =
      Scheme.Hom.ker (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t)
  smooth_structMap :
    AlgebraicGeometry.Smooth (pushedStructMap hres hno T j hj I₀ E₀ s hpr t)

namespace GoingUpInv

theorem divCtrl {hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u}}
    {hno : BlowupOfNoetherianIsNoetherian.{u}} {T : MarkedTriple.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structMap]
    [AlgebraicGeometry.LocallyOfFiniteType T.structMap]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (lowerTriple T j hj I₀ E₀).Seq}
    {hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters}
    {U₀ : (s.toBlowupSeq.obj 0).Opens} {t : ℕ}
    (hinv : GoingUpInv hres hno T j hj I₀ E₀ s hpr U₀ t) :
    ∀ i < t, ∃ B : ((pushed hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      Desingularization.Blowup.exceptionalIdeal ((pushed hres hno T j hj I₀ E₀ s hpr).map i)
          ((pushed hres hno T j hj I₀ E₀ s hpr).center i) ^ T.mult * B =
        ((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult i).comap
          ((pushed hres hno T j hj I₀ E₀ s hpr).map i) := by
  intro i hi
  obtain ⟨B, hB⟩ := hinv.divDeriv 0 (Nat.zero_le _) i hi
  refine ⟨B, ?_⟩
  have h0 : pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr 0 i =
      (pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult i :=
    pushedDerivIdeal_zero_eq_ctrlIdeal hres hno T j hj I₀ E₀ s hpr i
  simp only [Nat.sub_zero] at hB
  rw [hB, h0]

private theorem comap_comap_of_commSq {X A A' B : Scheme.{u}} (ι : A' ⟶ A) (p : A ⟶ X)
    (q : A' ⟶ B) (e : B ⟶ X) (I : X.IdealSheafData) (hsq : ι ≫ p = q ≫ e) :
    (I.comap p).comap ι = (I.comap e).comap q := by
  rw [← Scheme.IdealSheafData.comap_comp, hsq, Scheme.IdealSheafData.comap_comp]

private theorem comap_eq_of_pow_mul_comap_eq {A A' B B' : Scheme.{u}} (m : ℕ)
    (π : B ⟶ A) (ιA : A' ⟶ A) (ιB : B' ⟶ B) (ρ : B' ⟶ A')
    (C J : A.IdealSheafData) (J' : B.IdealSheafData)
    (c jt : A'.IdealSheafData) (jt' : B'.IdealSheafData)
    (hsq : ιB ≫ π = ρ ≫ ιA)
    (hcen : C.comap ιA = c)
    (hprev : J.comap ιA = jt)
    (hpow : Desingularization.Blowup.exceptionalIdeal π C ^ m * J' = J.comap π)
    (hsucc : Desingularization.Blowup.exceptionalIdeal ρ c ^ m * jt' = jt.comap ρ)
    (hcart : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (Desingularization.Blowup.exceptionalIdeal ρ c)) :
    J'.comap ιB = jt' := by
  have hexc : (Desingularization.Blowup.exceptionalIdeal π C).comap ιB = Desingularization.Blowup.exceptionalIdeal ρ c := by
    rw [Desingularization.Blowup.exceptionalIdeal_eq_comap, Desingularization.Blowup.exceptionalIdeal_eq_comap, ← Scheme.IdealSheafData.comap_comp, hsq,
      Scheme.IdealSheafData.comap_comp, hcen]
  have hkey : Desingularization.Blowup.exceptionalIdeal ρ c ^ m * J'.comap ιB = Desingularization.Blowup.exceptionalIdeal ρ c ^ m * jt' := by
    rw [hsucc, ← hexc, ← Scheme.IdealSheafData.comap_pow, ← Scheme.IdealSheafData.comap_mul,
      hpow, ← Scheme.IdealSheafData.comap_comp, hsq, Scheme.IdealSheafData.comap_comp, hprev]
  exact (Hironaka.IsEffectiveCartier.eq_of_mul_eq_mul (hF := ((Hironaka.IsEffectiveCartier.pow (hF := hcart)) m))) hkey

private theorem comap_ctrlIdeal_pushedEmb
    (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters) (t : ℕ) :
    t ≤ s.length →
    (∀ i < t, ∃ B : ((pushed hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      Desingularization.Blowup.exceptionalIdeal ((pushed hres hno T j hj I₀ E₀ s hpr).map i)
          ((pushed hres hno T j hj I₀ E₀ s hpr).center i) ^ T.mult * B =
        ((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult i).comap
          ((pushed hres hno T j hj I₀ E₀ s hpr).map i)) →
    ((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult t).comap
        (pushedEmb hres hno T j hj I₀ E₀ s hpr t) = s.ideal t := by
  induction t with
  | zero =>
      intro _ _
      have hs0 : s.structMap 0 = s.isoZero.hom := by
        rw [← BlowupData.ofSeq_proj s.toBlowupSeq 0, BlowupData.proj_zero,
          BlowupData.ofSeq_isoZero]
      have hsq := (pushedEmb_comp_proj hres hno T j hj I₀ E₀ s hpr 0).trans
        (congrArg (fun f => f ≫ divEmb T j hj I₀ E₀) hs0)
      have hb := comap_comap_of_commSq (pushedEmb hres hno T j hj I₀ E₀ s hpr 0)
        ((pushed hres hno T j hj I₀ E₀ s hpr).proj 0) s.isoZero.hom
        (divEmb T j hj I₀ E₀) I₀ hsq
      rw [BlowupData.proj_zero] at hb
      rw [BlowupData.ctrlIdeal_zero]
      exact hb.trans s.ideal_zero.symm
  | succ t ih =>
      intro ht hdiv
      have htlt : t < s.length := Nat.lt_of_succ_le ht
      have hprev := ih (Nat.le_of_lt htlt) (fun i hi => hdiv i (Nat.lt_succ_of_lt hi))
      have := isClosedImmersion_pushedEmb_of_properCenters hres hno T j hj I₀ E₀ s hpr t
      have hcen : ((pushed hres hno T j hj I₀ E₀ s hpr).center t).comap
            (pushedEmb hres hno T j hj I₀ E₀ s hpr t) = s.center t := by
        rw [pushed_center_eq_imageIdeal_pushedEmb]
        exact Desingularization.Blowup.comap_map_of_isClosedImmersion _ _
      have hpow : Desingularization.Blowup.exceptionalIdeal ((pushed hres hno T j hj I₀ E₀ s hpr).map t)
              ((pushed hres hno T j hj I₀ E₀ s hpr).center t) ^ T.mult *
            (pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult (t + 1) =
          ((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult t).comap
            ((pushed hres hno T j hj I₀ E₀ s hpr).map t) :=
        BlowupData.pow_mul_ctrlIdeal_succ (pushed hres hno T j hj I₀ E₀ s hpr) I₀ T.mult t
          (hdiv t (Nat.lt_succ_self t))
      have hblow : Desingularization.Blowup.IsBlowupAlongIdealSheaf (s.blowupMap t) (s.center t) :=
        (MarkedBlowupData.ofMarkedSeq s).toBlowupData.isBlowup t
          (by rw [MarkedBlowupData.ofMarkedSeq_length]; exact htlt)
      exact comap_eq_of_pow_mul_comap_eq T.mult ((pushed hres hno T j hj I₀ E₀ s hpr).map t)
        (pushedEmb hres hno T j hj I₀ E₀ s hpr t)
        (pushedEmb hres hno T j hj I₀ E₀ s hpr (t + 1)) (s.blowupMap t)
        ((pushed hres hno T j hj I₀ E₀ s hpr).center t)
        ((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult t)
        ((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult (t + 1))
        (s.center t) (s.ideal t) (s.ideal (t + 1))
        (pushedEmb_comp_map hres hno T j hj I₀ E₀ s hpr t) hcen hprev hpow
        (s.ideal_succ t htlt) (isEffectiveCartier_exceptionalIdeal hblow)

theorem comap_ctrlIdeal {hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u}}
    {hno : BlowupOfNoetherianIsNoetherian.{u}} {T : MarkedTriple.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structMap]
    [AlgebraicGeometry.LocallyOfFiniteType T.structMap]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (lowerTriple T j hj I₀ E₀).Seq}
    {hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters}
    {U₀ : (s.toBlowupSeq.obj 0).Opens} {t : ℕ}
    (hinv : GoingUpInv hres hno T j hj I₀ E₀ s hpr U₀ t) (ht : t ≤ s.length) :
    ((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult t).comap
        (pushedEmb hres hno T j hj I₀ E₀ s hpr t) = s.ideal t :=
  GoingUpInv.comap_ctrlIdeal_pushedEmb hres hno T j hj I₀ E₀ s hpr t ht hinv.divCtrl

theorem comap_ctrlIdeal_restrictedEmb {hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u}}
    {hno : BlowupOfNoetherianIsNoetherian.{u}} {T : MarkedTriple.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structMap]
    [AlgebraicGeometry.LocallyOfFiniteType T.structMap]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (lowerTriple T j hj I₀ E₀).Seq}
    {hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters}
    {U₀ : (s.toBlowupSeq.obj 0).Opens} {t : ℕ}
    (hinv : GoingUpInv hres hno T j hj I₀ E₀ s hpr U₀ t) (ht : t ≤ s.length) :
    ((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult t).comap
        (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t) =
      (s.ideal t).comap (piece T j hj I₀ E₀ s U₀ t).ι := by
  refine Eq.trans (Scheme.IdealSheafData.comap_comp ..) ?_
  exact congrArg
    (fun I : (s.toBlowupSeq.obj t).IdealSheafData =>
      I.comap (piece T j hj I₀ E₀ s U₀ t).ι)
    (comap_ctrlIdeal hinv ht)

theorem support_center_subset_coSupport {hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u}}
    {hno : BlowupOfNoetherianIsNoetherian.{u}} {T : MarkedTriple.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structMap]
    [AlgebraicGeometry.LocallyOfFiniteType T.structMap] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (lowerTriple T j hj I₀ E₀).Seq}
    {hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters}
    {U₀ : (s.toBlowupSeq.obj 0).Opens} {t : ℕ}
    (hinv : GoingUpInv hres hno T j hj I₀ E₀ s hpr U₀ t)
    (hbal : IsDBalanced T.base T.structMap I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (lowerTriple T j hj I₀ E₀).Valid)
    (hU : IsClosed ((U₀ : Set ↥(s.toBlowupSeq.obj 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toBlowupSeq.obj 0))) ⊆
      (U₀ : Set ↥(s.toBlowupSeq.obj 0)))
    (ht : t < s.length) :
    (↑((pushed hres hno T j hj I₀ E₀ s hpr).center t).support :
        Set ↥((pushed hres hno T j hj I₀ E₀ s hpr).obj t)) ⊆
      coSupport ((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult t) T.mult := by
  have ht' : t < s.toBlowupSeq.length := ht
  have htle : t ≤ s.length := le_of_lt ht
  have hmpos : 0 < T.mult := hm
  have : AlgebraicGeometry.Smooth (pushedStructMap hres hno T j hj I₀ E₀ s hpr t) :=
    hinv.smooth_structMap
  have : AlgebraicGeometry.IsClosedImmersion
      (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t) :=
    isClosedImmersion_restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ hU t
  have : AlgebraicGeometry.Smooth
      (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        pushedStructMap hres hno T j hj I₀ E₀ s hpr t) := by
    rw [restrictedEmb_comp_pushedStructMap T j hj I₀ E₀ s hres hno hpr U₀ t]
    exact smooth_piece_structMap T j hj I₀ E₀ s U₀ hV t (le_of_lt ht')
  have hdom := hinv.deriv_le (T.mult - 1) (Nat.sub_lt hmpos Nat.one_pos)
  have hbal' : ∀ l < T.mult,
      pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t ^ T.mult ≤
        (pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult t ^ (T.mult - l) := by
    intro l hl
    exact pow_pushedDerivIdeal_le_pow_ctrlIdeal hres hno T j hj I₀ E₀ s hpr hbal l hl t htle
      (hinv.divCtrl) (hinv.divDeriv l (le_of_lt hl))
  have hc : (pushed hres hno T j hj I₀ E₀ s hpr).center t =
      imageIdeal (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t)
        ((s.toBlowupSeq.center t).comap (piece T j hj I₀ E₀ s U₀ t).ι) :=
    pushed_center_eq_imageIdeal_restricted T j hj I₀ E₀ s hres hno hpr U₀ hU hm hsupp t ht'
  have hkey : ((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult t).comap
      (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t) =
      (s.ideal t).comap (piece T j hj I₀ E₀ s U₀ t).ι :=
    comap_ctrlIdeal_restrictedEmb hinv htle
  intro x hx
  rw [hc, support_imageIdeal_eq_image_support] at hx
  obtain ⟨y, hy0, rfl⟩ := hx
  have hy1 : y ∈ coSupport ((s.ideal t).comap (piece T j hj I₀ E₀ s U₀ t).ι) T.mult :=
    support_center_comap_piece_subset_coSupport T j hj I₀ E₀ s U₀ hV t ht' hy0
  have hy2 : y ∈ coSupport
      (((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult t).comap
        (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t)) T.mult := by
    rw [hkey]
    exact hy1
  exact mem_coSupport_image_of_mem_coSupport_comap T.base
    (pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
    (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t) T.mult hm
    ((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult t)
    (fun l => pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t) hdom hbal' y hy2

private theorem ker_comp_eq_ker_subschemeι_comp {A S P : Scheme.{u}} (g : A ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion g] (f : S ⟶ P) :
    Scheme.Hom.ker (g ≫ f) = Scheme.Hom.ker ((Scheme.Hom.ker g).subschemeι ≫ f) := by
  symm
  rw [← kerSubschemeIso_hom_comp g, Category.assoc, Scheme.Hom.ker_comp_of_isIso]

private theorem imageIdeal_iso_hom_comp_eq {A S P : Scheme.{u}} (e : A ≅ S) (f : S ⟶ P)
    (C : A.IdealSheafData) :
    imageIdeal (e.hom ≫ f) C = imageIdeal f (C.comap e.inv) := by
  have : AlgebraicGeometry.IsClosedImmersion (C.subschemeι ≫ e.hom) := inferInstance
  have hker : Scheme.Hom.ker (C.subschemeι ≫ e.hom) = C.comap e.inv := by
    rw [← imageIdeal_eq_ker_subschemeι_comp]
    exact imageIdeal_hom_eq_comap_inv e C
  rw [imageIdeal_eq_ker_subschemeι_comp, imageIdeal_eq_ker_subschemeι_comp, ← Category.assoc,
    ker_comp_eq_ker_subschemeι_comp (C.subschemeι ≫ e.hom) f, hker]

theorem hasSNCWith_center_cons {hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u}}
    {hno : BlowupOfNoetherianIsNoetherian.{u}} {T : MarkedTriple.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structMap]
    [AlgebraicGeometry.LocallyOfFiniteType T.structMap] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (lowerTriple T j hj I₀ E₀).Seq}
    {hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters}
    {U₀ : (s.toBlowupSeq.obj 0).Opens} {t : ℕ}
    (hinv : GoingUpInv hres hno T j hj I₀ E₀ s hpr U₀ t)
    (hlift : SNCLiftsFromDivisor.{u}) (hm : 1 ≤ T.mult)
    (hV : (lowerTriple T j hj I₀ E₀).Valid)
    (hU : IsClosed ((U₀ : Set ↥(s.toBlowupSeq.obj 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toBlowupSeq.obj 0))) ⊆
      (U₀ : Set ↥(s.toBlowupSeq.obj 0)))
    (ht : t < s.length) :
    HasSNCWith (pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
      ((pushed hres hno T j hj I₀ E₀ s hpr).center t)
      (Scheme.Hom.ker (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t) ::
        ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t).eraseIdx j) := by
  have ht' : t < s.toBlowupSeq.length := ht
  have hsm : AlgebraicGeometry.Smooth (pushedStructMap hres hno T j hj I₀ E₀ s hpr t) :=
    hinv.smooth_structMap
  have hci : AlgebraicGeometry.IsClosedImmersion
      (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t) :=
    isClosedImmersion_restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ hU t
  obtain ⟨e, he⟩ :
      ∃ e : _ ≅ (Scheme.Hom.ker
          (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t)).subscheme,
        e.hom ≫ (Scheme.Hom.ker (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι =
          restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t :=
    ⟨(kerSubschemeIso (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t)).symm,
      kerSubschemeIso_inv_comp (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t)⟩
  have hcomp : e.inv ≫ restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t =
      (Scheme.Hom.ker (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι := by
    calc e.inv ≫ restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t
        = e.inv ≫ (e.hom ≫
            (Scheme.Hom.ker (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι) := by
          rw [he]
      _ = (Scheme.Hom.ker (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι := by
          rw [Iso.inv_hom_id_assoc]
  have hsncE : IsSNCPosition (pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
      (Scheme.Hom.ker (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t) ::
        ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t).eraseIdx j) := by
    have h1 := isSNCPosition_moveToFront (pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
      ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t) j hinv.idx_lt hinv.snc_bdry
    rwa [moveToFront_eq_cons _ _ hinv.idx_lt, hinv.bdry_getElem] at h1
  have hpiece2 : HasSNCWith
      (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
      ((s.toBlowupSeq.center t).comap (piece T j hj I₀ E₀ s U₀ t).ι)
      (List.map (fun D => D.comap (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t))
        (((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t).eraseIdx j)) := by
    rw [restrictedEmb_comp_pushedStructMap T j hj I₀ E₀ s hres hno hpr U₀ t]
    exact hasSNCWith_of_nonUnitPart_eq _ _ _ _ hinv.comap_eraseIdx.symm
      (hasSNCWith_piece T j hj I₀ E₀ s U₀ hV t ht')
  have hq : e.inv ≫ (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
      = (Scheme.Hom.ker (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι ≫
        pushedStructMap hres hno T j hj I₀ E₀ s hpr t := by
    rw [← Category.assoc, hcomp]
  have hlistEq : List.map (fun D => D.comap e.inv)
        (List.map (fun D => D.comap (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t))
          (((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t).eraseIdx j))
      = List.map (fun D => D.comap
          (Scheme.Hom.ker (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι)
          (((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t).eraseIdx j) := by
    rw [List.map_map]
    refine List.map_congr_left ?_
    intro D _
    simp only [Function.comp_apply]
    rw [← Scheme.IdealSheafData.comap_comp, hcomp]
  have hfinal : HasSNCWith
      ((Scheme.Hom.ker (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι ≫
        pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
      (((s.toBlowupSeq.center t).comap (piece T j hj I₀ E₀ s U₀ t).ι).comap e.inv)
      (List.map (fun D => D.comap
          (Scheme.Hom.ker (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι)
        (((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t).eraseIdx j)) := by
    have h2 := hasSNCWith_comap_iso
      (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        pushedStructMap hres hno T j hj I₀ E₀ s hpr t) e.symm
      ((s.toBlowupSeq.center t).comap (piece T j hj I₀ E₀ s U₀ t).ι)
      (List.map (fun D => D.comap (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t))
        (((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t).eraseIdx j)) hpiece2
    rw [← hq, ← hlistEq]
    exact h2
  have hmain := hlift T.base ((pushed hres hno T j hj I₀ E₀ s hpr).obj t)
      (pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
      (Scheme.Hom.ker (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t))
      (((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t).eraseIdx j) hsncE
      (((s.toBlowupSeq.center t).comap (piece T j hj I₀ E₀ s U₀ t).ι).comap e.inv) hfinal
  have himg := imageIdeal_iso_hom_comp_eq e
      (Scheme.Hom.ker (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι
      ((s.toBlowupSeq.center t).comap (piece T j hj I₀ E₀ s U₀ t).ι)
  rw [he] at himg
  rw [← himg, ← pushed_center_eq_imageIdeal_restricted T j hj I₀ E₀ s hres hno hpr U₀ hU hm
    hsupp t ht'] at hmain
  exact hmain

theorem hasSNCWith_center {hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u}}
    {hno : BlowupOfNoetherianIsNoetherian.{u}} {T : MarkedTriple.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structMap]
    [AlgebraicGeometry.LocallyOfFiniteType T.structMap] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (lowerTriple T j hj I₀ E₀).Seq}
    {hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters}
    {U₀ : (s.toBlowupSeq.obj 0).Opens} {t : ℕ}
    (hinv : GoingUpInv hres hno T j hj I₀ E₀ s hpr U₀ t)
    (hlift : SNCLiftsFromDivisor.{u}) (hm : 1 ≤ T.mult)
    (hV : (lowerTriple T j hj I₀ E₀).Valid)
    (hU : IsClosed ((U₀ : Set ↥(s.toBlowupSeq.obj 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toBlowupSeq.obj 0))) ⊆
      (U₀ : Set ↥(s.toBlowupSeq.obj 0)))
    (ht : t < s.length) :
    HasSNCWith (pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
      ((pushed hres hno T j hj I₀ E₀ s hpr).center t)
      ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t) := by
  refine hasSNCWith_of_moveToFront _ _ _ j hinv.idx_lt ?_
  rw [moveToFront_eq_cons _ j hinv.idx_lt, hinv.bdry_getElem]
  exact hasSNCWith_center_cons hinv hlift hm hV hU hsupp ht

theorem exists_pow_mul_eq_comap_pushedDerivIdeal
    {hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u}}
    {hno : BlowupOfNoetherianIsNoetherian.{u}} {T : MarkedTriple.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structMap]
    [AlgebraicGeometry.LocallyOfFiniteType T.structMap] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (lowerTriple T j hj I₀ E₀).Seq}
    {hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters}
    {U₀ : (s.toBlowupSeq.obj 0).Opens} {t : ℕ}
    (hinv : GoingUpInv hres hno T j hj I₀ E₀ s hpr U₀ t)
    (hbal : IsDBalanced T.base T.structMap I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (lowerTriple T j hj I₀ E₀).Valid) (hlift : SNCLiftsFromDivisor.{u})
    (hU : IsClosed ((U₀ : Set ↥(s.toBlowupSeq.obj 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toBlowupSeq.obj 0))) ⊆
      (U₀ : Set ↥(s.toBlowupSeq.obj 0)))
    (ht : t < s.length) (l : ℕ) (hl : l ≤ T.mult) :
    ∃ B : ((pushed hres hno T j hj I₀ E₀ s hpr).obj (t + 1)).IdealSheafData,
      Desingularization.Blowup.exceptionalIdeal ((pushed hres hno T j hj I₀ E₀ s hpr).map t)
          ((pushed hres hno T j hj I₀ E₀ s hpr).center t) ^ (T.mult - l) * B =
        (pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t).comap
          ((pushed hres hno T j hj I₀ E₀ s hpr).map t) := by
  by_cases hlm : l < T.mult
  · have hnoe : AlgebraicGeometry.IsNoetherian
        ((pushed hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) :=
      isNoetherian_pushed_obj hres hno T j hj I₀ E₀ s hpr (t + 1) (by omega)
    have hsm : AlgebraicGeometry.Smooth (pushedStructMap hres hno T j hj I₀ E₀ s hpr t) :=
      hinv.smooth_structMap
    have htle : t ≤ s.length := le_of_lt ht
    have hpow : pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t ^ T.mult ≤
        (pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult t ^ (T.mult - l) :=
      pow_pushedDerivIdeal_le_pow_ctrlIdeal hres hno T j hj I₀ E₀ s hpr hbal l hlm t htle
        hinv.divCtrl (hinv.divDeriv l hl)
    have hcs := coSupport_subset_coSupport_of_pow_le T.base
      (pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
      (pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t)
      ((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult t) l T.mult hlm hpow
    have hsub := support_center_subset_coSupport hinv hbal hm hV hU hsupp ht
    have hle : pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t ≤
        (pushed hres hno T j hj I₀ E₀ s hpr).center t ^ (T.mult - l) :=
      le_pow_of_hasSNCWith (pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
        ((pushed hres hno T j hj I₀ E₀ s hpr).center t)
        (pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t)
        ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t)
        (hasSNCWith_center hinv hlift hm hV hU hsupp ht) (T.mult - l)
        (fun x hx => hcs (hsub hx))
    have hlen : t < (pushed hres hno T j hj I₀ E₀ s hpr).length := by
      rw [pushed_length hres hno T j hj I₀ E₀ s hpr]
      exact ht
    obtain ⟨B, hB, -⟩ := existsUnique_mul_pow_eq_comap_of_isBlowup
      ((pushed hres hno T j hj I₀ E₀ s hpr).map t)
      ((pushed hres hno T j hj I₀ E₀ s hpr).center t)
      (pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t) (T.mult - l)
      ((pushed hres hno T j hj I₀ E₀ s hpr).isBlowup t hlen) hle
    exact ⟨B, hB⟩
  · refine ⟨(pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t).comap
      ((pushed hres hno T j hj I₀ E₀ s hpr).map t), ?_⟩
    have h0 : T.mult - l = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hlm)
    rw [h0, pow_zero, one_mul]

theorem pushedDerivIdeal_le_center_pow {hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u}}
    {hno : BlowupOfNoetherianIsNoetherian.{u}} {T : MarkedTriple.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structMap]
    [AlgebraicGeometry.LocallyOfFiniteType T.structMap] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (lowerTriple T j hj I₀ E₀).Seq}
    {hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters}
    {U₀ : (s.toBlowupSeq.obj 0).Opens} {t : ℕ}
    (hinv : GoingUpInv hres hno T j hj I₀ E₀ s hpr U₀ t)
    (hbal : IsDBalanced T.base T.structMap I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (lowerTriple T j hj I₀ E₀).Valid) (hlift : SNCLiftsFromDivisor.{u})
    (hU : IsClosed ((U₀ : Set ↥(s.toBlowupSeq.obj 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toBlowupSeq.obj 0))) ⊆
      (U₀ : Set ↥(s.toBlowupSeq.obj 0)))
    (ht : t < s.length) (l : ℕ) (hl : l ≤ T.mult) :
    pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t ≤
      (pushed hres hno T j hj I₀ E₀ s hpr).center t ^ (T.mult - l) := by
  have hsm : AlgebraicGeometry.Smooth (pushedStructMap hres hno T j hj I₀ E₀ s hpr t) :=
    hinv.smooth_structMap
  refine le_pow_of_hasSNCWith (pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
    ((pushed hres hno T j hj I₀ E₀ s hpr).center t)
    (pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t)
    ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t)
    (hasSNCWith_center hinv hlift hm hV hU hsupp ht) (T.mult - l) ?_
  by_cases hlm : l < T.mult
  · have htle : t ≤ s.length := le_of_lt ht
    have hpow : pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t ^ T.mult ≤
        (pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult t ^ (T.mult - l) :=
      pow_pushedDerivIdeal_le_pow_ctrlIdeal hres hno T j hj I₀ E₀ s hpr hbal l hlm t htle
        hinv.divCtrl (hinv.divDeriv l hl)
    have hcs := coSupport_subset_coSupport_of_pow_le T.base
      (pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
      (pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t)
      ((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult t) l T.mult hlm hpow
    have hsub := support_center_subset_coSupport hinv hbal hm hV hU hsupp ht
    exact fun x hx => hcs (hsub hx)
  · have h0 : T.mult - l = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hlm)
    rw [h0, coSupport_zero]
    exact Set.subset_univ _

end GoingUpInv

theorem goingUpInv_zero (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structMap]
    [AlgebraicGeometry.LocallyOfFiniteType T.structMap] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (U₀ : (s.toBlowupSeq.obj 0).Opens)
    (hE₀ : IsSNCPosition T.structMap E₀) (hjE : j < E₀.length)
    (hget : E₀[j]'hjE = Scheme.Hom.ker (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ 0))
    (hcmp : nonUnitPart (List.map
          (fun D => D.comap (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ 0))
          (E₀.eraseIdx j)) =
        nonUnitPart (List.map (fun D => D.comap U₀.ι) (s.boundary 0))) :
    GoingUpInv hres hno T j hj I₀ E₀ s hpr U₀ 0 := by
  have hsmT : AlgebraicGeometry.Smooth T.structMap := inferInstance
  have hftT : AlgebraicGeometry.LocallyOfFiniteType T.structMap := inferInstance
  have hps : pushedStructMap hres hno T j hj I₀ E₀ s hpr 0 = T.structMap :=
    pushedStructMap_zero hres hno T j hj I₀ E₀ s hpr
  have hbd : (pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ 0 = E₀ :=
    pushed_bdry_zero hres hno T j hj I₀ E₀ s hpr
  have hidx : j < ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ 0).length := by
    rw [hbd]; exact hjE
  have hd0 : derivIdealSheafIter T.base T.structMap 0 I₀ = I₀ := by
    have h1 := maxContactIdeal_eq T.base T.structMap I₀ 1
    have h2 := maxContactIdeal_one T.base T.structMap I₀
    rw [h1, Nat.sub_self] at h2
    exact h2
  have hctrl : (pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult 0 = I₀ := by
    have e1 := pushedDerivIdeal_zero_eq_ctrlIdeal hres hno T j hj I₀ E₀ s hpr 0
    have e2 := pushedDerivIdeal_stage_zero hres hno T j hj I₀ E₀ s hpr 0
    rw [e2, hd0] at e1
    exact e1.symm
  refine
    { divDeriv := ?_
      idx_lt := hidx
      deriv_le := ?_
      comap_eraseIdx := ?_
      snc_bdry := ?_
      bdry_getElem := ?_
      smooth_structMap := ?_ }
  · intro l _ i hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro instFt n _
    have hcongr := @derivIdealSheafIter_congr_structMap T.base _ _
      (pushedStructMap hres hno T j hj I₀ E₀ s hpr 0) T.structMap instFt hftT hps n I₀
    have key : derivIdealSheafIter T.base (pushedStructMap hres hno T j hj I₀ E₀ s hpr 0) n
        ((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult 0) =
        pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr n 0 := by
      rw [hctrl]
      exact hcongr.trans (pushedDerivIdeal_stage_zero hres hno T j hj I₀ E₀ s hpr n).symm
    refine le_trans (le_of_eq key) (le_iSup_of_le n (le_iSup_of_le le_rfl (le_of_eq ?_)))
    simp only [Nat.sub_self, logDerivIdealSheafIter_zero]
  · rw [hbd]
    exact hcmp
  · rw [hps, hbd]
    exact hE₀
  · revert hidx
    rw [hbd]
    intro h
    exact hget
  · rw [hps]
    exact hsmT

end DivisorRedStep

end Hironaka

end
