import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.PolynomialFractionRingChart
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialFractionRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm Polynomial
universe u

variable {Λ : Type u} [CommRing Λ]

section
variable {D : DivisorData Λ} (P : DivisorPoint D) {wH : LocalSeminorm Λ D.H.K}

lemma evalAtT_monomial {K K' : Type u} [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K'] [IsScalarTower Λ K K']
    {w : LocalSeminorm Λ K} {T : K'} (n : ℕ) (a : w.R) : evalAtT w T (Polynomial.monomial n a) = algebraMap K K' (a : K) * T ^ n := by
  simp [evalAtT, valuationRingToField]

noncomputable def coefficientResidueMap (hle : wH.R ≤ D.xm.η) : wH.R →+* D.XT.KT (D.j + 1) :=
  (algebraMap (D.XT.KT D.j) (D.XT.KT (D.j + 1))).comp (D.xm.ρ.toRingHom.comp (Subalgebra.inclusion hle).toRingHom)

noncomputable def residueEval (hle : wH.R ≤ D.xm.η) : (wH.R)[X] →+* D.XT.KT (D.j + 1) := eval₂RingHom (coefficientResidueMap hle) (D.XT.T D.j)

lemma baseRingMap_apply (hle : wH.R ≤ D.xm.η) (a : wH.R) : coefficientResidueMap hle a = algebraMap (D.XT.KT D.j) (D.XT.KT (D.j + 1)) (D.xm.ρ ⟨a, hle a.2⟩) := rfl

lemma evalAtT_torsorCoord_mem_fiberPoint (hle : wH.R ≤ D.xm.η) (Q : (wH.R)[X]) : evalAtT wH D.Tp Q ∈ P.ξ := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a =>
    rw [evalAtT_monomial]
    exact mul_mem (algebraMap_mem_fiberPoint P ⟨a, hle a.2⟩) (pow_mem (torsorCoord_mem_fiberPoint P) n)

lemma fiberResidueMap_evalAtT (hle : wH.R ≤ D.xm.η) (Q : (wH.R)[X]) : P.fiberResidueMap ⟨evalAtT wH D.Tp Q, evalAtT_torsorCoord_mem_fiberPoint P hle Q⟩ = residueEval hle Q := by
  let evξ : (wH.R)[X] →+* P.ξ := (evalAtT wH D.Tp).codRestrict P.ξ (fun Q => evalAtT_torsorCoord_mem_fiberPoint P hle Q)
  have h : P.fiberResidueMap.toRingHom.comp evξ = residueEval hle := by
    apply Polynomial.ringHom_ext
    · intro a
      show P.fiberResidueMap ⟨evalAtT wH D.Tp (C a), _⟩ = residueEval hle (C a)
      have e : (⟨evalAtT wH D.Tp (C a), evalAtT_torsorCoord_mem_fiberPoint P hle (C a)⟩ : P.ξ) =
          ⟨algebraMap D.H.K D.Hp.K (⟨a, hle a.2⟩ : D.xm.η), algebraMap_mem_fiberPoint P ⟨a, hle a.2⟩⟩ :=
        Subtype.ext (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm.eval_C (w := wH) (T := D.Tp) a)
      rw [e, fiberResidueMap_algebraMap_eq_residueMap, residueEval, coe_eval₂RingHom, eval₂_C, baseRingMap_apply]
    · show P.fiberResidueMap ⟨evalAtT wH D.Tp X, _⟩ = residueEval hle X
      have e : (⟨evalAtT wH D.Tp X, evalAtT_torsorCoord_mem_fiberPoint P hle X⟩ : P.ξ) = ⟨D.Tp, torsorCoord_mem_fiberPoint P⟩ := Subtype.ext (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm.eval_X (w := wH) (T := D.Tp))
      rw [e, fiberResidueMap_torsorCoord, residueEval, coe_eval₂RingHom, eval₂_X]
  exact RingHom.congr_fun h Q

variable {w'' : LocalSeminorm Λ (D.XT.KT D.j)} {w' : LocalSeminorm Λ (D.XT.KT (D.j + 1))}

lemma baseRingMap_mem_point (hle : wH.R ≤ D.xm.η) (hov : PointOverResidue D.xm.η D.xm.ρ wH w'') (hres : w'.RestrictsTo w'') (a : wH.R) : coefficientResidueMap hle a ∈ w'.R := by
  have h1 : D.xm.ρ ⟨a, hle a.2⟩ ∈ w''.R := by
    rw [hov.2.1]; exact ⟨⟨a, hle a.2⟩, a.2, rfl⟩
  have h2 : D.xm.ρ ⟨a, hle a.2⟩ ∈ comapBase (K := D.XT.KT D.j) w'.R := by rw [← hres.1]; exact h1
  exact h2

lemma evalMap_mem_point (hle : wH.R ≤ D.xm.η) (hov : PointOverResidue D.xm.η D.xm.ρ wH w'') (hres : w'.RestrictsTo w'') (hTu : IsUnitIn w'.R (D.XT.T D.j))
    (Q : (wH.R)[X]) : residueEval hle Q ∈ w'.R := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a =>
    rw [residueEval, coe_eval₂RingHom, eval₂_monomial]
    exact mul_mem (baseRingMap_mem_point hle hov hres a) (pow_mem hTu.1 n)

noncomputable def liftSupport (w' : LocalSeminorm Λ (D.XT.KT (D.j + 1))) (hov : PointOverResidue D.xm.η D.xm.ρ wH w'') : Subalgebra Λ D.Hp.K :=
  polynomialFractionRing wH D.Tp (residueEval hov.1) w'.R D.isRadiusTorsorFrame.1

lemma liftedRing_le_fiberPoint (hov : PointOverResidue D.xm.η D.xm.ρ wH w'') : liftSupport w' hov ≤ P.ξ := by
  rintro _ ⟨A, Q, hQ, rfl⟩
  have hu : IsUnitIn P.ξ (evalAtT wH D.Tp Q) := by
    by_contra hn
    have := (fiberResidueMap_eq_zero_iff P ⟨_, evalAtT_torsorCoord_mem_fiberPoint P hov.1 Q⟩).2 hn
    rw [fiberResidueMap_evalAtT P hov.1] at this
    exact hQ.2.1 this
  rw [div_eq_mul_inv]
  exact mul_mem (evalAtT_torsorCoord_mem_fiberPoint P hov.1 A) hu.2.2

lemma fiberResidueMap_of_eq_div (hov : PointOverResidue D.xm.η D.xm.ρ wH w'') {x : D.Hp.K} (hx : x ∈ P.ξ) {A Q : (wH.R)[X]}
    (hQ : IsUnitIn w'.R (residueEval hov.1 Q)) (he : x = evalAtT wH D.Tp A / evalAtT wH D.Tp Q) :
    P.fiberResidueMap ⟨x, hx⟩ = residueEval hov.1 A / residueEval hov.1 Q := by
  have hQ0 : evalAtT wH D.Tp Q ≠ 0 := evalAtT_ne_zero D.isRadiusTorsorFrame.1 hQ
  have e : (⟨x, hx⟩ : P.ξ) * ⟨evalAtT wH D.Tp Q, evalAtT_torsorCoord_mem_fiberPoint P hov.1 Q⟩ = ⟨evalAtT wH D.Tp A, evalAtT_torsorCoord_mem_fiberPoint P hov.1 A⟩ :=
    Subtype.ext (by show x * evalAtT wH D.Tp Q = evalAtT wH D.Tp A; rw [he, div_mul_cancel₀ _ hQ0])
  have h2 := congrArg P.fiberResidueMap e
  rw [map_mul, fiberResidueMap_evalAtT, fiberResidueMap_evalAtT] at h2
  rw [eq_div_iff hQ.2.1]; exact h2

end
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialFractionRing
