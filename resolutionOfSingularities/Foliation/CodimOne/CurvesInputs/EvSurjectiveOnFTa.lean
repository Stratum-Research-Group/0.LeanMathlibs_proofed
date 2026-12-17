import Foliation.CodimOne.CurvesInputs.EvAndResElementary
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
import Foliation.CodimOne.CurvesInputs.TowerCoordinatesAlgebraicallyIndependent

universe u

open Polynomial

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

namespace StrictHenselianSetting

variable {S : StrictHenselianSetting k Ω E}

noncomputable def FTToStrictHensel_of_isStdRg (hS : S.IsStandardRings) : S.liftField →+* S.strictHenselization where
  toFun a := ⟨a, ft_subset_strictHensel_of_isStdRg hS a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem evAlgHom_FTToStrictHensel_of_isStdRg (hS : S.IsStandardRings) (a : S.liftField) : evAlgHom_of_isStdRg hS (FTToStrictHensel_of_isStdRg hS a) = resFTAlgHom_of_isStdRg hS a :=
  ev_eq_res_of_mem_liftField_of_isStdRg hS a.2

theorem ev_surjOn_liftFieldAlgClosure_Ka_of_isStdRg (hS : S.IsStandardRings) : ∀ a ∈ algClosureInCompletion S.residueField, ∃ h ∈ S.liftFieldAlgClosure, S.residueEval h = a := by
  intro a ha
  haveI : CharZero k := hS.charZero
  set L0 : IntermediateField k Ω := IntermediateField.adjoin k (Set.range S.residueCoord) with hL0def
  have hint : IsIntegral L0 a := (mem_relAlgClosure_iff _ _).1 (ka_le_relAlgClosure_adjoin_residueCoord_of_isStdRg hS ha)
  haveI : CharZero L0 := charZero_of_injective_algebraMap (algebraMap k L0).injective
  have hsep : (minpoly L0 a).Separable := (minpoly.irreducible hint).separable

  set ρ := resFTAlgHom_of_isStdRg hS
  have hle : L0.toSubalgebra ≤ ρ.range := by
    have : L0 ≤ ρ.fieldRange := by
      rw [hL0def, IntermediateField.adjoin_le_iff]
      rintro _ ⟨p, rfl⟩
      exact ⟨⟨S.residueCoordLift p, IntermediateField.subset_adjoin _ _ ⟨p, rfl⟩⟩, hS.residueMap_residueCoordLift p⟩
    intro x hx
    have := this hx
    rwa [← AlgHom.fieldRange_toSubalgebra]
  let e := AlgEquiv.ofInjectiveField ρ
  let ι : L0 →+* S.liftField := (e.symm : ρ.range →+* S.liftField).comp (Subalgebra.inclusion hle).toRingHom
  have hι : ∀ x : L0, ρ (ι x) = x := by
    intro x
    have h1 : ((e (e.symm ⟨x, hle x.2⟩) : ρ.range) : Ω) = ρ (e.symm ⟨x, hle x.2⟩) := rfl
    rw [AlgEquiv.apply_symm_apply] at h1
    exact h1.symm
  set q : Polynomial S.liftField := (minpoly L0 a).map ι
  have hqm : q.Monic := (minpoly.monic hint).map ι
  set Q : Polynomial S.strictHenselization := q.map (FTToStrictHensel_of_isStdRg hS)
  have hQm : Q.Monic := hqm.map _
  have hcomp : ((evAlgHom_of_isStdRg hS : S.strictHenselization →+* Ω).comp ((FTToStrictHensel_of_isStdRg hS).comp ι)) = algebraMap L0 Ω := by
    ext x
    simp only [RingHom.comp_apply, RingHom.coe_coe]
    rw [evAlgHom_FTToStrictHensel_of_isStdRg]
    exact hι x
  have hQmap : Q.map (evAlgHom_of_isStdRg hS : S.strictHenselization →+* Ω) = (minpoly L0 a).map (algebraMap L0 Ω) := by
    simp only [Q, q, Polynomial.map_map, hcomp]
  have hevQ : ∀ (P : Polynomial S.strictHenselization) (b : S.strictHenselization),
      evAlgHom_of_isStdRg hS (P.eval b) = (P.map (evAlgHom_of_isStdRg hS : S.strictHenselization →+* Ω)).eval (evAlgHom_of_isStdRg hS b) := by
    intro P b
    have := hom_eval₂ P (RingHom.id S.strictHenselization) (evAlgHom_of_isStdRg hS : S.strictHenselization →+* Ω) b
    rw [RingHom.comp_id] at this
    rw [eval_map]
    exact this
  obtain ⟨h0, hh0, hev0⟩ := hS.residueEval_surj a ha
  obtain ⟨inst, hmax⟩ := hS.strictHenselization_henselian
  have hroot0 : evAlgHom_of_isStdRg hS (Q.eval ⟨h0, hh0⟩) = 0 := by
    rw [hevQ, hQmap, evAlgHom_apply_of_isStdRg, hev0, eval_map, ← aeval_def, minpoly.aeval]
  have hder0 : evAlgHom_of_isStdRg hS ((derivative Q).eval ⟨h0, hh0⟩) ≠ 0 := by
    have hcomp' : ((evAlgHom_of_isStdRg hS : S.strictHenselization →+* Ω).comp (FTToStrictHensel_of_isStdRg hS)).comp ι = algebraMap L0 Ω := by
      rw [RingHom.comp_assoc]; exact hcomp
    rw [hevQ, derivative_map, derivative_map, Polynomial.map_map, Polynomial.map_map, hcomp', evAlgHom_apply_of_isStdRg,
      hev0, eval_map, ← aeval_def]
    exact hsep.aeval_derivative_ne_zero (minpoly.aeval _ _)
  have hmem : Q.eval ⟨h0, hh0⟩ ∈ IsLocalRing.maximalIdeal S.strictHenselization := (hmax _).2 hroot0
  have hunit : IsUnit ((derivative Q).eval ⟨h0, hh0⟩) := by
    by_contra hc
    exact hder0 ((hmax _).1 ((@IsLocalRing.mem_maximalIdeal S.strictHenselization _ inst.toIsLocalRing
      ((derivative Q).eval ⟨h0, hh0⟩)).2 hc))
  obtain ⟨b, hbroot, hbsub⟩ := HenselianLocalRing.is_henselian Q hQm ⟨h0, hh0⟩ hmem hunit
  refine ⟨b, ⟨b.2, ?_⟩, ?_⟩
  · refine ⟨q, hqm.ne_zero, ?_⟩
    have h1 : ((Q.eval b : S.strictHenselization) : E) = aeval (b : E) q := by
      rw [aeval_def, eval_map]
      rw [show ((eval₂ (FTToStrictHensel_of_isStdRg hS) b q : S.strictHenselization) : E) = (S.strictHenselization.val : S.strictHenselization →+* E) (eval₂ (FTToStrictHensel_of_isStdRg hS) b q) from rfl,
        hom_eval₂]
      rfl
    rw [← h1, hbroot]
    rfl
  · have h2 := (hmax _).1 hbsub
    have h3 := ev_sub_of_isStdRg hS b.2 hh0
    simp only [Subalgebra.coe_sub] at h2
    rw [h2, hev0] at h3
    exact (sub_eq_zero.1 h3.symm).symm ▸ rfl

end StrictHenselianSetting

end Foliation.Curves.LocalToGlobal
