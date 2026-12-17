import Desingularization.MathlibCompat.PolynomialCoefficients
import Foliation.Curves.LocalToGlobal.StrictHenselEvaluation
import Foliation.Curves.Local.NormalModule.RelativeAlgebraicClosure
namespace Foliation.Curves.LocalToGlobal end Foliation.Curves.LocalToGlobal

universe u

namespace Foliation.CodimOne.CurvesInputs

open Curves.Local.Derivations Polynomial

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

theorem _root_.Foliation.Curves.LocalToGlobal.one_le_norm_prod_sub_of_forall_one_le (s : Multiset Ω) (x : Ω) (h : ∀ ρ ∈ s, 1 ≤ ‖x - ρ‖) :
    1 ≤ ‖(s.map (x - ·)).prod‖ := by
  revert h
  induction s using Multiset.induction_on with
  | empty => intro _; simp
  | cons a s ih =>
    intro h
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact one_le_mul_of_one_le_of_one_le (h a (Multiset.mem_cons_self a s))
      (ih (fun ρ hρ => h ρ (Multiset.mem_cons_of_mem hρ)))

variable {S : Curves.LocalToGlobal.StrictHenselianSetting k Ω E}

theorem _root_.Foliation.Curves.LocalToGlobal.exists_hensel_root_mem_normLeOneSubalgebra (hS : S.IsStandard) (h1 : Curves.LocalToGlobal.CoefficientFieldLifts S) (F : E[X]) (hmon : F.Monic)
    (hF : ∀ i, F.coeff i ∈ Curves.LocalToGlobal.StrictHenselianSetting.normLeOneSubalgebra hS) (a₀ : E) (ha₀ : a₀ ∈ Curves.LocalToGlobal.StrictHenselianSetting.normLeOneSubalgebra hS)
    (hf0 : ‖S.residueEval (F.eval a₀)‖ < 1) (hf1 : ‖S.residueEval (F.derivative.eval a₀)‖ = 1) :
    ∃ a ∈ Curves.LocalToGlobal.StrictHenselianSetting.normLeOneSubalgebra hS, F.eval a = 0 ∧ ‖S.residueEval (a - a₀)‖ < 1 := by
  set T := Curves.LocalToGlobal.StrictHenselianSetting.normLeOneSubalgebra hS
  obtain ⟨FT, hFT⟩ := Curves.LocalToGlobal.exists_polynomial_lift_of_coeff_mem T F hF
  have hFTm : FT.Monic := by
    rw [← hFT] at hmon; exact Polynomial.monic_of_injective (f := algebraMap T E) Subtype.val_injective hmon
  set p := FT.map (Curves.LocalToGlobal.evNormBallRingHom hS) with hpdef
  have hpm : p.Monic := hFTm.map _
  set y0 : T := ⟨a₀, ha₀⟩
  have hpx : p.eval (S.residueEval a₀) = S.residueEval (F.eval a₀) := by
    rw [hpdef, eval_map, show S.residueEval a₀ = Curves.LocalToGlobal.evNormBallRingHom hS y0 from rfl, eval₂_at_apply, Curves.LocalToGlobal.evNormBallRingHom_apply,
      Curves.LocalToGlobal.eval_lift_subalgebra_coe T FT F hFT y0]

  have hsplit : p.Splits := @IsAlgClosed.splits Ω _ hS.frame_standard.1.2.2.isAlgClosed p
  have hprod := hsplit.eval_eq_prod_roots_of_monic hpm (S.residueEval a₀)
  obtain ⟨ρ, hρ, hρx⟩ : ∃ ρ ∈ p.roots, ‖S.residueEval a₀ - ρ‖ < 1 := by
    by_contra hne
    push Not at hne
    have := Curves.LocalToGlobal.one_le_norm_prod_sub_of_forall_one_le p.roots (S.residueEval a₀) hne
    rw [← hprod, hpx] at this; linarith
  have hpρ : p.eval ρ = 0 := (mem_roots hpm.ne_zero).1 hρ
  have hρK : ρ ∈ algClosureInCompletion S.residueField := by
    refine Curves.Local.NormalModule.relAlgClosure_closed S.residueField ρ ?_
    have hco : ∀ n, p.coeff n ∈ algClosureInCompletion S.residueField := fun n => by
      rw [hpdef, coeff_map, Curves.LocalToGlobal.evNormBallRingHom_apply]; exact hS.residueEval_mem _ (FT.coeff n).2.1
    have hl : p ∈ Polynomial.lifts (algebraMap (algClosureInCompletion S.residueField) Ω) :=
      (Polynomial.lifts_iff_coeff_lifts p).2 (fun n => ⟨⟨p.coeff n, hco n⟩, rfl⟩)
    obtain ⟨q, hq⟩ := (Polynomial.mem_lifts p).1 hl
    refine ⟨q, fun h0 => hpm.ne_zero (by rw [← hq, h0, Polynomial.map_zero]), ?_⟩
    rw [Polynomial.aeval_def, eval₂_eq_eval_map, hq, hpρ]
  have hρn : ‖ρ‖ ≤ 1 := by
    have : ρ = S.residueEval a₀ - (S.residueEval a₀ - ρ) := by ring
    rw [this, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha₀.2 ?_)
    rw [norm_neg]; exact hρx.le
  obtain ⟨hupF, hupev⟩ := Curves.LocalToGlobal.up_mem_liftFieldAlgClosure_and_ev_up_eq h1 hρK
  set a' := S.residueEvalInv ρ
  have ha'T : a' ∈ T := ⟨hupF.1, by rw [hupev]; exact hρn⟩

  have hd' : ‖S.residueEval (F.derivative.eval a')‖ = 1 := by
    obtain ⟨m, hm⟩ := sub_dvd_eval_sub (⟨a', ha'T⟩ : T) y0 FT.derivative
    have hcl : ‖Curves.LocalToGlobal.evNormBallRingHom hS (FT.derivative.eval ⟨a', ha'T⟩ - FT.derivative.eval y0)‖ < 1 := by
      rw [hm, _root_.map_mul, norm_mul, _root_.map_sub, Curves.LocalToGlobal.evNormBallRingHom_apply, Curves.LocalToGlobal.evNormBallRingHom_apply]
      show ‖S.residueEval a' - S.residueEval a₀‖ * ‖Curves.LocalToGlobal.evNormBallRingHom hS m‖ < 1
      rw [hupev, ← norm_neg, neg_sub]
      calc ‖S.residueEval a₀ - ρ‖ * ‖Curves.LocalToGlobal.evNormBallRingHom hS m‖ ≤ ‖S.residueEval a₀ - ρ‖ * 1 :=
            mul_le_mul_of_nonneg_left (Curves.LocalToGlobal.norm_evNormBallRingHom_le_one hS m) (norm_nonneg _)
        _ < 1 := by rwa [mul_one]
    have e1 : Curves.LocalToGlobal.evNormBallRingHom hS (FT.derivative.eval y0) = S.residueEval (F.derivative.eval a₀) := by
      rw [Curves.LocalToGlobal.evNormBallRingHom_apply, Curves.LocalToGlobal.derivative_eval_map_subalgebra T FT F hFT y0]
    have e2 : Curves.LocalToGlobal.evNormBallRingHom hS (FT.derivative.eval ⟨a', ha'T⟩) = S.residueEval (F.derivative.eval a') := by
      rw [Curves.LocalToGlobal.evNormBallRingHom_apply, Curves.LocalToGlobal.derivative_eval_map_subalgebra T FT F hFT _]
    have heq : Curves.LocalToGlobal.evNormBallRingHom hS (FT.derivative.eval ⟨a', ha'T⟩) = Curves.LocalToGlobal.evNormBallRingHom hS (FT.derivative.eval y0) +
        Curves.LocalToGlobal.evNormBallRingHom hS (FT.derivative.eval ⟨a', ha'T⟩ - FT.derivative.eval y0) := by
      rw [_root_.map_sub]; ring
    rw [← e2, heq, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [e1, hf1]; exact (ne_of_lt hcl).symm),
      e1, hf1]
    exact max_eq_left hcl.le

  obtain ⟨FO, hFO⟩ := Curves.LocalToGlobal.exists_polynomial_lift_of_coeff_mem S.strictHenselization F (fun i => (hF i).1)
  have hFOm : FO.Monic := by
    have hm2 := hmon; rw [← hFO] at hm2
    exact Polynomial.monic_of_injective (f := algebraMap S.strictHenselization E) Subtype.val_injective hm2
  obtain ⟨instO, hmO⟩ := hS.strictHenselization_henselian
  set yO : S.strictHenselization := ⟨a', hupF.1⟩
  have hFa' : S.residueEval (F.eval a') = 0 := by
    have e := Curves.LocalToGlobal.ev_eval_map_eq_eval_map_evRingHom hS FO yO
    rw [hFO] at e
    rw [show a' = (yO : E) from rfl, e]
    have : (FO.map (Curves.LocalToGlobal.evRingHom hS)) = p := by
      ext n
      rw [coeff_map, coeff_map, Curves.LocalToGlobal.evNormBallRingHom_apply, Curves.LocalToGlobal.evRingHom_apply]
      congr 1
      have h1' := congrArg (fun q => Polynomial.coeff q n) hFO
      have h2' := congrArg (fun q => Polynomial.coeff q n) hFT
      simp only [coeff_map] at h1' h2'
      exact h1'.trans h2'.symm
    rw [this]; show p.eval (S.residueEval a') = 0; rw [hupev, hpρ]
  obtain ⟨a, ha, haa'⟩ := HenselianLocalRing.is_henselian FO hFOm yO
    ((hmO _).2 (by show S.residueEval ((FO.eval yO : S.strictHenselization) : E) = 0; rw [Curves.LocalToGlobal.eval_lift_subalgebra_coe S.strictHenselization FO F hFO]; exact hFa'))
    ((Curves.LocalToGlobal.isUnit_iff_not_mem_of_isHenselianLocalAt ⟨instO, hmO⟩ _).2 (by
      show ¬ S.residueEval ((FO.derivative.eval yO : S.strictHenselization) : E) = 0
      rw [Curves.LocalToGlobal.derivative_eval_map_subalgebra S.strictHenselization FO F hFO]; intro h0; rw [h0, norm_zero] at hd'; exact zero_ne_one hd'))
  have hev : S.residueEval (a : E) = ρ := by
    have := (hmO _).1 haa'
    have h' : S.residueEval ((a : E) - a') = 0 := this
    rw [Curves.LocalToGlobal.ev_sub_of_mem_strictHensel hS a.2 hupF.1, hupev] at h'; exact sub_eq_zero.1 h'
  refine ⟨a, ⟨a.2, by rw [hev]; exact hρn⟩, (Curves.LocalToGlobal.isRoot_iff_eval_map_subalgebra S.strictHenselization FO F hFO a).1 ha, ?_⟩
  rw [Curves.LocalToGlobal.ev_sub_of_mem_strictHensel hS a.2 ha₀.1, hev, ← norm_neg, neg_sub]; exact hρx

end Foliation.CodimOne.CurvesInputs
