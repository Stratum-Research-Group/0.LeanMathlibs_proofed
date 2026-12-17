import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.TaylorLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FormalEtaleLifts.FormalEtaleLiftCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.PAdicPBasisLifting
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting

theorem taylorLiftUnique (p : ℕ) [hp : Fact p.Prime] : TaylorLiftUnique.{u} p := by
  intro R _ _ d t ht C _ _ cc I hH hIcc f g hft hI
  have hmono : ∀ α : Fin d → Fin p, f (NilpotentLifting.monomial t α) = g (NilpotentLifting.monomial t α) := by
    intro α; simp [NilpotentLifting.monomial, map_prod, map_pow, hft]
  have key : ∀ n : ℕ, ∀ r, f r - g r ∈ cc ^ (n + 1) := by
    intro n
    induction n with
    | zero => intro r; simpa using hIcc (hI r)
    | succ n ih =>
      intro r
      obtain ⟨c, hc, -⟩ := ht r
      rw [hc, map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine Ideal.sum_mem _ fun α _ => ?_
      rw [map_mul, map_mul, map_pow, map_pow, hmono, ← sub_mul, ← sub_pow_char]
      refine Ideal.mul_mem_right _ _ ?_
      have h1 := Ideal.pow_mem_pow (ih (c α)) p
      rw [← pow_mul] at h1
      have h2 := hp.out.two_le
      exact Ideal.pow_le_pow_right (by nlinarith) h1
  have := hH
  ext r
  refine (IsHausdorff.eq_iff_smodEq (I := cc)).2 fun n => ?_
  rw [PBasisUniqueLifting.smodEq_smul_top_iff_sub_mem]
  exact Ideal.pow_le_pow_right (Nat.le_succ n) (key n r)

theorem AdicClosedQuotient.isHausdorff_quotient_of_isAdicClosed {C : Type*} [CommRing C] (cc I : Ideal C) (hcl : NilpotentLifting.IsAdicClosed cc I) :
    IsHausdorff (cc.map (Ideal.Quotient.mk I)) (C ⧸ I) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.eq_zero_iff_mem, ← hcl]
  refine Ideal.mem_iInf.2 fun n => ?_
  have h := (PBasisUniqueLifting.smodEq_smul_top_iff_sub_mem _ _ _).1 (hx n)
  rw [sub_zero, ← Ideal.map_pow, Ideal.mem_quotient_iff_mem_sup] at h
  rwa [sup_comm]

theorem taylorLiftExists (p : ℕ) [hp : Fact p.Prime] : TaylorLiftExists.{u} p := by
  intro R _ _ d t ht C _ _ cc I hT φ0 a ha
  obtain ⟨hc, hIcc, hcl⟩ := hT
  have := hc
  have : Nontrivial C := CharP.nontrivial_of_char_ne_one hp.out.ne_one
  have hcc : cc ≠ ⊤ := by
    intro h
    apply one_ne_zero (α := C)
    refine hc.toIsHausdorff.haus 1 fun n => ?_
    rw [PBasisUniqueLifting.smodEq_smul_top_iff_sub_mem, h, Ideal.top_pow]; trivial
  have hI : I ≠ ⊤ := fun h => hcc (top_le_iff.1 (h ▸ hIcc))
  let φc : R →+* C ⧸ cc := (Ideal.Quotient.factor hIcc).comp φ0
  obtain ⟨Φ, ⟨hΦ1, hΦt⟩, -⟩ := PBasisUniqueLifting.hasUniqueAdicLiftingCharP (show PBasisUniqueLifting.IsPBasis R p t from ht) C cc φc a (fun i => by
    simp only [φc, RingHom.comp_apply, ← ha i, Ideal.Quotient.factor_mk])
  refine ⟨Φ, ?_, hΦt⟩
  have := PBasisUniqueLifting.charP_quotient (p := p) I hI
  refine taylorLiftUnique p R d t ht (C ⧸ I) (cc.map (Ideal.Quotient.mk I)) (cc.map (Ideal.Quotient.mk I))
    (AdicClosedQuotient.isHausdorff_quotient_of_isAdicClosed cc I hcl) le_rfl _ _ (fun i => ?_) (fun r => ?_)
  · rw [RingHom.comp_apply, hΦt, ha]
  · obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (φ0 r)
    rw [RingHom.comp_apply, ← hx, ← map_sub]
    refine Ideal.mem_map_of_mem _ ?_
    rw [← Ideal.Quotient.eq]
    have h1 := RingHom.congr_fun hΦ1 r
    rw [RingHom.comp_apply] at h1
    rw [h1]
    simp only [φc, RingHom.comp_apply, ← hx, Ideal.Quotient.factor_mk]

theorem formalEtaleLiftExists (p : ℕ) [hp : Fact p.Prime] : FormalEtaleLiftExists.{u} p :=
  FormalEtaleLiftUniqueness.formalEtaleLiftExists_of_formalEtaleLiftBijective p (PBasisExpansionLifting.formallyEtaleAdicLifting p hp.out)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
