import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.PBasisDerivations.PBasisDerivations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.NilpotentLifting
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.ExcellenceHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedTaylorPresentation.PBasisKaehler

open Finset

section

variable {R : Type u} [CommRing R] (p : ℕ) [hp : Fact p.Prime] [CharP R p]

theorem finite_frobenius_of_isPBasisOfRing {e : ℕ} (s : Fin e → R) (hs : IsPBasisOfRing p s) : (frobenius R p).Finite := by
  classical
  let Rp := (frobenius R p).range
  have h1 : Module.Finite Rp R := by
    refine ⟨⟨Finset.univ.image (NilpotentLifting.monomial (p := p) s), ?_⟩⟩
    rw [eq_top_iff]
    intro a _
    obtain ⟨c, hc, -⟩ := hs a
    rw [hc]
    refine Submodule.sum_mem _ (fun α _ => ?_)
    have : c α ^ p * NilpotentLifting.monomial s α = (⟨c α ^ p, ⟨c α, by simp [frobenius_def]⟩⟩ : Rp) • NilpotentLifting.monomial s α := rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have h2 : (algebraMap Rp R).Finite := RingHom.finite_algebraMap.mpr h1
  have h3 : ((frobenius R p).rangeRestrict).Finite :=
    RingHom.Finite.of_surjective _ (frobenius R p).rangeRestrict_surjective
  have h4 : (algebraMap Rp R).comp (frobenius R p).rangeRestrict = frobenius R p := by ext; rfl
  rw [← h4]
  exact h2.comp h3

theorem exists_dual_derivations_of_isPBasisOfRing {e : ℕ} (s : Fin e → R) (hs : IsPBasisOfRing p s) :
    ∃ D : Fin e → Derivation ℤ R R, ∀ i j, D i (s j) = if i = j then 1 else 0 := by
  classical
  have key : ∀ j : Fin e, ∃ D : Derivation ℤ R R, ∀ i, D (s i) = if j = i then 1 else 0 := by
    intro j
    haveI : CharP (TrivSqZeroExt R R) p :=
      charP_of_injective_algebraMap
        (by rw [TrivSqZeroExt.algebraMap_eq_inl]; exact TrivSqZeroExt.inl_injective) p
    let π : TrivSqZeroExt R R →+* R := (TrivSqZeroExt.fstHom R R R).toRingHom
    have hπ : Function.Surjective π := fun r => ⟨TrivSqZeroExt.inl r, rfl⟩
    have hnil : IsNilpotent (RingHom.ker π) := by
      refine ⟨2, ?_⟩
      rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
      intro x hx y hy
      have hx' : x.fst = 0 := hx
      have hy' : y.fst = 0 := hy
      rw [Ideal.mem_bot]
      ext
      · simp [TrivSqZeroExt.fst_mul, hx']
      · simp [TrivSqZeroExt.snd_mul, hx', hy']
    let ts : Fin e → TrivSqZeroExt R R := fun i =>
      TrivSqZeroExt.inl (s i) + TrivSqZeroExt.inr (if j = i then 1 else 0)
    obtain ⟨φ, ⟨hφ1, hφ2⟩, -⟩ := PBasisUniqueLifting.hasUniqueNilpotentLifting (p := p) hs (TrivSqZeroExt R R) R π hπ hnil
      (RingHom.id R) ts (fun i => by show (ts i).fst = s i; by_cases h : j = i <;> simp [ts, h])
    have hfst : ∀ x, (φ x).fst = x := fun x => RingHom.congr_fun hφ1 x
    let f : R →+ R :=
      { toFun := fun x => (φ x).snd, map_zero' := by simp, map_add' := by intro a b; simp }
    refine ⟨Derivation.mk' f.toIntLinearMap (fun a b => ?_), fun i => ?_⟩
    · simp [f, TrivSqZeroExt.snd_mul, hfst, smul_eq_mul]
      ring
    · show (φ (s i)).snd = _
      rw [hφ2]; by_cases h : j = i <;> simp [ts, h]
  choose D hD using key
  exact ⟨D, hD⟩

theorem D_monomial_mem_span_D {e : ℕ} (s : Fin e → R) (α : Fin e → Fin p) :
    KaehlerDifferential.D ℤ R (NilpotentLifting.monomial s α) ∈
      Submodule.span R (Set.range fun i => KaehlerDifferential.D ℤ R (s i)) := by
  unfold NilpotentLifting.monomial
  suffices h : ∀ S : Finset (Fin e), KaehlerDifferential.D ℤ R (∏ i ∈ S, s i ^ (α i : ℕ)) ∈
      Submodule.span R (Set.range fun i => KaehlerDifferential.D ℤ R (s i)) from h univ
  intro S
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a S ha ih =>
    rw [prod_cons, Derivation.leibniz]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ih) (Submodule.smul_mem _ _ ?_)
    rw [Derivation.leibniz_pow]
    exact nsmul_mem (Submodule.smul_mem _ _ (Submodule.subset_span
      (Set.mem_range_self (f := fun i => KaehlerDifferential.D ℤ R (s i)) a))) _

theorem exists_basis_kaehlerDifferential_of_isPBasisOfRing {e : ℕ} (s : Fin e → R) (hs : IsPBasisOfRing p s) :
    ∃ b : Module.Basis (Fin e) R Ω[R⁄ℤ], ∀ i, b i = KaehlerDifferential.D ℤ R (s i) := by
  classical
  obtain ⟨D, hD⟩ := exists_dual_derivations_of_isPBasisOfRing p s hs
  have hli : LinearIndependent R (fun i => KaehlerDifferential.D ℤ R (s i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have := congrArg (D j).liftKaehlerDifferential hg
    simp only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, hD, map_zero, smul_eq_mul,
      mul_ite, mul_one, mul_zero] at this
    simpa using this
  have hp0 : ∀ x : Ω[R⁄ℤ], p • x = 0 := fun x => by
    rw [← Nat.cast_smul_eq_nsmul R, CharP.cast_eq_zero, zero_smul]
  have hsp : ⊤ ≤ Submodule.span R (Set.range fun i => KaehlerDifferential.D ℤ R (s i)) := by
    rw [← KaehlerDifferential.span_range_derivation ℤ R, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    obtain ⟨c, hc, -⟩ := hs a
    rw [hc, map_sum]
    refine Submodule.sum_mem _ (fun α _ => ?_)
    rw [Derivation.leibniz, Derivation.leibniz_pow, hp0, smul_zero, add_zero]
    exact Submodule.smul_mem _ _ (D_monomial_mem_span_D p s α)
  exact ⟨Module.Basis.mk hli hsp, fun i => by simp⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedTaylorPresentation.PBasisKaehler
