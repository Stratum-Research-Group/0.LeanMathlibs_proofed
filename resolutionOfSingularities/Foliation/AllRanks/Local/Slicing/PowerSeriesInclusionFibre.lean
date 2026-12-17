import Mathlib
import Foliation.AllRanks.Local.Slicing.DerivationExtensionToPowerSeries
import Foliation.AllRanks.Local.Slicing.LogDerivationCompletionExtension
import Foliation.CodimOne.PowerSeries.RegularityAndDerivations
import Foliation.Curves.Local.Derivations.MvPowerSeriesHenselian

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Foliation.CodimOne.Local

section Flat

variable (S : Type*) [CommRing S] [IsNoetherianRing S]

theorem powerSeries_C_flat : (PowerSeries.C (R := S)).Flat := by
  let I := MvPolynomial.idealOfVars Unit S
  have h1 : (algebraMap S (MvPolynomial Unit S)).Flat := by
    rw [RingHom.flat_algebraMap_iff]; infer_instance
  have h2 : (algebraMap (MvPolynomial Unit S) (AdicCompletion I (MvPolynomial Unit S))).Flat := by
    rw [RingHom.flat_algebraMap_iff]; infer_instance
  have h3 : ((MvPowerSeries.toAdicCompletionAlgEquiv Unit S).symm.toRingEquiv.toRingHom).Flat :=
    RingHom.Flat.of_bijective (MvPowerSeries.toAdicCompletionAlgEquiv Unit S).symm.bijective
  have h := (h1.comp h2).comp h3
  convert h using 1
  ext a : 1
  simp only [RingHom.comp_apply]
  have e : algebraMap (MvPolynomial Unit S) (AdicCompletion I (MvPolynomial Unit S)) (algebraMap S _ a) =
      MvPowerSeries.toAdicCompletionAlgEquiv Unit S (MvPowerSeries.C a) := by
    have hc : (MvPowerSeries.C a : MvPowerSeries Unit S) =
        algebraMap (MvPolynomial Unit S) (MvPowerSeries Unit S) (algebraMap S _ a) := by
      rw [MvPolynomial.algebraMap_eq]
      exact (MvPolynomial.coe_C a).symm
    rw [hc, (MvPowerSeries.toAdicCompletionAlgEquiv Unit S).commutes]
  rw [e]
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    AlgEquiv.coe_ringEquiv, AlgEquiv.symm_apply_apply]
  rfl

end Flat

section Incl

variable {W : Type} [Fintype W] {κ : Type u} [Field κ]

noncomputable def mvPowerSeriesOptionInclusion : MvPowerSeries W κ →+* MvPowerSeries (Option W) κ :=
  (optionEquivLeft W κ).symm.toRingEquiv.toRingHom.comp (PowerSeries.C (R := MvPowerSeries W κ))

theorem mvPowerSeriesOptionInclusion_apply (a : MvPowerSeries W κ) : Foliation.AllRanks.Local.Slicing.mvPowerSeriesOptionInclusion a = (optionEquivLeft W κ).symm (PowerSeries.C a) := rfl

theorem mvPowerSeriesOptionInclusion_flat : (Foliation.AllRanks.Local.Slicing.mvPowerSeriesOptionInclusion (W := W) (κ := κ)).Flat :=
  (Foliation.AllRanks.Local.Slicing.powerSeries_C_flat (MvPowerSeries W κ)).comp (RingHom.Flat.of_bijective (optionEquivLeft W κ).symm.bijective)

noncomputable def idealOfSomeVars : Ideal (MvPowerSeries (Option W) κ) := Ideal.span (Set.range fun w => (X (some w) : MvPowerSeries (Option W) κ))

theorem mem_idealOfSomeVars (f : MvPowerSeries (Option W) κ)
    (hf : ∀ n, constantCoeff (PowerSeries.coeff n (optionEquivLeft W κ f)) = 0) : f ∈ Foliation.AllRanks.Local.Slicing.idealOfSomeVars := by
  classical
  have hmem : ∀ n, PowerSeries.coeff n (optionEquivLeft W κ f) ∈ Ideal.span (Set.range (X : W → MvPowerSeries W κ)) :=
    fun n => Foliation.Curves.Local.Derivations.mvPowerSeries_mem_span_X_of_constantCoeff_eq_zero _ (hf n)
  have hb : ∀ n, ∃ b : W → MvPowerSeries W κ, ∑ w, b w • (X w : MvPowerSeries W κ) =
      PowerSeries.coeff n (optionEquivLeft W κ f) := fun n =>
    (Submodule.mem_span_range_iff_exists_fun _).1 (hmem n)
  choose b hb using hb
  let g : W → MvPowerSeries (Option W) κ := fun w => (optionEquivLeft W κ).symm (PowerSeries.mk fun n => b n w)
  have e : f = ∑ w, (X (some w) : MvPowerSeries (Option W) κ) * g w := by
    apply (optionEquivLeft W κ).injective
    rw [map_sum]
    refine PowerSeries.ext fun n => ?_
    simp only [map_mul, optionEquivLeft_X_some, g, AlgEquiv.apply_symm_apply, map_sum, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mk]
    rw [← hb n]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [smul_eq_mul, mul_comm]
  rw [e]
  exact Ideal.sum_mem _ fun w _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨w, rfl⟩)

noncomputable def evalSomeVarsZero : MvPowerSeries (Option W) κ →+* PowerSeries κ :=
  (PowerSeries.map (constantCoeff (σ := W) (R := κ))).comp (optionEquivLeft W κ).toRingEquiv.toRingHom

theorem evalSomeVarsZero_surjective : Function.Surjective (Foliation.AllRanks.Local.Slicing.evalSomeVarsZero (W := W) (κ := κ)) := by
  intro g
  refine ⟨(optionEquivLeft W κ).symm (PowerSeries.map (MvPowerSeries.C (σ := W) (R := κ)) g), ?_⟩
  simp only [Foliation.AllRanks.Local.Slicing.evalSomeVarsZero, RingHom.comp_apply]
  show PowerSeries.map _ ((optionEquivLeft W κ) ((optionEquivLeft W κ).symm _)) = g
  rw [AlgEquiv.apply_symm_apply]
  refine PowerSeries.ext fun n => ?_
  simp [PowerSeries.coeff_map]

theorem ker_evalSomeVarsZero : RingHom.ker (Foliation.AllRanks.Local.Slicing.evalSomeVarsZero (W := W) (κ := κ)) = Foliation.AllRanks.Local.Slicing.idealOfSomeVars := by
  apply le_antisymm
  · intro f hf
    apply Foliation.AllRanks.Local.Slicing.mem_idealOfSomeVars
    intro n
    have := congrArg (PowerSeries.coeff n) (RingHom.mem_ker.1 hf)
    simpa [Foliation.AllRanks.Local.Slicing.evalSomeVarsZero, PowerSeries.coeff_map] using this
  · rw [Foliation.AllRanks.Local.Slicing.idealOfSomeVars, Ideal.span_le]
    rintro _ ⟨w, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    simp only [Foliation.AllRanks.Local.Slicing.evalSomeVarsZero, RingHom.comp_apply]
    show PowerSeries.map _ ((optionEquivLeft W κ) (X (some w))) = 0
    rw [optionEquivLeft_X_some]
    refine PowerSeries.ext fun n => ?_
    simp [PowerSeries.coeff_map, PowerSeries.coeff_C]

theorem isRegularLocalRing_quotient_idealOfSomeVars : IsRegularLocalRing (MvPowerSeries (Option W) κ ⧸ Foliation.AllRanks.Local.Slicing.idealOfSomeVars (W := W) (κ := κ)) := by
  rw [← Foliation.AllRanks.Local.Slicing.ker_evalSomeVarsZero]
  exact IsRegularLocalRing.of_ringEquiv (RingHom.quotientKerEquivOfSurjective Foliation.AllRanks.Local.Slicing.evalSomeVarsZero_surjective).symm

end Incl

section DerExt

variable {k : Type*} [Field k] {σ : Type*} [Fintype σ] {κ : Type*} [Field κ] [Algebra k κ]

theorem mvPowerSeries_derivation_ext (T T' : Derivation k (MvPowerSeries σ κ) (MvPowerSeries σ κ))
    (hC : ∀ c, T (MvPowerSeries.C c) = T' (MvPowerSeries.C c)) (hX : ∀ i, T (X i) = T' (X i)) : T = T' := by
  have hpoly : ∀ p : MvPolynomial σ κ, T (p : MvPowerSeries σ κ) = T' p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.coe_C, hC]
    | add p q hp hq => rw [MvPolynomial.coe_add, map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, Derivation.leibniz, Derivation.leibniz, hp, hX]
  refine Derivation.ext fun f => ?_
  apply eq_of_forall_sub_mem_varsIdeal_pow
  intro N
  have ht : f - (truncTotal (N + 1) f : MvPowerSeries σ κ) ∈ varsIdeal σ κ ^ (N + 1) := by
    have := Foliation.CodimOne.PowerSeries.sub_truncTotal_mem_pow (N + 1) f
    rwa [Foliation.CodimOne.PowerSeries.maximalIdeal_eq_span_X] at this
  have e : T f - T' f = T (f - (truncTotal (N + 1) f : MvPowerSeries σ κ)) -
      T' (f - (truncTotal (N + 1) f : MvPowerSeries σ κ)) := by
    rw [map_sub, map_sub, hpoly]; ring
  rw [e]
  exact sub_mem (Foliation.AllRanks.Local.Slicing.derivation_apply_mem_pow_of_mem_pow_succ T _ N _ ht) (Foliation.AllRanks.Local.Slicing.derivation_apply_mem_pow_of_mem_pow_succ T' _ N _ ht)

end DerExt

end Foliation.AllRanks.Local.Slicing
