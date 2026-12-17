import Foliation.Curves.Local.Derivations.ValuedFieldChartDefinitions
import Foliation.Curves.Local.Derivations.IntegralPolynomialNorms

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations

theorem aeval_derivative_minpoly_mul_mem_adjoin {A K L : Type*} [CommRing A] [IsDomain A] [Field K] [Field L] [Algebra A K]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsFractionRing A K] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] [IsIntegrallyClosed A] {x : L} (hx : Algebra.adjoin K {x} = ⊤)
    (hAx : IsIntegral A x) {y : L} (hy : IsIntegral A y) :
    aeval x (derivative (minpoly K x)) * y ∈ Algebra.adjoin A {x} := by
  have hmem : y ∈ (Algebra.traceForm K L).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin A {x})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro a ha
    rw [Submodule.mem_one]
    have hint : IsIntegral A (Algebra.traceForm K L y a) := by
      rw [Algebra.traceForm_apply]
      exact Algebra.isIntegral_trace (hy.mul (adjoin_le_integralClosure hAx ha))
    exact IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [traceForm_dualSubmodule_adjoin A K hx hAx] at hmem
  obtain ⟨b, hb, hby⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hmem
  have hne : aeval x (derivative (minpoly K x)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable K x).aeval_derivative_ne_zero (minpoly.aeval K x)
  rw [← hby, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  exact hb

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]

abbrev fractionFieldIn (R : Subalgebra k Ω) : IntermediateField k Ω := IntermediateField.adjoin k (R : Set Ω)

def toFractionFieldIn (R : Subalgebra k Ω) : R →+* fractionFieldIn R where
  toFun a := ⟨a, IntermediateField.subset_adjoin k _ a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem mem_fractionFieldIn_iff (R : Subalgebra k Ω) (z : Ω) :
    z ∈ fractionFieldIn R ↔ ∃ a ∈ R, ∃ b ∈ R, z = a / b := by
  rw [IntermediateField.mem_adjoin_iff_div, Algebra.adjoin_eq]

theorem isFractionRing_fractionFieldIn (R : Subalgebra k Ω) :
    @IsFractionRing R _ (fractionFieldIn R) _ (toFractionFieldIn R).toAlgebra := by
  letI : Algebra R (fractionFieldIn R) := (toFractionFieldIn R).toAlgebra
  have hinj : Function.Injective (algebraMap R (fractionFieldIn R)) := fun a b h =>
    Subtype.ext (congrArg (fun z : fractionFieldIn R => (z : Ω)) h)
  haveI : FaithfulSMul R (fractionFieldIn R) := (faithfulSMul_iff_algebraMap_injective R _).mpr hinj
  refine IsFractionRing.of_field R (fractionFieldIn R) (fun z => ?_)
  obtain ⟨a, ha, b, hb, hz⟩ := (mem_fractionFieldIn_iff R z).mp z.2
  refine ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext ?_⟩
  rw [hz, IntermediateField.coe_div]
  rfl

def fractionFieldInInclusion (R : Subalgebra k Ω) : @AlgHom R (fractionFieldIn R) Ω _ _ _ (toFractionFieldIn R).toAlgebra _ :=
  @AlgHom.mk R (fractionFieldIn R) Ω _ _ _ (toFractionFieldIn R).toAlgebra _
    { toFun := fun z => (z : Ω), map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl } (fun _ => rfl)

theorem fractionFieldInInclusion_apply (R : Subalgebra k Ω) (z : fractionFieldIn R) : fractionFieldInInclusion R z = (z : Ω) := rfl

theorem isIntegrallyClosed_subalgebra_iff (R : Subalgebra k Ω) :
    IsIntegrallyClosed R ↔ ∀ x : Ω, (∃ a ∈ R, ∃ b ∈ R, x = a / b) → IsIntegral R x → x ∈ R := by
  letI : Algebra R (fractionFieldIn R) := (toFractionFieldIn R).toAlgebra
  haveI := isFractionRing_fractionFieldIn R
  have hψ : Function.Injective (fractionFieldInInclusion R) := fun a b h => Subtype.ext (by rwa [fractionFieldInInclusion_apply, fractionFieldInInclusion_apply] at h)
  rw [isIntegrallyClosed_iff (fractionFieldIn R)]
  constructor
  · intro h x hx hint
    have hxF : x ∈ fractionFieldIn R := (mem_fractionFieldIn_iff R x).mpr hx
    have : IsIntegral R (⟨x, hxF⟩ : fractionFieldIn R) := (isIntegral_algHom_iff (fractionFieldInInclusion R) hψ).mp hint
    obtain ⟨y, hy⟩ := h this
    have e : (y : Ω) = x := congrArg (fun z : fractionFieldIn R => (z : Ω)) hy
    rw [← e]; exact y.2
  · intro h x hint
    have hx' := h (x : Ω) ((mem_fractionFieldIn_iff R x).mp x.2)
      ((isIntegral_algHom_iff (fractionFieldInInclusion R) hψ).mpr hint)
    exact ⟨⟨x, hx'⟩, Subtype.ext rfl⟩

theorem exists_mul_isIntegral_of_isIntegral {A : Subalgebra k Ω} (R₀ : Subalgebra A Ω) (R' : Subalgebra k Ω) (D : Set Ω)
    (hD1 : 1 ∈ D) (hDm : ∀ a ∈ D, ∀ b ∈ D, a * b ∈ D) (hDR : ∀ d ∈ D, d ∈ R₀)
    (hden : ∀ r ∈ R', ∃ d ∈ D, d * r ∈ R₀) {x : Ω} (hx : IsIntegral R' x) :
    ∃ d ∈ D, IsIntegral R₀ (d * x) := by
  classical
  obtain ⟨f, hfm, hfx⟩ := hx
  set p : Polynomial Ω := f.map (algebraMap R' Ω) with hp
  have hpm : p.Monic := hfm.map _
  have hpx : p.eval x = 0 := by rw [hp, eval_map]; exact hfx
  have hpc : ∀ i, p.coeff i ∈ R' := by
    intro i; rw [hp, coeff_map]; exact (f.coeff i).2
  choose dd hdd using fun i => hden (p.coeff i) (hpc i)
  set n := p.natDegree
  set s := ∏ i ∈ Finset.range n, dd i with hs
  have hsD : s ∈ D := by
    rw [hs]
    induction n with
    | zero => simpa using hD1
    | succ m ih => rw [Finset.prod_range_succ]; exact hDm _ ih _ (hdd m).1
  have hsc : ∀ i < n, s * p.coeff i ∈ R₀ := by
    intro i hi
    rw [hs, ← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hi)]
    have hrest : ∏ j ∈ (Finset.range n).erase i, dd j ∈ R₀ := by
      apply Subalgebra.prod_mem
      intro j _; exact hDR _ (hdd j).1
    rw [mul_comm (dd i), mul_assoc]
    exact R₀.mul_mem hrest (hdd i).2
  set q := p.scaleRoots s with hq
  have hqm : q.Monic := by
    rw [Monic, leadingCoeff, hq, natDegree_scaleRoots, coeff_scaleRoots, Nat.sub_self, pow_zero,
      mul_one]
    exact hpm.coeff_natDegree
  have hql : q ∈ lifts (algebraMap R₀ Ω) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [hq, coeff_scaleRoots]
    rcases lt_trichotomy i n with hi | hi | hi
    · have e : p.coeff i * s ^ (p.natDegree - i) = (s * p.coeff i) * s ^ (n - i - 1) := by
        rw [mul_comm s, mul_assoc, ← pow_succ']; congr 2; omega
      rw [e]
      exact ⟨⟨_, R₀.mul_mem (hsc i hi) (R₀.pow_mem (hDR s hsD) _)⟩, rfl⟩
    · rw [hi, Nat.sub_self, pow_zero, mul_one, hpm.coeff_natDegree]
      exact ⟨1, by simp⟩
    · rw [coeff_eq_zero_of_natDegree_lt hi, zero_mul]
      exact ⟨0, by simp⟩
  obtain ⟨q0, hq0, -, hq0m⟩ := lifts_and_natDegree_eq_and_monic hql hqm
  refine ⟨s, hsD, q0, hq0m, ?_⟩
  rw [← eval_map, hq0, hq]
  have := scaleRoots_eval₂_eq_zero (RingHom.id Ω) (r := x) (s := s) (by rw [eval₂_id]; exact hpx)
  rwa [eval₂_id, RingHom.id_apply] at this

end Foliation.Curves.Local.Derivations
