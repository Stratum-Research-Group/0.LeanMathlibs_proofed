import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdicFormallyEtaleLift
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrecompleteLifting
open NNReal

theorem isPrecomplete_map_of_surjective {R B : Type*} [CommRing R] [CommRing B] (q : R →+* B) (hq : Function.Surjective q)
    (J : Ideal R) (hJ : IsPrecomplete J R) : IsPrecomplete (J.map q) B := by
  refine ⟨fun {f} hf => ?_⟩
  have hd : ∀ n, ∃ d ∈ J ^ n, q d = f (n + 1) - f n := by
    intro n
    have h1 := hf (Nat.le_succ n)
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, ← Ideal.map_pow] at h1
    obtain ⟨d, hd, e⟩ := (Ideal.mem_map_iff_of_surjective q hq).1 (neg_mem h1)
    exact ⟨d, hd, by rw [e]; ring⟩
  choose d hdJ hdq using hd
  obtain ⟨F0, hF0⟩ := hq (f 0)
  let F : ℕ → R := fun n => F0 + ∑ k ∈ Finset.range n, d k
  have hF : ∀ n, q (F n) = f n := by
    intro n
    induction n with
    | zero => simp [F, hF0]
    | succ n ih =>
      simp only [F, Finset.sum_range_succ, map_add, map_sum] at ih ⊢
      rw [hdq n, ← add_assoc, ih]; ring
  have hc : ∀ m n, m ≤ n → F n - F m ∈ J ^ m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have : F (n + 1) - F m = (F n - F m) + d n := by
        simp only [F, Finset.sum_range_succ]; ring
      rw [this]
      exact Ideal.add_mem _ ih (Ideal.pow_le_pow_right hmn (hdJ n))
  obtain ⟨L, hL⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PthRootApproximation.exists_limit_of_isPrecomplete J hJ F hc
  refine ⟨q L, fun n => ?_⟩
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, ← Ideal.map_pow, ← hF n, ← map_sub]
  exact Ideal.mem_map_of_mem q (hL n)

theorem exists_ringHom_comp_eq_of_forall_mem_range {B C D : Type*} [CommRing B] [CommRing C] [CommRing D] (i : C →+* D)
    (hi : Function.Injective i) (f : B →+* D) (hf : ∀ x, f x ∈ i.range) :
    ∃ g : B →+* C, ∀ x, i (g x) = f x := by
  let e : C ≃+* i.range := RingEquiv.ofBijective i.rangeRestrict
    ⟨fun a b h => hi (congrArg Subtype.val h), i.rangeRestrict_surjective⟩
  refine ⟨e.symm.toRingHom.comp (f.codRestrict i.range hf), fun x => ?_⟩
  have : i (e.symm ⟨f x, hf x⟩) = ((e (e.symm ⟨f x, hf x⟩) : i.range) : D) := rfl
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [show f.codRestrict i.range hf x = ⟨f x, hf x⟩ from rfl, this, RingEquiv.apply_symm_apply]

theorem eq_zero_of_forall_le_pow {a r : ℝ≥0} (hr : r < 1) (h : ∀ n : ℕ, a ≤ r ^ n) : a = 0 := by
  have ht := NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr
  exact le_antisymm (ge_of_tendsto' ht h) (by positivity)

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrecompleteLifting
