import Foliation.Curves.Local.Derivations.ResidueFieldLift
import Foliation.Curves.Local.Derivations.NegLogNormBasic

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

theorem K_le_Ka (K : IntermediateField k Ω) : K ≤ algClosureInCompletion K := le_relAlgClosure K

theorem decompositionGroup_apply_of_mem {σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K} (hσ : σ ∈ decompositionGroup K) {a : algClosureInCompletion K} (ha : (a : Ω) ∈ K) :
    σ a = a := hσ.1 a ha

theorem norm_decompositionGroup_apply {σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K} (hσ : σ ∈ decompositionGroup K) (a : algClosureInCompletion K) :
    ‖((σ a : algClosureInCompletion K) : Ω)‖ = ‖(a : Ω)‖ := hσ.2 a

theorem refl_mem_decompositionGroup : AlgEquiv.refl ∈ decompositionGroup K := ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem trans_mem_decompositionGroup {σ τ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K} (hσ : σ ∈ decompositionGroup K) (hτ : τ ∈ decompositionGroup K) :
    σ.trans τ ∈ decompositionGroup K :=
  ⟨fun a ha => by
      rw [AlgEquiv.trans_apply, hσ.1 a ha, hτ.1 a ha],
    fun a => by rw [AlgEquiv.trans_apply, hτ.2, hσ.2]⟩

theorem eval_decompositionGroup_apply_eq_zero {σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K} (hσ : σ ∈ decompositionGroup K) {q : Polynomial Ω}
    (hq : ∀ i, q.coeff i ∈ K) {a : algClosureInCompletion K} (ha : q.eval (a : Ω) = 0) :
    q.eval ((σ a : algClosureInCompletion K) : Ω) = 0 := by
  classical
  have hqK : ∀ i, q.coeff i ∈ algClosureInCompletion K := fun i => K_le_Ka K (hq i)
  set S : algClosureInCompletion K := ∑ i ∈ Finset.range (q.natDegree + 1), ⟨q.coeff i, hqK i⟩ * a ^ i with hS
  have hSc : ∀ b : algClosureInCompletion K, q.eval (b : Ω) =
      ((∑ i ∈ Finset.range (q.natDegree + 1), ⟨q.coeff i, hqK i⟩ * b ^ i : algClosureInCompletion K) : Ω) := by
    intro b
    rw [eval_eq_sum_range]
    push_cast
    rfl
  have hS0 : S = 0 := by
    apply Subtype.ext
    rw [hS, ← hSc, ha]
    rfl
  have hσS : σ S = ∑ i ∈ Finset.range (q.natDegree + 1), ⟨q.coeff i, hqK i⟩ * (σ a) ^ i := by
    rw [hS, _root_.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [_root_.map_mul, _root_.map_pow, hσ.1 _ (hq i)]
  rw [hSc, ← hσS, hS0, _root_.map_zero]
  rfl

theorem decompositionGroup_apply_mem_relAlgClosure {σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K} (hσ : σ ∈ decompositionGroup K) {E : IntermediateField k Ω}
    (hE : E ≤ K) {a : algClosureInCompletion K} (ha : (a : Ω) ∈ relAlgClosure E) : ((σ a : algClosureInCompletion K) : Ω) ∈ relAlgClosure E := by
  rw [mem_relAlgClosure_iff] at ha
  set q := (minpoly E (a : Ω)).map (algebraMap E Ω) with hqdef
  have hq0 : q ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero ha)
  have hcoef : ∀ i, q.coeff i ∈ E := fun i => by
    rw [hqdef, coeff_map]; exact ((minpoly E (a : Ω)).coeff i).2
  have hroot : q.eval (a : Ω) = 0 := by
    rw [hqdef, eval_map, ← aeval_def, minpoly.aeval]
  exact mem_relAlgClosure_of_root hq0 hcoef (eval_decompositionGroup_apply_eq_zero hσ (fun i => hE (hcoef i)) hroot)

theorem decompositionGroup_orbit_finite (a : algClosureInCompletion K) : {b : algClosureInCompletion K | ∃ σ ∈ decompositionGroup K, σ a = b}.Finite := by
  classical
  have hint : IsIntegral K (a : Ω) := (mem_relAlgClosure_iff _ _).mp a.2
  set q := (minpoly K (a : Ω)).map (algebraMap K Ω) with hqdef
  have hq0 : q ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hint)
  have hcoef : ∀ i, q.coeff i ∈ K := fun i => by
    rw [hqdef, coeff_map]; exact ((minpoly K (a : Ω)).coeff i).2
  have hroot : q.eval (a : Ω) = 0 := by
    rw [hqdef, eval_map, ← aeval_def, minpoly.aeval]
  refine Set.Finite.subset ((q.roots.toFinset.finite_toSet).preimage
    Subtype.val_injective.injOn) ?_
  rintro b ⟨σ, hσ, rfl⟩
  simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
  exact (mem_roots hq0).mpr (eval_decompositionGroup_apply_eq_zero hσ hcoef hroot)

theorem exists_pow_xpow_mem {F : MonomialFrame K} (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) :
    ∃ N : ℕ, 0 < N ∧ F.valuePow γ ^ N ∈ K := by
  refine (Submodule.span_induction
    (p := fun x _ => x ∈ divisibleValueGroup K ∧ ∃ N : ℕ, 0 < N ∧ F.valuePow x ^ N ∈ K)
    ?_ ?_ ?_ ?_ (hF.valueCoord_span γ hγ)).2
  · rintro _ ⟨i, rfl⟩
    exact ⟨addValReal_x_mem_divisibleValueGroup hF i, 1, one_pos, by rw [pow_one, hF.valuePow_valueCoord]; exact hF.valueCoord_mem i⟩
  · exact ⟨(divisibleValueGroup K).zero_mem, 1, one_pos, by rw [xpow_zero hF, pow_one]; exact one_mem _⟩
  · rintro x y - - ⟨hx, N, hN, hxN⟩ ⟨hy, M, hM, hyM⟩
    refine ⟨add_mem hx hy, N * M, Nat.mul_pos hN hM, ?_⟩
    rw [hF.valuePow_add x hx y hy, mul_pow, pow_mul, pow_mul']
    exact mul_mem (pow_mem hxN _) (pow_mem hyM _)
  · rintro a x - ⟨hx, N, hN, hxN⟩
    have hax : a • x ∈ divisibleValueGroup K := Submodule.smul_mem _ a hx
    refine ⟨hax, a.den * N, Nat.mul_pos a.den_pos hN, ?_⟩
    have key : ((a.den : ℤ) • (a • x) : ℝ) = a.num • x := by
      rw [zsmul_eq_mul, zsmul_eq_mul, Rat.smul_def, ← mul_assoc]
      congr 1
      have := congrArg (fun q : ℚ => (q : ℝ)) (Rat.den_mul_eq_num a)
      push_cast at this
      exact this
    have h1 : F.valuePow (a • x) ^ a.den = F.valuePow x ^ a.num := by
      rw [← zpow_natCast, ← xpow_zsmul hF hax, key, xpow_zsmul hF hx]
    rw [pow_mul, h1, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    exact zpow_mem hxN _

theorem norm_xpow_eq_exp_neg'' {F : MonomialFrame K} (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) :
    ‖F.valuePow γ‖ = Real.exp (-γ) := by
  have h := hF.addValReal_valuePow γ hγ
  have hp : 0 < ‖F.valuePow γ‖ := norm_pos_iff.mpr (hF.valuePow_ne_zero γ hγ)
  unfold addValReal at h
  rw [show -γ = Real.log ‖F.valuePow γ‖ by linarith, Real.exp_log hp]

theorem nu_le_of_norm_le {x y : Ω} (h : ‖x‖ ≤ ‖y‖) : addVal y ≤ addVal x := by
  by_cases hx : x = 0
  · rw [hx, nu_zero']; exact le_top
  have hy : y ≠ 0 := by
    intro hy; rw [hy, norm_zero] at h; exact hx (norm_le_zero_iff.mp h)
  rw [nu_of_ne hx, nu_of_ne hy, EReal.coe_le_coe_iff]
  unfold addValReal
  have := Real.log_le_log (norm_pos_iff.mpr hx) h
  linarith

theorem nu_eq_of_norm_eq {x y : Ω} (h : ‖x‖ = ‖y‖) : addVal x = addVal y :=
  le_antisymm (nu_le_of_norm_le h.ge) (nu_le_of_norm_le h.le)

theorem addValReal_eq_of_norm_eq {x y : Ω} (h : ‖x‖ = ‖y‖) : addValReal x = addValReal y := by
  unfold addValReal; rw [h]

end Foliation.Curves.Local.Derivations
