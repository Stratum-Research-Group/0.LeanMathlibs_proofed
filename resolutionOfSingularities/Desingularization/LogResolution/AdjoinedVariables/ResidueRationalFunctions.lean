import Desingularization.LogResolution.HahnFieldEmbeddings.WordExtension
import Desingularization.HahnEmbedding.ResidueAutomorphism
import Mathlib.FieldTheory.RatFunc.Basic
open Set Polynomial

namespace Desingularization.LogResolution.AdditiveWords.ResidueRationalFunction
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.AbsorbingWords.GaussPointIsometries

universe u

theorem norm_aeval_le_one_and_coeff_zero {k κ : Type*} [Field k] [Field κ] [Algebra k κ] {z : Desingularization.AbsorbingWords.RealHahnSeries κ} (hz : ‖z‖ ≤ 1)
    (g : k[X]) : ‖aeval z g‖ ≤ 1 ∧ (aeval z g).coeff 0 = aeval (z.coeff 0) g := by
  induction g using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, Desingularization.AbsorbingWords.RealHahnSeries.algebraMap_eq_C, Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero]
    exact ⟨Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _, rfl⟩
  | add p q hp hq =>
    rw [map_add, map_add, Desingularization.AbsorbingWords.RealHahnSeries.coeff_add, hp.2, hq.2]
    exact ⟨(Desingularization.AbsorbingWords.GaussPointIsometries.valuationRing κ).add_mem hp.1 hq.1, rfl⟩
  | monomial n a ih =>
    have e : (C a * X ^ (n + 1) : k[X]) = (C a * X ^ n) * X := by ring
    rw [e, map_mul (aeval z) (C a * X ^ n) X, map_mul (aeval (z.coeff 0)) (C a * X ^ n) X,
      aeval_X, aeval_X, Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_mul ih.1 hz, ih.2]
    exact ⟨(Desingularization.AbsorbingWords.GaussPointIsometries.valuationRing κ).mul_mem ih.1 hz, rfl⟩

instance instInfiniteRatFunc (k : Type*) [Field k] : Infinite (RatFunc k) :=
  Infinite.of_injective (algebraMap k[X] (RatFunc k)) (IsFractionRing.injective k[X] (RatFunc k))

variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ}

noncomputable def residueAt (ω : K) (ξ : Desingularization.AbsorbingWords.GradedEmbedding k κ v) : κ := ((Quotient.out ξ).1 ω).coeff 0

theorem residueAt_mk {ω : K} (hω : v ω ≤ 1) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) :
    residueAt ω (Quotient.mk (Desingularization.AbsorbingWords.sameGradedSetoid k κ v) ⟨Q, hQ⟩) = (Q ω).coeff 0 := by
  unfold residueAt
  have h : Desingularization.AbsorbingWords.SameGraded (Quotient.out (Quotient.mk (Desingularization.AbsorbingWords.sameGradedSetoid k κ v) ⟨Q, hQ⟩)).1 Q :=
    Quotient.mk_out (s := Desingularization.AbsorbingWords.sameGradedSetoid k κ v) ⟨Q, hQ⟩
  have hP := (Quotient.out (Quotient.mk (Desingularization.AbsorbingWords.sameGradedSetoid k κ v) ⟨Q, hQ⟩)).2
  exact (Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_eq_of_sameGraded h (by rw [hP ω]; exact hω)).symm

theorem aeval_residueAt_ne_zero {ω : K} (hT : ∀ g : k[X], g ≠ 0 → v (aeval ω g) = 1) (ξ : Desingularization.AbsorbingWords.GradedEmbedding k κ v)
    {g : k[X]} (hg : g ≠ 0) : aeval (residueAt ω ξ) g ≠ 0 := by
  set Q := (Quotient.out ξ).1
  have hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v := (Quotient.out ξ).2
  have hω : ‖Q ω‖ ≤ 1 := by
    rw [hQ ω]; have := hT X X_ne_zero; rw [aeval_X] at this; exact this.le
  have h1 : ‖Q (aeval ω g)‖ = 1 := by rw [hQ]; exact hT g hg
  rw [← aeval_algHom_apply] at h1
  intro h0
  have h2 := (norm_aeval_le_one_and_coeff_zero hω g).2
  unfold residueAt at h0
  rw [← h2] at h0
  have := (Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_eq_zero_iff_norm_lt_one (norm_aeval_le_one_and_coeff_zero hω g).1).1 h0
  rw [h1] at this
  exact lt_irrefl _ this

variable {I : Type*} {N n : ℕ} (S : Desingularization.AbsorbingWords.MoveSystem k κ (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.PointClassOver k κ v) (Desingularization.AbsorbingWords.GradedEmbedding k κ v) I N n)
  (h1 : ∀ Q hQ, S.xi (Desingularization.AbsorbingWords.mkPointClassOver Q hQ) = Quotient.mk (Desingularization.AbsorbingWords.sameGradedSetoid k κ v) ⟨Q, hQ⟩)
  (h2 : ∀ Q hQ, (S.L (S.xi (Desingularization.AbsorbingWords.mkPointClassOver Q hQ)) : Set κ) = Desingularization.AbsorbingWords.residueFieldImage Q)
  (h4 : ∀ (g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (z : Desingularization.AbsorbingWords.RealHahnSeries κ), ‖z‖ ≤ 1 →
    S.res g (z.coeff 0) = ((g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) z).coeff 0)

include h1 h2 in
theorem residueAt_mem_defField {ω : K} (hω : v ω ≤ 1) (ξ : Desingularization.AbsorbingWords.GradedEmbedding k κ v) : residueAt ω ξ ∈ S.L ξ := by
  set Q := (Quotient.out ξ).1
  have hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v := (Quotient.out ξ).2
  have e : S.xi (Desingularization.AbsorbingWords.mkPointClassOver Q hQ) = ξ := by rw [h1]; exact Quotient.out_eq ξ
  have hL : (S.L ξ : Set κ) = Desingularization.AbsorbingWords.residueFieldImage Q := by rw [← e, h2]
  show residueAt ω ξ ∈ (S.L ξ : Set κ)
  rw [hL]
  exact ⟨ω, by rw [hQ ω]; exact hω, rfl⟩

include h4 in
theorem toAut_residueAt {ω : K} (hω : v ω ≤ 1) (g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (ξ : Desingularization.AbsorbingWords.GradedEmbedding k κ v) :
    S.res g (residueAt ω ξ) = residueAt ω (g • ξ) := by
  set Q := (Quotient.out ξ).1
  have hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v := (Quotient.out ξ).2
  have hQω : ‖Q ω‖ ≤ 1 := by rw [hQ ω]; exact hω
  have e : ξ = Quotient.mk (Desingularization.AbsorbingWords.sameGradedSetoid k κ v) ⟨Q, hQ⟩ := (Quotient.out_eq ξ).symm
  have hgQ : ((g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v :=
    fun f => (Desingularization.AbsorbingWords.isometricAut.norm_apply g (Q f)).trans (hQ f)
  have e2 : g • ξ = Quotient.mk (Desingularization.AbsorbingWords.sameGradedSetoid k κ v)
      ⟨((g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q, hgQ⟩ := by
    conv_lhs => rw [e]
    rfl
  rw [e2, residueAt_mk hω _ hgQ]
  unfold residueAt
  rw [h4 g _ hQω]
  rfl

theorem coe_aeval {L : IntermediateField k κ} (x : L) (p : k[X]) :
    ((aeval x p : L) : κ) = aeval (x : κ) p := (aeval_algHom_apply L.val x p).symm

noncomputable def residueRatFuncAlgHom {ω : K} (hT : ∀ g : k[X], g ≠ 0 → v (aeval ω g) = 1) (ξ : Desingularization.AbsorbingWords.GradedEmbedding k κ v) :
    RatFunc k →ₐ[k] S.L ξ :=
  RatFunc.liftAlgHom
    (aeval (⟨residueAt ω ξ, residueAt_mem_defField S h1 h2
      (by have := hT X X_ne_zero; rw [aeval_X] at this; exact this.le) ξ⟩ : S.L ξ))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (by
      rw [injective_iff_map_eq_zero]
      intro g hg
      by_contra hne
      apply aeval_residueAt_ne_zero hT ξ hne
      have := congrArg (fun x : S.L ξ => (x : κ)) hg
      rw [coe_aeval] at this
      simpa using this))

theorem residueRatFuncAlgHom_apply {ω : K} (hT : ∀ g : k[X], g ≠ 0 → v (aeval ω g) = 1) (ξ : Desingularization.AbsorbingWords.GradedEmbedding k κ v)
    (c : RatFunc k) :
    ((residueRatFuncAlgHom S h1 h2 hT ξ c : S.L ξ) : κ) =
      aeval (residueAt ω ξ) c.num / aeval (residueAt ω ξ) c.denom := by
  conv_lhs => rw [← RatFunc.num_div_denom c]
  unfold residueRatFuncAlgHom
  rw [RatFunc.liftAlgHom_apply_div, IntermediateField.coe_div, coe_aeval, coe_aeval]

include h4 in
theorem toAut_residueRatFuncAlgHom {ω : K} (hT : ∀ g : k[X], g ≠ 0 → v (aeval ω g) = 1) (g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (ξ : Desingularization.AbsorbingWords.GradedEmbedding k κ v) (c : RatFunc k) :
    S.res g ((residueRatFuncAlgHom S h1 h2 hT ξ c : S.L ξ) : κ) = ((residueRatFuncAlgHom S h1 h2 hT (g • ξ) c : S.L (g • ξ)) : κ) := by
  have hω : v ω ≤ 1 := by have := hT X X_ne_zero; rw [aeval_X] at this; exact this.le
  rw [residueRatFuncAlgHom_apply, residueRatFuncAlgHom_apply, map_div₀, ← toAut_residueAt S h4 hω g ξ]
  congr 1 <;> exact (aeval_algHom_apply (S.res g).toAlgHom _ _).symm

noncomputable def ratFuncAlgHom {ω : K} (hT : ∀ g : k[X], g ≠ 0 → v (aeval ω g) = 1) : RatFunc k →ₐ[k] K :=
  RatFunc.liftAlgHom (aeval ω)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (by
      rw [injective_iff_map_eq_zero]
      intro g hg
      by_contra hne
      have := hT g hne
      rw [hg, map_zero] at this
      exact zero_ne_one this))

theorem norm_div_le_one_and_coeff_zero {x y : Desingularization.AbsorbingWords.RealHahnSeries κ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ = 1) :
    ‖x / y‖ ≤ 1 ∧ (x / y).coeff 0 = x.coeff 0 / y.coeff 0 := by
  have hq : ‖x / y‖ ≤ 1 := by rw [norm_div, hy, div_one]; exact hx
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  have hc : y.coeff 0 ≠ 0 := fun h => by
    have := (Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_eq_zero_iff_norm_lt_one hy.le).1 h; rw [hy] at this; exact lt_irrefl _ this
  refine ⟨hq, ?_⟩
  rw [eq_div_iff hc, ← Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_mul hq hy.le, div_mul_cancel₀ x hy0]

theorem norm_ratFuncAlgHom_le_one_and_coeff_zero {ω : K} (hT : ∀ g : k[X], g ≠ 0 → v (aeval ω g) = 1) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ)
    (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (c : RatFunc k) :
    ‖Q (ratFuncAlgHom hT c)‖ ≤ 1 ∧
      (Q (ratFuncAlgHom hT c)).coeff 0 = ((residueRatFuncAlgHom S h1 h2 hT (S.xi (Desingularization.AbsorbingWords.mkPointClassOver Q hQ)) c : S.L _) : κ) := by
  have hω : v ω ≤ 1 := by have := hT X X_ne_zero; rw [aeval_X] at this; exact this.le
  have hQω : ‖Q ω‖ ≤ 1 := by rw [hQ ω]; exact hω
  have e : Q (ratFuncAlgHom hT c) = aeval (Q ω) c.num / aeval (Q ω) c.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom c]
    unfold ratFuncAlgHom
    rw [RatFunc.liftAlgHom_apply_div, map_div₀, ← aeval_algHom_apply, ← aeval_algHom_apply]
  have hd : ‖aeval (Q ω) c.denom‖ = 1 := by
    rw [aeval_algHom_apply, hQ]; exact hT _ (RatFunc.denom_ne_zero c)
  have hdiv := norm_div_le_one_and_coeff_zero (norm_aeval_le_one_and_coeff_zero hQω c.num).1 hd
  refine ⟨by rw [e]; exact hdiv.1, ?_⟩
  rw [e, hdiv.2, (norm_aeval_le_one_and_coeff_zero hQω _).2, (norm_aeval_le_one_and_coeff_zero hQω _).2, residueRatFuncAlgHom_apply, h1, residueAt_mk hω Q hQ]

end Desingularization.LogResolution.AdditiveWords.ResidueRationalFunction
