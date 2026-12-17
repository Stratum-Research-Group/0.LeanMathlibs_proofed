import Desingularization.FunctorialResolution.FormalTubes.AmbientChartConditions
import Desingularization.FunctorialResolution.FormalTubes.CompletionLifts.ModPowerBijections
import Desingularization.FunctorialResolution.FormalTubes.TaylorLifts
import Desingularization.FunctorialResolution.FormalTubes.FittingJacobian.KaehlerMinors
universe u

open Polynomial

namespace Desingularization.FunctorialResolution.FormalTubes

namespace CompletedIntegralClosure

lemma mem_nonZeroDivisors_of_right {R : Type*} [CommRing R] (r : R) (h : ∀ x, x * r = 0 → x = 0) : r ∈ nonZeroDivisors R := by
  exact mem_nonZeroDivisors_iff_right.mpr h

private lemma isAdicComplete_span_algebraMap (S : Type u) [CommRing S] (t : S) :
    IsAdicComplete (Ideal.span {algebraMap S (ParameterCompletion S t) t}) (ParameterCompletion S t) := by
  have h := AdicCompletion.isAdicComplete_self (Ideal.span {t}) (Submodule.fg_span_singleton t)
  rw [Ideal.map_span, Set.image_singleton] at h
  exact h

lemma parameterCompletion_mem_nonZeroDivisors (S : Type u) [CommRing S] (t : S) (ht : t ∈ nonZeroDivisors S) :
    algebraMap S (ParameterCompletion S t) t ∈ nonZeroDivisors (ParameterCompletion S t) := by
  set θ := algebraMap S (ParameterCompletion S t) with hθ
  have hH : IsHausdorff (Ideal.span {θ t}) (ParameterCompletion S t) :=
    (isAdicComplete_span_algebraMap S t).toIsHausdorff
  have hB := CompletionLifts.bijectiveModPow_parameterCompletion S t
  apply mem_nonZeroDivisors_of_right
  intro x hx
  refine CompletionLifts.eq_of_isHausdorff hH (fun n => ?_)
  obtain ⟨b, hb⟩ := (hB (n + 1)).1 x
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hb
  rw [← hθ] at hw
  have h1 : θ (b * t) ∈ Ideal.span {θ t ^ (n + 1)} := by
    rw [Ideal.mem_span_singleton]
    refine ⟨-(θ t * w), ?_⟩
    rw [map_mul]
    linear_combination hx + θ t * hw
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp ((hB (n + 1)).2 (b * t) h1)
  have hbs : b = t ^ n * s := by
    have h2 : (b - t ^ n * s) * t = 0 := by linear_combination hs
    exact sub_eq_zero.mp (mem_nonZeroDivisors_iff_right.mp ht _ h2)
  rw [sub_zero, Ideal.mem_span_singleton]
  refine ⟨θ s + θ t * w, ?_⟩
  have hx' : x = θ b + w * θ t ^ (n + 1) := by linear_combination -hw
  rw [hx', hbs, map_mul, map_pow]
  ring

lemma parameterCompletion_isAdicComplete (S : Type u) [CommRing S] (t : S) :
    IsAdicComplete (Ideal.span {algebraMap S (ParameterCompletion S t) t}) (ParameterCompletion S t) := by
  exact isAdicComplete_span_algebraMap S t

end CompletedIntegralClosure

open CompletedIntegralClosure in
theorem parameterCompletion_properties : ParameterCompletionProperties.{u} := by
  intro S _ t ht
  have hB := CompletionLifts.bijectiveModPow_parameterCompletion S t
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [IsAdicCompleteNonZeroDivisor]
    exact ⟨parameterCompletion_mem_nonZeroDivisors S t ht, parameterCompletion_isAdicComplete S t⟩
  · intro n x
    obtain ⟨s, hs⟩ := (hB n).1 x
    exact ⟨s, Ideal.mem_span_singleton.mp hs⟩
  · intro n s h
    exact Ideal.mem_span_singleton.mp ((hB n).2 s (Ideal.mem_span_singleton.mpr h))
  · intro Q _ f hQ
    exact CompletionLifts.exists_lift_of_bijectiveModPow _ t f hB hQ

namespace CompletedIntegralClosure

def weightedEval {S : Type*} [CommRing S] (t b : S) (j n : ℕ) (c : Fin n → S) : S :=
  b ^ n + ∑ i : Fin n, c i * t ^ (j * (i.1 + 1)) * b ^ (n - 1 - i.1)

end CompletedIntegralClosure

private lemma map_weightedEval {S S' : Type*} [CommRing S] [CommRing S'] (φ : S →+* S') (t b : S) (j n : ℕ)
    (c : Fin n → S) :
    φ (CompletedIntegralClosure.weightedEval t b j n c) =
      CompletedIntegralClosure.weightedEval (φ t) (φ b) j n (fun i => φ (c i)) := by
  simp [CompletedIntegralClosure.weightedEval, map_add, map_sum, map_mul, map_pow]

private lemma weightedEval_sub_single_last {S : Type*} [CommRing S] (t b : S) (j n : ℕ) (c : Fin (n + 1) → S)
    (e : S) :
    CompletedIntegralClosure.weightedEval t b j (n + 1) (c - Pi.single (Fin.last n) e) =
      CompletedIntegralClosure.weightedEval t b j (n + 1) c - e * t ^ (j * (n + 1)) := by
  simp only [CompletedIntegralClosure.weightedEval, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have : ∑ i : Fin (n + 1), (Pi.single (Fin.last n) e : Fin (n + 1) → S) i * t ^ (j * (i.1 + 1)) * b ^ (n + 1 - 1 - i.1) =
      e * t ^ (j * (n + 1)) := by
    rw [Finset.sum_eq_single (Fin.last n)]
    · simp
    · intro i _ hi
      simp [Pi.single_apply, hi]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [this]
  ring

open CompletedIntegralClosure in
theorem completion_integrallyClosedAtParameter : CompletionIntegrallyClosedAtParameter.{u} := by
  intro S _ t _ hS b j n c hb
  have hB := CompletionLifts.bijectiveModPow_parameterCompletion S t
  set θ := algebraMap S (ParameterCompletion S t) with hθ
  rcases n with _ | n
  · have h1 : (1 : ParameterCompletion S t) = 0 := by simpa using hb
    have : b = 0 := by rw [← mul_one b, h1, mul_zero]
    rw [this]
    exact dvd_zero _
  · let m := j + j * (n + 1)
    let J : Ideal (ParameterCompletion S t) := Ideal.span {θ t ^ m}
    have happ : ∀ x, ∃ s : S, x - θ s ∈ J := fun x => (hB m).1 x
    choose σ hσ using happ
    let b₀ := σ b
    let c₀ : Fin (n + 1) → S := fun i => σ (c i)
    have hmk : ∀ x, Ideal.Quotient.mk J (θ (σ x)) = Ideal.Quotient.mk J x := fun x =>
      (Ideal.Quotient.eq.mpr (hσ x)).symm
    have hE : θ (weightedEval t b₀ j (n + 1) c₀) ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← RingHom.comp_apply, map_weightedEval]
      simp only [RingHom.comp_apply, b₀, c₀, hmk]
      rw [← map_weightedEval]
      have hb' : weightedEval (θ t) b j (n + 1) c = 0 := hb
      rw [hb', map_zero]
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton.mp ((hB m).2 _ hE)
    have hzero : weightedEval t b₀ j (n + 1) (c₀ - Pi.single (Fin.last n) (t ^ j * e)) = 0 := by
      rw [weightedEval_sub_single_last, he, pow_add]
      ring
    have hdiv : t ^ j ∣ b₀ := hS b₀ j (n + 1) _ hzero
    have h1 : θ t ^ j ∣ θ b₀ := by
      rw [← map_pow]
      exact map_dvd θ hdiv
    have h2 : θ t ^ j ∣ b - θ b₀ := by
      have := Ideal.mem_span_singleton.mp (hσ b)
      exact (pow_dvd_pow (θ t) (by omega : j ≤ m)).trans this
    have := dvd_add h1 h2
    rwa [add_sub_cancel] at this

theorem taylor_uniqueness : TaylorUniqueness.{u} := by
  intro k A _ _ _ T R y hE S _ f f' hH hT hk hy hdiv
  letI : Algebra k S := (f.comp (algebraMap k A)).toAlgebra
  let g : A →ₐ[k] S := { f with commutes' := fun _ => rfl }
  let g' : A →ₐ[k] S := { f' with commutes' := fun r => (hk r).symm }
  letI := (MvPolynomial.aeval (R := k) (Fin.cons T y : Fin (R + 1) → A)).toRingHom.toAlgebra
  haveI := hE
  have hU : Algebra.FormallyUnramified (MvPolynomial (Fin (R + 1)) k) A := inferInstance
  refine RingHom.ext fun a => CompletionLifts.eq_of_isHausdorff hH (fun n => ?_)
  let J : Ideal S := Ideal.span {f T ^ n}
  have hIJ : Ideal.span {f T} ^ n ≤ J := by rw [Ideal.span_singleton_pow]
  have key := algHom_eq_of_formallyUnramified (Fin.cons T y : Fin (R + 1) → A)
    (fun i => f ((Fin.cons T y : Fin (R + 1) → A) i)) hU J (Ideal.span {f T}) n hIJ
    ((Ideal.Quotient.mkₐ k J).comp g) ((Ideal.Quotient.mkₐ k J).comp g')
    (fun i => rfl)
    (fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [g', hT]
      · simp [g', hy])
    (fun x => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, ← map_sub]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton.mpr (hdiv x)))
  have := congrArg (fun φ => φ a) key
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
  exact Ideal.Quotient.eq.mp this

theorem fittingIdeal_le_jacobian_dets : FittingIdealLeJacobian.{u} := by
  intro k B _ _ _ F A _ _ E N
  have h := fittingIdeal_kaehler_eq_jacobian_minors_mod_pow k B A F E N
  have h2 : fittingIdealOfFamily F ≤
      Ideal.map E.restriction (Ideal.span (E.jacobianDets N)) ⊔ Ideal.span {F.parameter ^ N} :=
    h ▸ le_sup_left
  rwa [Ideal.map_span] at h2

end Desingularization.FunctorialResolution.FormalTubes
