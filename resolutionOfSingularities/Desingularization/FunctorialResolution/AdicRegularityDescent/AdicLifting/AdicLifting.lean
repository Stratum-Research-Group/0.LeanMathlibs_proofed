import Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.BlowupCharts
import Desingularization.Statements
universe u

namespace Desingularization.FunctorialResolution.AdicRegularityDescent.AdicLifting

open Desingularization.FunctorialResolution.FormalTubes

lemma mem_span_pow_smul_top_iff {S : Type*} [CommRing S] (s : S) (n : ℕ) (x : S) :
    x ∈ ((Ideal.span {s}) ^ n • ⊤ : Submodule S S) ↔ x ∈ Ideal.span {s ^ n} := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]

lemma eq_of_forall_sub_mem_span_pow {S : Type*} [CommRing S] {s : S} (hS : IsHausdorff (Ideal.span {s}) S) {x y : S}
    (h : ∀ n, x - y ∈ Ideal.span {s ^ n}) : x = y := by
  rw [← sub_eq_zero]
  refine hS.haus' _ fun n => ?_
  rw [SModEq.zero, mem_span_pow_smul_top_iff]
  exact h n

lemma map_mem_span_pow {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {a x : R} (n : ℕ)
    (h : x ∈ Ideal.span {a ^ n}) : f x ∈ Ideal.span {f a ^ n} := by
  rw [Ideal.mem_span_singleton] at h ⊢
  simpa using map_dvd f h

lemma exists_lift_of_modBijective {B C S : Type*} [CommRing B] [CommRing C] [CommRing S] (θ : B →+* C) (tB : B) (f : B →+* S)
    (hθ : ∀ n, AdicApproximation.BijectiveModPower θ tB n) (hS : IsAdicComplete (Ideal.span {f tB}) S) :
    ∃ ψ : C →+* S, ψ.comp θ = f := by
  classical
  choose b hb using fun n => (hθ n).1
  have key : ∀ x (m n : ℕ), m ≤ n → f (b m x) - f (b n x) ∈ Ideal.span {f tB ^ m} := by
    intro x m n hmn
    rw [← map_sub]
    apply map_mem_span_pow f m
    apply (hθ m).2
    have h1 : x - θ (b n x) ∈ Ideal.span {θ tB ^ m} :=
      Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ hmn) (hb n x)
    have := sub_mem h1 (hb m x)
    rwa [sub_sub_sub_cancel_left, ← map_sub] at this
  have hL : ∀ x, ∃ L, ∀ n, f (b n x) - L ∈ Ideal.span {f tB ^ n} := fun x => by
    obtain ⟨L, hL⟩ := hS.toIsPrecomplete.prec' (fun n => f (b n x))
      (fun {m n} hmn => by rw [SModEq.sub_mem, mem_span_pow_smul_top_iff]; exact key x m n hmn)
    exact ⟨L, fun n => by have := hL n; rwa [SModEq.sub_mem, mem_span_pow_smul_top_iff] at this⟩
  choose L hL using hL
  have char : ∀ x (b' : B) n, x - θ b' ∈ Ideal.span {θ tB ^ n} → L x - f b' ∈ Ideal.span {f tB ^ n} := by
    intro x b' n h
    have h1 : b n x - b' ∈ Ideal.span {tB ^ n} := (hθ n).2 _ (by
      have := sub_mem h (hb n x)
      rwa [sub_sub_sub_cancel_left, ← map_sub] at this)
    have h2 := map_mem_span_pow f n h1
    rw [map_sub] at h2
    have := sub_mem h2 (hL x n)
    rwa [sub_sub_sub_cancel_left] at this
  have ext' : ∀ u v : S, (∀ n, u - v ∈ Ideal.span {f tB ^ n}) → u = v :=
    fun u v h => eq_of_forall_sub_mem_span_pow hS.toIsHausdorff h
  refine ⟨{ toFun := L, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, ?_⟩
  · exact ext' _ _ fun n => by simpa using char 1 1 n (by simp)
  · intro x y
    refine ext' _ _ fun n => ?_
    have hxy := char (x * y) (b n x * b n y) n (by
      have e : x * y - θ (b n x * b n y) = (x - θ (b n x)) * y + θ (b n x) * (y - θ (b n y)) := by
        rw [map_mul]; ring
      rw [e]
      exact add_mem (Ideal.mul_mem_right _ _ (hb n x)) (Ideal.mul_mem_left _ _ (hb n y)))
    have hx := char x (b n x) n (hb n x)
    have hy := char y (b n y) n (hb n y)
    have e : L (x * y) - L x * L y =
        (L (x * y) - f (b n x * b n y)) - ((L x - f (b n x)) * L y + f (b n x) * (L y - f (b n y))) := by
      rw [map_mul]; ring
    rw [e]
    exact sub_mem hxy (add_mem (Ideal.mul_mem_right _ _ hx) (Ideal.mul_mem_left _ _ hy))
  · exact ext' _ _ fun n => by simpa using char 0 0 n (by simp)
  · intro x y
    refine ext' _ _ fun n => ?_
    have hxy := char (x + y) (b n x + b n y) n (by
      have e : x + y - θ (b n x + b n y) = (x - θ (b n x)) + (y - θ (b n y)) := by rw [map_add]; ring
      rw [e]
      exact add_mem (hb n x) (hb n y))
    have hx := char x (b n x) n (hb n x)
    have hy := char y (b n y) n (hb n y)
    have e : L (x + y) - (L x + L y) =
        (L (x + y) - f (b n x + b n y)) - ((L x - f (b n x)) + (L y - f (b n y))) := by
      rw [map_add]; ring
    rw [e]
    exact sub_mem hxy (add_mem hx hy)
  · ext b'
    exact ext' _ _ fun n => char _ b' n (by simp)

lemma adicCompletion_modBijective (S : Type u) [CommRing S] (t : S) : ∀ n, AdicApproximation.BijectiveModPower (algebraMap S (ParameterCompletion S t)) t n := by
  have hfg : (Ideal.span {t}).FG := ⟨{t}, by simp⟩
  have hmem : ∀ (n : ℕ) (x : ParameterCompletion S t), x ∈ Ideal.span {algebraMap S (ParameterCompletion S t) t ^ n} ↔
      AdicCompletion.eval (Ideal.span {t}) S n x = 0 := by
    intro n x
    have h1 : Ideal.span {algebraMap S (ParameterCompletion S t) t ^ n} = (Ideal.span {t} ^ n).map (algebraMap S (ParameterCompletion S t)) := by
      rw [Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, map_pow]
    rw [h1, ← Submodule.restrictScalars_mem S, ← Ideal.smul_top_eq_map,
      AdicCompletion.pow_smul_top_eq_ker_eval hfg, LinearMap.mem_ker]
  intro n
  refine ⟨fun x => ?_, fun s hs => ?_⟩
  · obtain ⟨s, hs⟩ := Submodule.mkQ_surjective _ (AdicCompletion.eval (Ideal.span {t}) S n x)
    refine ⟨s, ?_⟩
    rw [hmem, map_sub, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AdicCompletion.eval_of, hs, sub_self]
  · rw [hmem, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AdicCompletion.eval_of, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, smul_eq_mul, Ideal.mul_top] at hs
    rwa [Ideal.span_singleton_pow] at hs

end Desingularization.FunctorialResolution.AdicRegularityDescent.AdicLifting
