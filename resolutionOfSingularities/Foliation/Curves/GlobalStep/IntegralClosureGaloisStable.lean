import Foliation.Curves.GlobalStep.BlowupGaloisDescentComponents

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra

universe u

section IC
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

def subalgebraImageInExtension (A : Subalgebra k K) : Subalgebra k L := A.map (IsScalarTower.toAlgHom k K L)

theorem mem_subalgebraImageInExtension {A : Subalgebra k K} {x : L} : x ∈ subalgebraImageInExtension A ↔ ∃ a ∈ A, algebraMap K L a = x :=
  Subalgebra.mem_map

theorem mem_integralClosureInField_iff_isIntegral_subalgebraImageInExtension (A : Subalgebra k K) (x : L) : x ∈ integralClosureInField (L := L) A ↔ IsIntegral (subalgebraImageInExtension (L := L) A) x := by
  constructor
  · rintro ⟨p, hp, hc, he⟩
    have hl : p.map (algebraMap K L) ∈ Polynomial.lifts (algebraMap (subalgebraImageInExtension (L := L) A) L) := by
      refine (Polynomial.lifts_iff_coeff_lifts _).2 fun j => ?_
      rw [Polynomial.coeff_map]
      exact ⟨⟨_, mem_subalgebraImageInExtension.2 ⟨_, hc j, rfl⟩⟩, rfl⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl (hp.map _)
    refine ⟨q, hqm, ?_⟩
    rw [← Polynomial.eval_map, hq, Polynomial.eval_map]
    exact he
  · rintro ⟨q, hqm, he⟩
    have hl : q.map (algebraMap (subalgebraImageInExtension (L := L) A) L) ∈ Polynomial.lifts (algebraMap K L) := by
      refine (Polynomial.lifts_iff_coeff_lifts _).2 fun j => ?_
      rw [Polynomial.coeff_map]
      obtain ⟨a, -, ha⟩ := mem_subalgebraImageInExtension.1 (q.coeff j).2
      exact ⟨a, ha⟩
    obtain ⟨p, hp, -, hpm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl (hqm.map _)
    refine ⟨p, hpm, fun j => ?_, ?_⟩
    · have h1 : algebraMap K L (p.coeff j) = algebraMap (subalgebraImageInExtension (L := L) A) L (q.coeff j) := by
        rw [← Polynomial.coeff_map, hp, Polynomial.coeff_map]
      obtain ⟨a, ha, ha'⟩ := mem_subalgebraImageInExtension.1 (q.coeff j).2
      have : algebraMap K L (p.coeff j) = algebraMap K L a := by rw [h1, ha']; rfl
      rw [(algebraMap K L).injective this]; exact ha
    · rw [← Polynomial.eval_map, hp, Polynomial.eval_map]; exact he

theorem subalgebraImageInExtension_le_of_coe_eq_integralClosureInField {A : Subalgebra k K} {At : Subalgebra k L} (hAt : (At : Set L) = integralClosureInField A) : subalgebraImageInExtension A ≤ At := by
  intro x hx
  rw [← SetLike.mem_coe, hAt]
  exact (mem_integralClosureInField_iff_isIntegral_subalgebraImageInExtension A x).2 (isIntegral_algebraMap (R := subalgebraImageInExtension (L := L) A) (x := ⟨x, hx⟩))

theorem algebraMap_mem_of_coe_eq_integralClosureInField {A : Subalgebra k K} {At : Subalgebra k L} (hAt : (At : Set L) = integralClosureInField A) {a : K} (ha : a ∈ A) :
    algebraMap K L a ∈ At := subalgebraImageInExtension_le_of_coe_eq_integralClosureInField hAt (mem_subalgebraImageInExtension.2 ⟨a, ha, rfl⟩)

variable [Desingularization.PerfectBaseField k]

theorem normal_of_coe_eq_integralClosureInField {A : Subalgebra k K} {At : Subalgebra k L} (hAt : (At : Set L) = integralClosureInField A) :
    IsNormal At := by
  intro y hy
  rw [← SetLike.mem_coe, hAt]
  refine (mem_integralClosureInField_iff_isIntegral_subalgebraImageInExtension A y).2 ((Localizations.isIntegral_iff_forall_isValuationSubalgebra k).2 fun O hO hAO => ?_)
  refine (Localizations.isIntegral_iff_forall_isValuationSubalgebra k).1 hy O hO fun t ht => ?_
  have : t ∈ integralClosureInField (L := L) A := by rw [← hAt]; exact ht
  rw [mem_integralClosureInField_iff_isIntegral_subalgebraImageInExtension] at this
  exact (Localizations.isIntegral_iff_forall_isValuationSubalgebra k).1 this O hO hAO

end IC

section Gal
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

theorem algEquiv_apply_mem_integralClosureInField (A : Subalgebra k K) (σ : L ≃ₐ[K] L) {x : L} (hx : x ∈ integralClosureInField (L := L) A) : σ x ∈ integralClosureInField (L := L) A := by
  obtain ⟨p, hp, hc, he⟩ := hx
  refine ⟨p, hp, hc, ?_⟩
  rw [← Polynomial.aeval_def] at he ⊢
  have := Polynomial.aeval_algHom_apply σ.toAlgHom x p
  rw [show σ x = σ.toAlgHom x from rfl, this, he, map_zero]

theorem algEquiv_apply_mem_of_coe_eq_integralClosureInField {A : Subalgebra k K} {At : Subalgebra k L} (hAt : (At : Set L) = integralClosureInField A) (σ : L ≃ₐ[K] L) {x : L}
    (hx : x ∈ At) : σ x ∈ At := by
  rw [← SetLike.mem_coe, hAt] at hx ⊢; exact algEquiv_apply_mem_integralClosureInField A σ hx

end Gal

section Vt
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem map_prod_of_multiplicativeOn {S : Subalgebra k L} {vt : L → ℝ} (h1 : vt 1 = 1)
    (hm : ∀ a ∈ S, ∀ b ∈ S, vt (a * b) = vt a * vt b ∧ vt (a + b) ≤ max (vt a) (vt b))
    {ι : Type*} (s : Finset ι) (f : ι → L) (hf : ∀ i ∈ s, f i ∈ S) : vt (∏ i ∈ s, f i) = ∏ i ∈ s, vt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h1]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      (hm _ (hf a (Finset.mem_insert_self a s)) _ (S.prod_mem fun i hi => hf i (Finset.mem_insert_of_mem hi))).1,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem map_pow_of_multiplicativeOn {S : Subalgebra k L} {vt : L → ℝ} (h1 : vt 1 = 1)
    (hm : ∀ a ∈ S, ∀ b ∈ S, vt (a * b) = vt a * vt b ∧ vt (a + b) ≤ max (vt a) (vt b))
    {a : L} (ha : a ∈ S) (n : ℕ) : vt (a ^ n) = vt a ^ n := by
  have := map_prod_of_multiplicativeOn h1 hm (Finset.range n) (fun _ : ℕ => a) (fun _ _ => ha)
  simpa using this

theorem map_ne_zero_of_isUnitIn_of_multiplicativeOn {S : Subalgebra k L} {vt : L → ℝ} (h1 : vt 1 = 1)
    (hm : ∀ a ∈ S, ∀ b ∈ S, vt (a * b) = vt a * vt b ∧ vt (a + b) ≤ max (vt a) (vt b))
    {a : L} (ha : IsUnitIn S a) : vt a ≠ 0 := by
  intro h0
  have := (hm a ha.1 a⁻¹ ha.2.2).1
  rw [mul_inv_cancel₀ ha.2.1, h1, h0, zero_mul] at this
  exact one_ne_zero this

def semivaluationSupport (At S : Subalgebra k L) (hAS : At ≤ S) (vt : L → ℝ) (h0 : vt 0 = 0) (hnn : ∀ a ∈ S, 0 ≤ vt a ∧ vt a ≤ 1)
    (hm : ∀ a ∈ S, ∀ b ∈ S, vt (a * b) = vt a * vt b ∧ vt (a + b) ≤ max (vt a) (vt b)) : Ideal At where
  carrier := {a | vt (a : L) = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    have h := (hm _ (hAS a.2) _ (hAS b.2)).2
    rw [ha, hb, max_self] at h
    exact le_antisymm (by simpa using h) (hnn _ (hAS (a + b).2)).1
  zero_mem' := by
    show vt ((0 : At) : L) = 0
    simpa using h0
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul] at *
    rw [(hm _ (hAS c.2) _ (hAS a.2)).1, ha, mul_zero]

theorem semivaluationSupport_isPrime (At S : Subalgebra k L) (hAS : At ≤ S) (vt : L → ℝ) (h0 : vt 0 = 0) (h1 : vt 1 = 1)
    (hnn : ∀ a ∈ S, 0 ≤ vt a ∧ vt a ≤ 1)
    (hm : ∀ a ∈ S, ∀ b ∈ S, vt (a * b) = vt a * vt b ∧ vt (a + b) ≤ max (vt a) (vt b)) :
    (semivaluationSupport At S hAS vt h0 hnn hm).IsPrime := by
  refine ⟨fun h => ?_, fun {a b} hab => ?_⟩
  · have : (1 : At) ∈ semivaluationSupport At S hAS vt h0 hnn hm := by rw [h]; trivial
    have h' : vt 1 = 0 := this
    rw [h1] at h'; exact one_ne_zero h'
  · have h : vt ((a : L) * b) = 0 := hab
    rw [(hm _ (hAS a.2) _ (hAS b.2)).1] at h
    exact mul_eq_zero.1 h

theorem mem_semivaluationSupport {At S : Subalgebra k L} {hAS : At ≤ S} {vt : L → ℝ} {h0} {hnn} {hm} (a : At) :
    a ∈ semivaluationSupport At S hAS vt h0 hnn hm ↔ vt (a : L) = 0 := Iff.rfl

end Vt

end Foliation.Curves.GlobalStep
