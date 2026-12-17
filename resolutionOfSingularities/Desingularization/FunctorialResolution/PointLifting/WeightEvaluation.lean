import Desingularization.FunctorialResolution.SmoothPairIndependence.GoodPoints
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.PointLifting

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.FormalTubes

noncomputable section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

def weightChar (ci ci' : K) : Multiplicative (ℕ × ℕ) →* K where
  toFun a := ci ^ (Multiplicative.toAdd a).1 * ci' ^ (Multiplicative.toAdd a).2
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, pow_add]; ring

def weightEval (ci ci' : K) : AddMonoidAlgebra K (ℕ × ℕ) →ₐ[K] K := AddMonoidAlgebra.lift K K (ℕ × ℕ) (weightChar ci ci')

lemma weightEval_single (ci ci' : K) (ν : ℕ × ℕ) (x : K) :
    weightEval ci ci' (AddMonoidAlgebra.single ν x) = x * (ci ^ ν.1 * ci' ^ ν.2) := by
  rw [weightEval, AddMonoidAlgebra.lift_single, smul_eq_mul]
  rfl

lemma weightEval_mem (Q : BigradedData A K) (X : Subalgebra A K) (ci ci' : K)
    (hgen : ∀ ν x, x ∈ Q.piece ν → x * (ci ^ ν.1 * ci' ^ ν.2) ∈ X) {s : AddMonoidAlgebra K (ℕ × ℕ)} (hs : s ∈ Q.bigradedAlgebra) :
    weightEval ci ci' s ∈ X := by
  have hle : Q.bigradedAlgebra ≤ X.comap ((weightEval ci ci').restrictScalars A) := by
    refine Algebra.adjoin_le ?_
    rintro f ⟨ν, x, hx, rfl⟩
    show weightEval ci ci' (bigradedMonomial ν x) ∈ X
    rw [bigradedMonomial, weightEval_single]
    exact hgen ν x hx
  exact hle hs

def evalRees (Q : BigradedData A K) (X : Subalgebra A K) (ci ci' : K)
    (hgen : ∀ ν x, x ∈ Q.piece ν → x * (ci ^ ν.1 * ci' ^ ν.2) ∈ X) : Q.bigradedAlgebra →+* X :=
  RingHom.codRestrict ((weightEval ci ci').toRingHom.comp Q.bigradedAlgebra.val.toRingHom) X (fun s => weightEval_mem Q X ci ci' hgen s.2)

lemma evalRees_el (Q : BigradedData A K) (X : Subalgebra A K) (ci ci' : K)
    (hgen : ∀ ν x, x ∈ Q.piece ν → x * (ci ^ ν.1 * ci' ^ ν.2) ∈ X) {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) :
    evalRees Q X ci ci' hgen (Q.generator hx) = ⟨x * (ci ^ ν.1 * ci' ^ ν.2), hgen ν x hx⟩ := by
  apply Subtype.ext
  exact weightEval_single ci ci' ν x

variable {κ : Type u} [Field κ]

def mkPoint (Q : BigradedData A K) (X : Subalgebra A K) (ci ci' : K)
    (hgen : ∀ ν x, x ∈ Q.piece ν → x * (ci ^ ν.1 * ci' ^ ν.2) ∈ X) (η : X →+* HahnRing κ) {C C' : K}
    (hC : C ∈ Q.piece (0 + 1, 0)) (hC' : C' ∈ Q.piece (0, 0 + 1))
    (hu : IsUnit (η (evalRees Q X ci ci' hgen (Q.generator hC)) * η (evalRees Q X ci ci' hgen (Q.generator hC')))) : Q.FibrePoint (HahnRing κ) :=
  ⟨η.comp (evalRees Q X ci ci' hgen), 0, 0, C, C', hC, hC', hu⟩

section

variable (Q : BigradedData A K) (X : Subalgebra A K) (ci ci' : K)
  (hgen : ∀ ν x, x ∈ Q.piece ν → x * (ci ^ ν.1 * ci' ^ ν.2) ∈ X) (η : X →+* HahnRing κ) {C C' : K}
  (hC : C ∈ Q.piece (0 + 1, 0)) (hC' : C' ∈ Q.piece (0, 0 + 1))
  (hu : IsUnit (η (evalRees Q X ci ci' hgen (Q.generator hC)) * η (evalRees Q X ci ci' hgen (Q.generator hC'))))

lemma mkPoint_el {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) :
    (mkPoint Q X ci ci' hgen η hC hC' hu).eval (Q.generator hx) = η ⟨x * (ci ^ ν.1 * ci' ^ ν.2), hgen ν x hx⟩ := by
  show η (evalRees Q X ci ci' hgen (Q.generator hx)) = _
  rw [evalRees_el]

lemma mkPoint_isParameter (h' : C' * ci' = 1) (hT : C' * ci ∈ X) :
    (mkPoint Q X ci ci' hgen η hC hC' hu).HasParameter (η ⟨C' * ci, hT⟩) := by
  intro n n' m h
  rw [mkPoint_el, mkPoint_el, ← map_mul]
  congr 1
  apply Subtype.ext
  simp only [MulMemClass.coe_mul]
  linear_combination (-(m * ci ^ (n + 1) * ci' ^ n')) * h'

lemma mkPoint_algebraMap_field {k : Type u} [Field k] [Algebra k A] [Algebra k κ]
    (hk : ∀ a : k, η ⟨algebraMap A K (algebraMap k A a), X.algebraMap_mem _⟩ = algebraMap k (HahnRing κ) a) :
    ∀ a : k, (mkPoint Q X ci ci' hgen η hC hC' hu).eval (algebraMap A Q.bigradedAlgebra (algebraMap k A a)) = algebraMap k (HahnRing κ) a := by
  intro a
  show η (evalRees Q X ci ci' hgen (algebraMap A Q.bigradedAlgebra (algebraMap k A a))) = _
  rw [← hk a]
  congr 1
  apply Subtype.ext
  show weightEval ci ci' (algebraMap A (AddMonoidAlgebra K (ℕ × ℕ)) (algebraMap k A a)) = algebraMap A K (algebraMap k A a)
  rw [IsScalarTower.algebraMap_apply A K (AddMonoidAlgebra K (ℕ × ℕ)), AlgHom.commutes]
  rfl

lemma mkPoint_eval_of_mul : ∀ (f : X) (ν : ℕ × ℕ) (xa xb : K) (ha : xa ∈ Q.piece ν) (hb : xb ∈ Q.piece ν), (f : K) * xb = xa →
    (mkPoint Q X ci ci' hgen η hC hC' hu).eval (Q.generator hb) ≠ 0 →
    (mkPoint Q X ci ci' hgen η hC hC' hu).eval (Q.generator ha) = η f * (mkPoint Q X ci ci' hgen η hC hC' hu).eval (Q.generator hb) := by
  intro f ν xa xb ha hb hf _
  rw [mkPoint_el, mkPoint_el, ← map_mul]
  congr 1
  apply Subtype.ext
  simp only [MulMemClass.coe_mul]
  rw [← hf, mul_assoc]

end

lemma isUnit_evalRees (Q : BigradedData A K) (X : Subalgebra A K) (ci ci' : K)
    (hgen : ∀ ν x, x ∈ Q.piece ν → x * (ci ^ ν.1 * ci' ^ ν.2) ∈ X) (η : X →+* HahnRing κ) {C C' : K}
    (hC : C ∈ Q.piece (0 + 1, 0)) (hC' : C' ∈ Q.piece (0, 0 + 1)) (h : C * ci = 1) (h' : C' * ci' = 1) :
    IsUnit (η (evalRees Q X ci ci' hgen (Q.generator hC)) * η (evalRees Q X ci ci' hgen (Q.generator hC'))) := by
  have e1 : evalRees Q X ci ci' hgen (Q.generator hC) = ⟨C * ci, by simpa using hgen _ C hC⟩ := by
    rw [evalRees_el]
    apply Subtype.ext
    simp
  have e2 : evalRees Q X ci ci' hgen (Q.generator hC') = ⟨C' * ci', by simpa using hgen _ C' hC'⟩ := by
    rw [evalRees_el]
    apply Subtype.ext
    simp
  have e3 : (⟨C * ci, by simpa using hgen _ C hC⟩ : X) * ⟨C' * ci', by simpa using hgen _ C' hC'⟩ = 1 := by
    apply Subtype.ext
    simp [h, h']
  rw [e1, e2, ← map_mul, e3, map_one]
  exact isUnit_one

end

end Desingularization.FunctorialResolution.PointLifting
