import Foliation.Curves.GlobalStep.KummerStepLemmas

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (L : Type u) [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

theorem exists_monic_iff_isIntegral (S : Subalgebra k K) (x : L) :
    (∃ p : Polynomial K, p.Monic ∧ (∀ j, p.coeff j ∈ S) ∧ p.eval₂ (algebraMap K L) x = 0) ↔ IsIntegral S x := by
  constructor
  · rintro ⟨q, hq, hc, hx⟩
    have hl : q ∈ Polynomial.lifts (S.val : S →+* K) := by
      rw [Polynomial.lifts_iff_coeff_lifts]; intro j; exact ⟨⟨_, hc j⟩, rfl⟩
    obtain ⟨p, hpm, -, hpmon⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hq
    refine ⟨p, hpmon, ?_⟩
    rw [← hpm, Polynomial.eval₂_map] at hx; exact hx
  · rintro ⟨p, hp, hx⟩
    refine ⟨p.map (S.val : S →+* K), hp.map _, fun j => by rw [Polynomial.coeff_map]; exact (p.coeff j).2, ?_⟩
    rw [Polynomial.eval₂_map]; exact hx

variable {L}

theorem isIntegral_of_le_subalgebra' {S S' : Subalgebra k K} (h : S ≤ S') {x : L} (hx : IsIntegral S x) :
    IsIntegral S' x := by
  rw [← exists_monic_iff_isIntegral] at hx ⊢
  obtain ⟨p, hp, hc, hx⟩ := hx
  exact ⟨p, hp, fun j => h (hc j), hx⟩

theorem isIntegral_algebraMap_of_mem' {S : Subalgebra k K} {x : K} (hx : x ∈ S) : IsIntegral S (algebraMap K L x) := by
  exact isIntegral_algebraMap (R := S) (x := (⟨x, hx⟩ : S))

variable (L) in

noncomputable def normalizationIn (A : Subalgebra k K) : Subalgebra k L := (integralClosure A L).restrictScalars k

theorem mem_normalizationIn {A : Subalgebra k K} {x : L} : x ∈ normalizationIn L A ↔ IsIntegral A x := by
  rw [normalizationIn, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]

theorem exists_isUnitIn_mul_isIntegral [Desingularization.PerfectBaseField k] {A y : Subalgebra k K} (hy : y ∈ spec A) {x : L} (hx : IsIntegral y x) :
    ∃ s ∈ A, IsUnitIn y s ∧ IsIntegral A (algebraMap K L s * x) := by
  classical
  have hloc := ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hy).2
  obtain ⟨p, hp, hpx⟩ := hx
  set d := p.natDegree
  have hc : ∀ j, ∃ a ∈ A, ∃ b ∈ A, IsUnitIn y b ∧ ((p.coeff j : y) : K) = a / b := fun j => hloc.2 _ (p.coeff j).2
  choose a ha b hb hbu hab using hc
  set s : K := ∏ j ∈ Finset.range (d + 1), b j with hs
  have hsA : s ∈ A := A.prod_mem fun j _ => hb j
  have hsU : IsUnitIn y s := by
    refine ⟨y.prod_mem fun j _ => (hbu j).1, Finset.prod_ne_zero_iff.2 fun j _ => (hbu j).2.1, ?_⟩
    rw [← Finset.prod_inv_distrib]; exact y.prod_mem fun j _ => (hbu j).2.2
  have hsy : s ∈ y := hsU.1
  have hcs : ∀ j, ((p.coeff j : y) : K) * s ∈ A := by
    intro j
    by_cases hj : j ≤ d
    · have hjm : j ∈ Finset.range (d + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hj)
      rw [hs, ← Finset.mul_prod_erase _ _ hjm, hab j, ← mul_assoc, div_mul_cancel₀ _ (hbu j).2.1]
      exact A.mul_mem (ha j) (A.prod_mem fun i hi => hb i)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  set q := p.scaleRoots ⟨s, hsy⟩ with hq
  refine ⟨s, hsA, hsU, ?_⟩
  rw [← exists_monic_iff_isIntegral]
  refine ⟨q.map (y.val : y →+* K), (Polynomial.monic_scaleRoots_iff _).2 hp |>.map _, fun j => ?_, ?_⟩
  · rw [Polynomial.coeff_map, hq, Polynomial.coeff_scaleRoots]
    show ((p.coeff j : y) : K) * s ^ (d - j) ∈ A
    rcases lt_trichotomy j d with hj | hj | hj
    · obtain ⟨e, he⟩ : ∃ e, d - j = e + 1 := ⟨d - j - 1, by omega⟩
      rw [he, pow_succ', ← mul_assoc]
      exact A.mul_mem (hcs j) (A.pow_mem hsA e)
    · subst hj
      have h1 : p.coeff p.natDegree = 1 := hp
      rw [h1, Nat.sub_self, pow_zero, mul_one]; exact A.one_mem
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj]; simp
  · rw [Polynomial.eval₂_map]
    have := Polynomial.scaleRoots_eval₂_mul (algebraMap y L) x ⟨s, hsy⟩ (p := p)
    rw [hpx, mul_zero] at this
    rw [← hq] at this
    have e1 : (algebraMap K L).comp (y.val : y →+* K) = algebraMap y L := rfl
    rw [e1]
    exact this

def subalgebraRingHom (S : Subalgebra k K) (T : Subalgebra k L) (h : ∀ x ∈ S, algebraMap K L x ∈ T) : S →+* T :=
  ((algebraMap K L).comp S.val.toRingHom).codRestrict T (fun x => h x.1 x.2)

@[simp] theorem subalgebraRingHom_coe {S : Subalgebra k K} {T : Subalgebra k L} (h : ∀ x ∈ S, algebraMap K L x ∈ T) (x : S) :
    ((subalgebraRingHom S T h x : T) : L) = algebraMap K L x := rfl

theorem subalgebraRingHom_isIntegral {S : Subalgebra k K} {T : Subalgebra k L} (h : ∀ x ∈ S, algebraMap K L x ∈ T)
    (hT : ∀ x ∈ T, IsIntegral S x) : (subalgebraRingHom S T h).IsIntegral := by
  intro t
  obtain ⟨p, hp, hx⟩ := hT t t.2
  refine ⟨p, hp, Subtype.ext ?_⟩
  have e := Polynomial.hom_eval₂ p (subalgebraRingHom S T h) T.val.toRingHom t
  rw [show T.val.toRingHom.comp (subalgebraRingHom S T h) = algebraMap S L from rfl] at e
  simp only [ZeroMemClass.coe_zero]
  rw [show ((Polynomial.eval₂ (subalgebraRingHom S T h) t p : T) : L) = T.val.toRingHom (Polynomial.eval₂ (subalgebraRingHom S T h) t p)
    from rfl, e]
  exact hx

end

end Foliation.Curves.GlobalStep
