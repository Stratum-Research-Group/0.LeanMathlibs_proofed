import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.Adjoin.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RetractingPlaces
universe u

section
variable {K K' K'' : Type u} [Field K] [Field K'] [Field K'']

structure RetractingPlace (f : K →+* K') where
  O : Set K'
  E : K' → K
  add_mem : ∀ {x y}, x ∈ O → y ∈ O → x + y ∈ O
  neg_mem : ∀ {x}, x ∈ O → -x ∈ O
  mul_mem : ∀ {x y}, x ∈ O → y ∈ O → x * y ∈ O
  f_mem : ∀ x, f x ∈ O
  E_add : ∀ {x y}, x ∈ O → y ∈ O → E (x + y) = E x + E y
  E_mul : ∀ {x y}, x ∈ O → y ∈ O → E (x * y) = E x * E y
  E_f : ∀ x, E (f x) = x
  inv_mem : ∀ {x}, x ∈ O → E x ≠ 0 → x⁻¹ ∈ O

namespace RetractingPlace
variable {f : K →+* K'} (P : RetractingPlace f)

theorem residueMap_zero : P.E 0 = 0 := by simpa using P.E_f 0
theorem residueMap_one : P.E 1 = 1 := by simpa using P.E_f 1

theorem ne_zero_of_residueMap_ne_zero {x : K'} (h : P.E x ≠ 0) : x ≠ 0 := fun h0 => h (by rw [h0, P.residueMap_zero])

theorem residueMap_inv {x : K'} (hx : x ∈ P.O) (h : P.E x ≠ 0) : P.E x⁻¹ = (P.E x)⁻¹ := by
  have h1 := P.E_mul hx (P.inv_mem hx h)
  rw [mul_inv_cancel₀ (P.ne_zero_of_residueMap_ne_zero h), P.residueMap_one] at h1
  exact (eq_inv_of_mul_eq_one_right h1.symm)

def comp {g : K' →+* K''} (P₁ : RetractingPlace f) (P₂ : RetractingPlace g) : RetractingPlace (g.comp f) where
  O := {x | x ∈ P₂.O ∧ P₂.E x ∈ P₁.O}
  E := fun x => P₁.E (P₂.E x)
  add_mem := fun hx hy => ⟨P₂.add_mem hx.1 hy.1, by rw [P₂.E_add hx.1 hy.1]; exact P₁.add_mem hx.2 hy.2⟩
  neg_mem := fun {x} hx => ⟨P₂.neg_mem hx.1, by
    have h := P₂.E_add hx.1 (P₂.neg_mem hx.1)
    rw [add_neg_cancel, P₂.residueMap_zero] at h
    rw [eq_neg_of_add_eq_zero_right h.symm]; exact P₁.neg_mem hx.2⟩
  mul_mem := fun hx hy => ⟨P₂.mul_mem hx.1 hy.1, by rw [P₂.E_mul hx.1 hy.1]; exact P₁.mul_mem hx.2 hy.2⟩
  f_mem := fun x => ⟨P₂.f_mem (f x), by simp only [RingHom.comp_apply]; rw [P₂.E_f]; exact P₁.f_mem x⟩
  E_add := fun hx hy => by rw [P₂.E_add hx.1 hy.1, P₁.E_add hx.2 hy.2]
  E_mul := fun hx hy => by rw [P₂.E_mul hx.1 hy.1, P₁.E_mul hx.2 hy.2]
  E_f := fun x => by simp only [RingHom.comp_apply]; rw [P₂.E_f, P₁.E_f]
  inv_mem := fun {x} hx h => by
    have h2 : P₂.E x ≠ 0 := fun h0 => h (by show P₁.E (P₂.E x) = 0; rw [h0, P₁.residueMap_zero])
    refine ⟨P₂.inv_mem hx.1 h2, ?_⟩
    rw [P₂.residueMap_inv hx.1 h2]; exact P₁.inv_mem hx.2 h

def MapsTo (S : Set K') (T : Set K) : Prop := ∀ x ∈ S, x ∈ P.O ∧ P.E x ∈ T

theorem mapsTo_mono {S S' : Set K'} {T T' : Set K} (h : P.MapsTo S T) (hS : S' ⊆ S) (hT : T ⊆ T') : P.MapsTo S' T' :=
  fun x hx => ⟨(h x (hS hx)).1, hT (h x (hS hx)).2⟩

theorem mapsTo_comp {g : K' →+* K''} {P₁ : RetractingPlace f} {P₂ : RetractingPlace g} {S : Set K''} {T : Set K'} {U : Set K}
    (h₂ : P₂.MapsTo S T) (h₁ : P₁.MapsTo T U) : (P₁.comp P₂).MapsTo S U :=
  fun x hx => ⟨⟨(h₂ x hx).1, (h₁ _ (h₂ x hx).2).1⟩, (h₁ _ (h₂ x hx).2).2⟩

end RetractingPlace
end

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Field K'] [Algebra Λ K] [Algebra Λ K'] {f : K →+* K'}

theorem RetractingPlace.mapsTo_adjoin (P : RetractingPlace f) (hf : ∀ c : Λ, f (algebraMap Λ K c) = algebraMap Λ K' c) {S : Set K'}
    {T : Subalgebra Λ K} (h : P.MapsTo S T) : P.MapsTo (Algebra.adjoin Λ S) T := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap c => rw [← hf c]; exact ⟨P.f_mem _, by rw [P.E_f]; exact T.algebraMap_mem c⟩
  | add x y _ _ ha hb => exact ⟨P.add_mem ha.1 hb.1, by rw [P.E_add ha.1 hb.1]; exact T.add_mem ha.2 hb.2⟩
  | mul x y _ _ ha hb => exact ⟨P.mul_mem ha.1 hb.1, by rw [P.E_mul ha.1 hb.1]; exact T.mul_mem ha.2 hb.2⟩

theorem RetractingPlace.mapsTo_adjoin_inv (P : RetractingPlace f) (hf : ∀ c : Λ, f (algebraMap Λ K c) = algebraMap Λ K' c) {S : Subalgebra Λ K'}
    {T : Subalgebra Λ K} (h : P.MapsTo S T) {g : K'} (hg : g ∈ S) (hg0 : P.E g ≠ 0) (hgi : (P.E g)⁻¹ ∈ T) :
    P.MapsTo (Algebra.adjoin Λ ((S : Set K') ∪ {g⁻¹})) T := by
  refine P.mapsTo_adjoin hf ?_
  rintro x (hx | hx)
  · exact h x hx
  · rw [Set.mem_singleton_iff.1 hx]
    exact ⟨P.inv_mem (h g hg).1 hg0, by rw [P.residueMap_inv (h g hg).1 hg0]; exact hgi⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RetractingPlaces
