import Desingularization.LogResolution.FFiniteResolution.FrobeniusFinite.PrimeSubfield
namespace Desingularization.LogResolution.FFiniteRings.PDegree

variable {k : Type*} [Field k]

theorem ringHom_bot_ext {B : Type*} [CommRing B] (f g : (⊥ : Subfield k) →+* B) : f = g := by
  refine RingHom.ext fun ⟨x, hx⟩ => ?_
  have hx' : x ∈ Subfield.closure (∅ : Set k) := by rwa [Subfield.closure_empty]
  have key : ∀ y (_ : y ∈ Subfield.closure (∅ : Set k)), ∀ h : y ∈ (⊥ : Subfield k),
      f ⟨y, h⟩ = g ⟨y, h⟩ := by
    intro y hy
    have hm : ∀ {z : k}, z ∈ Subfield.closure (∅ : Set k) → z ∈ (⊥ : Subfield k) := fun h => by
      rwa [Subfield.closure_empty] at h
    induction hy using Subfield.closure_induction with
    | mem x hx => exact absurd hx (Set.notMem_empty x)
    | one => intro h; exact (map_one f).trans (map_one g).symm
    | add a b ha hb iha ihb =>
      intro h
      have e : (⟨a + b, h⟩ : (⊥ : Subfield k)) = ⟨a, hm ha⟩ + ⟨b, hm hb⟩ := rfl
      rw [e, map_add, map_add, iha, ihb]
    | neg a ha iha =>
      intro h
      have e : (⟨-a, h⟩ : (⊥ : Subfield k)) = -⟨a, hm ha⟩ := rfl
      rw [e, map_neg, map_neg, iha]
    | inv a ha iha =>
      intro h
      have e : (⟨a⁻¹, h⟩ : (⊥ : Subfield k)) = (⟨a, hm ha⟩ : (⊥ : Subfield k))⁻¹ := rfl
      rw [e]
      by_cases h0 : (⟨a, hm ha⟩ : (⊥ : Subfield k)) = 0
      · rw [h0, inv_zero, map_zero, map_zero]
      · have h1 : f ⟨a, hm ha⟩ * f (⟨a, hm ha⟩ : (⊥ : Subfield k))⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ h0, map_one]
        have h2 : g ⟨a, hm ha⟩ * g (⟨a, hm ha⟩ : (⊥ : Subfield k))⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ h0, map_one]
        rw [← iha] at h2
        exact left_inv_eq_right_inv (by rw [mul_comm]; exact h1) h2
    | mul a b ha hb iha ihb =>
      intro h
      have e : (⟨a * b, h⟩ : (⊥ : Subfield k)) = ⟨a, hm ha⟩ * ⟨b, hm hb⟩ := rfl
      rw [e, map_mul, map_mul, iha, ihb]
  exact key x hx' hx

theorem map_algebraMap_bot {A B : Type*} [CommRing A] [CommRing B] [Algebra (⊥ : Subfield k) A]
    [Algebra (⊥ : Subfield k) B]
    (f : A →+* B) (r : (⊥ : Subfield k)) : f (algebraMap _ A r) = algebraMap _ B r :=
  RingHom.congr_fun (ringHom_bot_ext (f.comp (algebraMap _ A)) (algebraMap _ B)) r

def algHomBotOfRingHom {A B : Type*} [CommRing A] [CommRing B] [Algebra (⊥ : Subfield k) A]
    [Algebra (⊥ : Subfield k) B]
    (f : A →+* B) : A →ₐ[(⊥ : Subfield k)] B := { f with commutes' := map_algebraMap_bot f }

@[simp] theorem algHomBotOfRingHom_apply {A B : Type*} [CommRing A] [CommRing B] [Algebra (⊥ : Subfield k) A]
    [Algebra (⊥ : Subfield k) B] (f : A →+* B) (x : A) : (algHomBotOfRingHom (k := k) f) x = f x := rfl

end Desingularization.LogResolution.FFiniteRings.PDegree
