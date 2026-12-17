import Desingularization.SemistableReduction.InitialFrames.AmalgamData
universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.AmalgamatedPBasis

section
variable {E' E N S : Type u} [NormedField E'] [NormedField E] [NormedField N] [NormedField S]
  {d : ℕ}

def spanSet (f₁ : N →+* S) (f₂ : E →+* S) (b : Fin d → E) : Set S :=
  {x | ∃ c : Fin d → N, x = ∑ i, f₁ (c i) * f₂ (b i)}

variable {σ : E' →+* E} {f : E' →+* N} {f₁ : N →+* S} {f₂ : E →+* S} {b : Fin d → E}

theorem zero_mem_spanSet : (0 : S) ∈ spanSet f₁ f₂ b := ⟨0, by simp⟩

theorem add_mem_spanSet {x y : S} (hx : x ∈ spanSet f₁ f₂ b) (hy : y ∈ spanSet f₁ f₂ b) : x + y ∈ spanSet f₁ f₂ b := by
  obtain ⟨c, rfl⟩ := hx
  obtain ⟨c', rfl⟩ := hy
  exact ⟨c + c', by simp [add_mul, Finset.sum_add_distrib]⟩

theorem neg_mem_spanSet {x : S} (hx : x ∈ spanSet f₁ f₂ b) : -x ∈ spanSet f₁ f₂ b := by
  obtain ⟨c, rfl⟩ := hx
  exact ⟨-c, by simp [neg_mul, Finset.sum_neg_distrib]⟩

theorem map_mul_mem_spanSet (n : N) {x : S} (hx : x ∈ spanSet f₁ f₂ b) : f₁ n * x ∈ spanSet f₁ f₂ b := by
  obtain ⟨c, rfl⟩ := hx
  exact ⟨fun i => n * c i, by simp [Finset.mul_sum, mul_assoc]⟩

theorem sum_mem_spanSet {ι : Type} (s : Finset ι) (g : ι → S) (h : ∀ i ∈ s, g i ∈ spanSet f₁ f₂ b) :
    ∑ i ∈ s, g i ∈ spanSet f₁ f₂ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero_mem_spanSet (f₁ := f₁) (f₂ := f₂) (b := b))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_mem_spanSet (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem map_mem_spanSet (hc : ∀ x, f₁ (f x) = f₂ (σ x)) (hspan : ∀ x, ∃ c : Fin d → E', x = ∑ i, σ (c i) * b i)
    (x : E) : f₂ x ∈ spanSet f₁ f₂ b := by
  obtain ⟨c, rfl⟩ := hspan x
  exact ⟨fun i => f (c i), by simp [map_sum, map_mul, hc]⟩

theorem one_mem_spanSet (hc : ∀ x, f₁ (f x) = f₂ (σ x))
    (hspan : ∀ x, ∃ c : Fin d → E', x = ∑ i, σ (c i) * b i) : (1 : S) ∈ spanSet f₁ f₂ b := by
  simpa using map_mem_spanSet hc hspan 1

theorem mul_mem_spanSet (hc : ∀ x, f₁ (f x) = f₂ (σ x)) (hspan : ∀ x, ∃ c : Fin d → E', x = ∑ i, σ (c i) * b i)
    {x y : S} (hx : x ∈ spanSet f₁ f₂ b) (hy : y ∈ spanSet f₁ f₂ b) : x * y ∈ spanSet f₁ f₂ b := by
  obtain ⟨c, rfl⟩ := hx
  obtain ⟨c', rfl⟩ := hy
  rw [Finset.sum_mul]
  refine sum_mem_spanSet _ _ fun i _ => ?_
  rw [mul_assoc, Finset.mul_sum]
  refine map_mul_mem_spanSet _ (sum_mem_spanSet _ _ fun j _ => ?_)
  rw [mul_left_comm, ← map_mul]
  exact map_mul_mem_spanSet _ (map_mem_spanSet hc hspan _)

theorem inv_mem_spanSet (hc : ∀ x, f₁ (f x) = f₂ (σ x)) (hspan : ∀ x, ∃ c : Fin d → E', x = ∑ i, σ (c i) * b i)
    {x : S} (hx : x ∈ spanSet f₁ f₂ b) : x⁻¹ ∈ spanSet f₁ f₂ b := by
  let _ : Algebra N S := f₁.toAlgebra
  let A : Submodule N S := Submodule.span N (Set.range fun i => f₂ (b i))
  have hA : ∀ y, y ∈ A ↔ y ∈ spanSet f₁ f₂ b := by
    intro y
    rw [Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c, by simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra]⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c, by simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra]⟩
  let B : Subalgebra N S := A.toSubalgebra ((hA 1).2 (one_mem_spanSet hc hspan))
    (fun x y hx hy => (hA _).2 (mul_mem_spanSet hc hspan ((hA x).1 hx) ((hA y).1 hy)))
  have hfg : (Subalgebra.toSubmodule B).FG := by
    have hBA : Subalgebra.toSubmodule B = A := rfl
    rw [hBA]
    exact Submodule.fg_span (Set.finite_range _)
  have hxB : x ∈ B := (hA x).2 hx
  have hint : IsIntegral N x := IsIntegral.of_mem_of_fg B hfg x hxB
  have hinv := B.inv_mem_of_algebraic (x := ⟨x, hxB⟩) hint.isAlgebraic
  exact (hA _).1 hinv

def spanSubfield (hc : ∀ x, f₁ (f x) = f₂ (σ x)) (hspan : ∀ x, ∃ c : Fin d → E', x = ∑ i, σ (c i) * b i) :
    Subfield S where
  carrier := spanSet f₁ f₂ b
  zero_mem' := zero_mem_spanSet
  add_mem' := add_mem_spanSet
  neg_mem' := neg_mem_spanSet
  one_mem' := one_mem_spanSet hc hspan
  mul_mem' := mul_mem_spanSet hc hspan
  inv_mem' := fun _ hx => inv_mem_spanSet hc hspan hx

end
end Desingularization.SemistableReduction.AffinoidFrames.AmalgamatedPBasis
