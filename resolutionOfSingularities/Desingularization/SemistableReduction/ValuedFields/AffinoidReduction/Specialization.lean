import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.GluingData
universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.PullbackAmalgamation

section
variable {E' E N S : Type u} [NormedField E'] [NormedField E] [NormedField N] [NormedField S]
  {d : ℕ}

def span (f₁ : N →+* S) (f₂ : E →+* S) (b : Fin d → E) : Set S :=
  {x | ∃ c : Fin d → N, x = ∑ i, f₁ (c i) * f₂ (b i)}

variable {σ : E' →+* E} {f : E' →+* N} {f₁ : N →+* S} {f₂ : E →+* S} {b : Fin d → E}

theorem specialization_zero : (0 : S) ∈ span f₁ f₂ b := ⟨0, by simp⟩

theorem specialization_add {x y : S} (hx : x ∈ span f₁ f₂ b) (hy : y ∈ span f₁ f₂ b) : x + y ∈ span f₁ f₂ b := by
  obtain ⟨c, rfl⟩ := hx
  obtain ⟨c', rfl⟩ := hy
  exact ⟨c + c', by simp [add_mul, Finset.sum_add_distrib]⟩

theorem specialization_neg {x : S} (hx : x ∈ span f₁ f₂ b) : -x ∈ span f₁ f₂ b := by
  obtain ⟨c, rfl⟩ := hx
  exact ⟨-c, by simp [neg_mul, Finset.sum_neg_distrib]⟩

theorem specialization_smul (n : N) {x : S} (hx : x ∈ span f₁ f₂ b) : f₁ n * x ∈ span f₁ f₂ b := by
  obtain ⟨c, rfl⟩ := hx
  exact ⟨fun i => n * c i, by simp [Finset.mul_sum, mul_assoc]⟩

theorem specialization_sum {ι : Type} (s : Finset ι) (g : ι → S) (h : ∀ i ∈ s, g i ∈ span f₁ f₂ b) :
    ∑ i ∈ s, g i ∈ span f₁ f₂ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (specialization_zero (f₁ := f₁) (f₂ := f₂) (b := b))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact specialization_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem specialization_embedding (hc : ∀ x, f₁ (f x) = f₂ (σ x)) (hspan : ∀ x, ∃ c : Fin d → E', x = ∑ i, σ (c i) * b i)
    (x : E) : f₂ x ∈ span f₁ f₂ b := by
  obtain ⟨c, rfl⟩ := hspan x
  exact ⟨fun i => f (c i), by simp [map_sum, map_mul, hc]⟩

theorem specialization_one (hc : ∀ x, f₁ (f x) = f₂ (σ x))
    (hspan : ∀ x, ∃ c : Fin d → E', x = ∑ i, σ (c i) * b i) : (1 : S) ∈ span f₁ f₂ b := by
  simpa using specialization_embedding hc hspan 1

theorem specialization_mul (hc : ∀ x, f₁ (f x) = f₂ (σ x)) (hspan : ∀ x, ∃ c : Fin d → E', x = ∑ i, σ (c i) * b i)
    {x y : S} (hx : x ∈ span f₁ f₂ b) (hy : y ∈ span f₁ f₂ b) : x * y ∈ span f₁ f₂ b := by
  obtain ⟨c, rfl⟩ := hx
  obtain ⟨c', rfl⟩ := hy
  rw [Finset.sum_mul]
  refine specialization_sum _ _ fun i _ => ?_
  rw [mul_assoc, Finset.mul_sum]
  refine specialization_smul _ (specialization_sum _ _ fun j _ => ?_)
  rw [mul_left_comm, ← map_mul]
  exact specialization_smul _ (specialization_embedding hc hspan _)

theorem specialization_inv (hc : ∀ x, f₁ (f x) = f₂ (σ x)) (hspan : ∀ x, ∃ c : Fin d → E', x = ∑ i, σ (c i) * b i)
    {x : S} (hx : x ∈ span f₁ f₂ b) : x⁻¹ ∈ span f₁ f₂ b := by
  let _ : Algebra N S := f₁.toAlgebra
  let A : Submodule N S := Submodule.span N (Set.range fun i => f₂ (b i))
  have hA : ∀ y, y ∈ A ↔ y ∈ span f₁ f₂ b := by
    intro y
    rw [Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c, by simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra]⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c, by simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra]⟩
  let B : Subalgebra N S := A.toSubalgebra ((hA 1).2 (specialization_one hc hspan))
    (fun x y hx hy => (hA _).2 (specialization_mul hc hspan ((hA x).1 hx) ((hA y).1 hy)))
  have hfg : (Subalgebra.toSubmodule B).FG := by
    have : Subalgebra.toSubmodule B = A := rfl
    rw [this]
    exact Submodule.fg_span (Set.finite_range _)
  have hxB : x ∈ B := (hA x).2 hx
  have hint : IsIntegral N x := IsIntegral.of_mem_of_fg B hfg x hxB
  have := B.inv_mem_of_algebraic (x := ⟨x, hxB⟩) hint.isAlgebraic
  exact (hA _).1 this

def graphMap (hc : ∀ x, f₁ (f x) = f₂ (σ x)) (hspan : ∀ x, ∃ c : Fin d → E', x = ∑ i, σ (c i) * b i) :
    Subfield S where
  carrier := span f₁ f₂ b
  zero_mem' := specialization_zero
  add_mem' := specialization_add
  neg_mem' := specialization_neg
  one_mem' := specialization_one hc hspan
  mul_mem' := specialization_mul hc hspan
  inv_mem' := fun _ hx => specialization_inv hc hspan hx

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.PullbackAmalgamation
