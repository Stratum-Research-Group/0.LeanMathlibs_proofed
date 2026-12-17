import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.PrincipalSpanComapBase
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorModelIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.CubeDomination
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem span_le_one_of_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ (R : Set K)) :
    Submodule.span R S ≤ (1 : Submodule R K) := by
  refine Submodule.span_le.2 (fun x hx => ?_)
  rw [SetLike.mem_coe, Submodule.mem_one]
  exact ⟨⟨x, h hx⟩, rfl⟩

theorem pow_le_one_of_le_one {R : Subalgebra k K} {P : Submodule R K} (h : P ≤ 1) (n : ℕ) : P ^ n ≤ 1 := by
  induction n with
  | zero => rw [pow_zero]
  | succ n ih => rw [pow_succ]; exact (mul_le_mul' ih h).trans (by rw [mul_one])

theorem mem_of_mem_of_le_one {R : Subalgebra k K} {P : Submodule R K} (h : P ≤ 1) {x : K} (hx : x ∈ P) : x ∈ R := by
  obtain ⟨y, rfl⟩ := Submodule.mem_one.1 (h hx)
  exact y.2

theorem idealPow_subset {R : Subalgebra k K} {I : IdealSheaf k K} (h : I R ⊆ (R : Set K)) (n : ℕ) :
    idealPow I n R ⊆ (R : Set K) := fun x hx => mem_of_mem_of_le_one (pow_le_one_of_le_one (span_le_one_of_subset h) n) hx

theorem pullback_mono {X : PointSpace k K} {J₁ J₂ : IdealSheaf k K} (h : ∀ R₀ ∈ X, J₁ R₀ ⊆ J₂ R₀) (R : Subalgebra k K) :
    pullback X J₁ R ⊆ pullback X J₂ R := by
  refine spanIn_mono ?_
  rintro f ⟨R₀, hR₀, hd, hf⟩
  exact ⟨R₀, hR₀, hd, h R₀ hR₀ hf⟩

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {a b : K} (ha : a ∈ R) (hb : b ∈ spanIn R S) :
    a * b ∈ spanIn R S :=
  Submodule.smul_mem (Submodule.span R S) (⟨a, ha⟩ : R) hb
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def torsorNumeratorIdeal {j : ℕ} (F : EquivariantBoundaryVariety k K j) (Nn Dd : IdealSheaf k K) (n : ℕ) : IdealSheaf k K := idealAdd Nn (idealMul (idealPow F.π n) Dd)

def torsorDenominatorIdeal (Nn Dd : IdealSheaf k K) : IdealSheaf k K := idealAdd Nn Dd

variable {j : ℕ} {F : EquivariantBoundaryVariety k K j} {Nn Dd : IdealSheaf k K}

theorem torsorNumeratorIdeal_subset_torsorDenominatorIdeal (hπ : ∀ R ∈ F.X, F.π R ⊆ (R : Set K)) (n : ℕ) : ∀ R₀ ∈ F.X, torsorNumeratorIdeal F Nn Dd n R₀ ⊆ torsorDenominatorIdeal Nn Dd R₀ := by
  intro R₀ hR₀
  refine spanIn_subset_of_subset_spanIn (Set.union_subset (fun x hx => subset_spanIn (Or.inl hx)) ?_)
  refine spanIn_subset_of_subset_spanIn ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact mul_mem_spanIn (idealPow_subset (hπ R₀ hR₀) n ha) (subset_spanIn (Or.inr hb))

theorem idealMul_idealPow_subset_torsorNumeratorIdeal (hπ : ∀ R ∈ F.X, F.π R ⊆ (R : Set K)) (n : ℕ) :
    ∀ R₀ ∈ F.X, idealMul (idealPow F.π n) (torsorDenominatorIdeal Nn Dd) R₀ ⊆ torsorNumeratorIdeal F Nn Dd n R₀ := by
  intro R₀ hR₀
  refine spanIn_subset_of_subset_spanIn ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have haR := idealPow_subset (hπ R₀ hR₀) n ha
  have hb' : b ∈ Submodule.span R₀ (Nn R₀ ∪ Dd R₀) := hb
  clear hb
  show a * b ∈ Submodule.span R₀ (Nn R₀ ∪ idealMul (idealPow F.π n) Dd R₀)
  induction hb' using Submodule.span_induction with
  | mem y hy =>
    rcases hy with hy | hy
    · exact mul_mem_spanIn haR (subset_spanIn (Or.inl hy))
    · exact subset_spanIn (Or.inr (subset_spanIn ⟨a, ha, y, hy, rfl⟩))
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy =>
    have e : a * (c • y) = c • (a * y) := by
      show a * ((c : K) * y) = (c : K) * (a * y); ring
    rw [e]; exact Submodule.smul_mem _ _ hy
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem algebraMap_mem_pow_of_mem_idealPow_mul {R₀ : Subalgebra k K} {R : Subalgebra k K'} (hle : R₀ ≤ comapBase (K := K) R) {I : IdealSheaf k K} {c : ℕ}
    {Q : Submodule R K'} (hQ : ∀ x ∈ idealPow I c R₀, algebraMap K K' x ∈ Q) (r : ℕ) :
    ∀ x ∈ idealPow I (c * r) R₀, algebraMap K K' x ∈ Q ^ r := by
  intro x hx
  have hx' : x ∈ ((Submodule.span R₀ (I R₀)) ^ c) ^ r := by
    rw [← pow_mul]; exact hx
  clear hx
  induction r generalizing x with
  | zero =>
    rw [pow_zero] at hx'
    obtain ⟨y, rfl⟩ := Submodule.mem_one.1 hx'
    rw [pow_zero, Submodule.mem_one]
    exact ⟨⟨_, hle y.2⟩, rfl⟩
  | succ n ih =>
    rw [pow_succ] at hx'
    rw [pow_succ]
    refine Submodule.mul_induction_on (C := fun x => algebraMap K K' x ∈ Q ^ n * Q) hx' ?_ ?_
    · intro y hy z hz
      rw [map_mul]; exact Submodule.mul_mem_mul (ih y hy) (hQ z hz)
    · intro y z hy hz
      rw [map_add]; exact Submodule.add_mem _ hy hz
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorModelIdeal
