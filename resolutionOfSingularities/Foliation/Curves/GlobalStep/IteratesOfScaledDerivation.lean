import Foliation.Curves.GlobalStep.PowersOfIteratesInBaseField

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

def iterateGenerators (θ : Derivation k L L) {r : ℕ} (f : Fin r → L) (j : ℕ) : Set L :=
  {y | ∃ j' ≤ j, ∃ i, y = (⇑θ)^[j'] (f i)}

theorem iterateGenerators_mono (θ : Derivation k L L) {r : ℕ} (f : Fin r → L) {j j' : ℕ} (h : j ≤ j') :
    iterateGenerators θ f j ⊆ iterateGenerators θ f j' := by
  rintro y ⟨a, ha, i, rfl⟩; exact ⟨a, le_trans ha h, i, rfl⟩

theorem derivation_mem_span_iterateGenerators_succ {A' : Subalgebra k L} {θ : Derivation k L L} (hθ : ∀ x ∈ A', θ x ∈ A') {r : ℕ}
    (f : Fin r → L) (j : ℕ) {y : L} (hy : y ∈ Submodule.span A' (iterateGenerators θ f j)) :
    θ y ∈ Submodule.span A' (iterateGenerators θ f (j + 1)) := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, i, rfl⟩ := hx
    apply Submodule.subset_span
    exact ⟨a + 1, Nat.succ_le_succ ha, i, by rw [Function.iterate_succ_apply']⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [map_add]; exact Submodule.add_mem _ hx hz
  | smul b x hx0 hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine Submodule.add_mem _ ?_ ?_
    · have : (b : L) * θ x = b • θ x := by rw [Subalgebra.smul_def, smul_eq_mul]
      rw [this]; exact Submodule.smul_mem _ b hx
    · have hb : θ b ∈ A' := hθ _ b.2
      have : x * θ b = (⟨θ b, hb⟩ : A') • x := by rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.span_mono (iterateGenerators_mono θ f (Nat.le_succ j)) hx0)

theorem smul_derivation_iterate_mem_span {A' : Subalgebra k L} {θ : Derivation k L L} (hθ : ∀ x ∈ A', θ x ∈ A') {η : L}
    (hη : η ∈ A') {r : ℕ} (f : Fin r → L) {x : L} (hx : x ∈ Submodule.span A' (Set.range f)) :
    ∀ j : ℕ, (⇑(η • θ))^[j] x ∈ Submodule.span A' (iterateGenerators θ f j)
  | 0 => by
    refine Submodule.span_mono ?_ hx
    rintro y ⟨i, rfl⟩; exact ⟨0, le_rfl, i, rfl⟩
  | j + 1 => by
    rw [Function.iterate_succ_apply', Derivation.smul_apply, smul_eq_mul]
    have := derivation_mem_span_iterateGenerators_succ hθ f j (smul_derivation_iterate_mem_span hθ hη f hx j)
    have e : η * θ ((⇑(η • θ))^[j] x) = (⟨η, hη⟩ : A') • θ ((⇑(η • θ))^[j] x) := by
      rw [Subalgebra.smul_def, smul_eq_mul]
    rw [e]; exact Submodule.smul_mem _ _ this

variable [Desingularization.PerfectBaseField k]

theorem mem_valuationRing_of_isIntegral {A : Subalgebra k K} {O3 : Subalgebra k L} (hO : IsValuationSubalgebra O3) (hle : imageInExtension A ≤ O3) {x : L}
    (hx : IsIntegral A x) : x ∈ O3 := by
  apply ((ChartProperties.subalgebraSpectrumProperties k).val hO).2.1
  obtain ⟨p, hp, hpx⟩ := hx
  let φ : A →+* O3 :=
    { toFun := fun a => ⟨algebraMap K L a, hle (mem_imageInExtension.2 ⟨a, a.2, rfl⟩)⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  refine ⟨p.map φ, hp.map φ, ?_⟩
  rw [Polynomial.eval₂_map]
  have hc : (algebraMap O3 L).comp φ = algebraMap A L := by ext a; rfl
  rw [hc]; exact hpx

theorem algebraMap_mem_span_of_mem_spanIn {A : Subalgebra k K} {A' : Subalgebra k L} (hAA' : imageInExtension A ≤ A') {S : Set K} {x : K}
    (hx : x ∈ spanIn A S) : algebraMap K L x ∈ Submodule.span A' (algebraMap K L '' S) := by
  change x ∈ Submodule.span A S at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul a y _ hy =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    have ha : algebraMap K L a ∈ A' := hAA' (mem_imageInExtension.2 ⟨a, a.2, rfl⟩)
    have : algebraMap K L a * algebraMap K L y = (⟨_, ha⟩ : A') • algebraMap K L y := by
      rw [Subalgebra.smul_def, smul_eq_mul]
    rw [this]; exact Submodule.smul_mem _ _ hy

end
end Foliation.Curves.GlobalStep
