import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.UniformizerPowerDenominators
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators TensorProduct
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.HomogeneousComponents
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {r c d : ℕ}

def adjoinTerms (A : Subalgebra vk.integer K) (e : Fin r → Kˣ) (Q' : Set (k × (Fin r → ℤ))) : Subalgebra vk.integer K :=
  Algebra.adjoin vk.integer ((A : Set K) ∪ {f | ∃ q ∈ Q', f = monomialTerm e q})

theorem le_adjoinTerms (A : Subalgebra vk.integer K) (e : Fin r → Kˣ) (Q' : Set (k × (Fin r → ℤ))) : A ≤ adjoinTerms A e Q' :=
  fun x hx => Algebra.subset_adjoin (Or.inl hx)

theorem monomialTerm_mem_adjoinTerms (A : Subalgebra vk.integer K) (e : Fin r → Kˣ) {Q' : Set (k × (Fin r → ℤ))} {q : k × (Fin r → ℤ)}
    (hq : q ∈ Q') : monomialTerm e q ∈ adjoinTerms A e Q' :=
  Algebra.subset_adjoin (Or.inr ⟨q, hq, rfl⟩)

theorem monoidTermAlgebra_le_adjoinTerms (A : Subalgebra vk.integer K) (e : Fin r → Kˣ) {Q Q' : Set (k × (Fin r → ℤ))}
    (y : Fin c → K) (W : Fin d → K) (hPA : monoidTermAlgebra (vk := vk) e Q y W ≤ A) :
    monoidTermAlgebra (vk := vk) e Q' y W ≤ adjoinTerms A e Q' := by
  refine Algebra.adjoin_le ?_
  rintro _ ((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact monomialTerm_mem_adjoinTerms A e ha
  · exact le_adjoinTerms A e Q' (hPA (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))))
  · exact le_adjoinTerms A e Q' (hPA (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)))

theorem coe_inclusion_apply (A B : Subalgebra vk.integer K) (h : A ≤ B) (p : A) :
    ((Subalgebra.inclusion h p : B) : K) = (p : K) := rfl

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

set_option maxHeartbeats 1200000 in
theorem isEtaleInclusion_of_le_of_eq_tmul (P P' L A A' : Subalgebra vk.integer K) (hPP' : P ≤ P') (hP'L : P' ≤ L) (hPL : P ≤ L) (hPA : P ≤ A)
    (hAA' : A ≤ A') (hP'A' : P' ≤ A') (hgen : ∀ x ∈ A', x ∈ Algebra.adjoin vk.integer ((A : Set K) ∪ P'))
    (hnf : letI := (Subalgebra.inclusion hPL).toRingHom.toAlgebra
      letI := (Subalgebra.inclusion hPA).toRingHom.toAlgebra
      ∀ t : L ⊗[P] A, ∃ (u : L) (x : A), (u : K) ≠ 0 ∧ t = u ⊗ₜ[P] x)
    (hE : IsEtaleInclusion P A hPA) : IsEtaleInclusion P' A' hP'A' := by
  unfold IsEtaleInclusion at hE ⊢
  let _iPA : Algebra P A := (Subalgebra.inclusion hPA).toRingHom.toAlgebra
  let _iPP' : Algebra P P' := (Subalgebra.inclusion hPP').toRingHom.toAlgebra
  let _iP'A' : Algebra P' A' := (Subalgebra.inclusion hP'A').toRingHom.toAlgebra
  let _iPA' : Algebra P A' := (Subalgebra.inclusion (hPA.trans hAA')).toRingHom.toAlgebra
  let _iPL : Algebra P L := (Subalgebra.inclusion hPL).toRingHom.toAlgebra
  let _iP'L : Algebra P' L := (Subalgebra.inclusion hP'L).toRingHom.toAlgebra
  have _t1 : IsScalarTower P P' A' := IsScalarTower.of_algebraMap_eq (fun p => Subtype.ext rfl)
  have _t2 : IsScalarTower P P' L := IsScalarTower.of_algebraMap_eq (fun p => Subtype.ext rfl)
  have _hE : Algebra.Etale P A := hE
  let f : P' →ₐ[P'] A' := Algebra.ofId P' A'
  let g : A →ₐ[P] A' := { toRingHom := (Subalgebra.inclusion hAA').toRingHom, commutes' := fun p => Subtype.ext rfl }
  let ν : P' ⊗[P] A →ₐ[P'] A' := Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)
  have hν : ∀ (p : P') (a : A), (ν (p ⊗ₜ a) : K) = (p : K) * a := by
    intro p a
    rw [Algebra.TensorProduct.lift_tmul, MulMemClass.coe_mul]
    rfl
  let fL : L →ₐ[P] K := { toRingHom := L.val.toRingHom, commutes' := fun p => rfl }
  let gA : A →ₐ[P] K := { toRingHom := A.val.toRingHom, commutes' := fun p => rfl }
  let ν' : L ⊗[P] A →ₐ[P] K := Algebra.TensorProduct.productMap fL gA
  have hν' : ∀ (l : L) (a : A), ν' (l ⊗ₜ a) = (l : K) * a := fun l a => by
    rw [Algebra.TensorProduct.productMap_apply_tmul]; rfl
  let ι : P' →ₗ[P] L := (IsScalarTower.toAlgHom P P' L).toLinearMap
  have hι : Function.Injective ι := fun a b hab => Subtype.ext (congrArg Subtype.val hab :)
  have key : ∀ t, (ν t : K) = ν' (LinearMap.rTensor A ι t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul p a => rw [hν, LinearMap.rTensor_tmul, hν']; rfl
    | add t1 t2 h1 h2 => rw [map_add, map_add, map_add, Subalgebra.coe_add, h1, h2]
  have hinj : Function.Injective ν := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    have h0 : ν' (LinearMap.rTensor A ι t) = 0 := by rw [← key, ht]; rfl
    obtain ⟨u, x, hu, hux⟩ := hnf (LinearMap.rTensor A ι t)
    rw [hux, hν'] at h0
    have hx : x = 0 := Subtype.ext ((mul_eq_zero.1 h0).resolve_left hu)
    have hinjT := Module.Flat.rTensor_preserves_injective_linearMap (M := A) ι hι
    apply hinjT
    rw [hux, hx, TensorProduct.tmul_zero, map_zero]
  have hsurj : Function.Surjective ν := by
    have hS : ∀ z ∈ Algebra.adjoin vk.integer ((A : Set K) ∪ P'), ∃ t, (ν t : K) = z := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem z h =>
        rcases h with h | h
        · exact ⟨1 ⊗ₜ ⟨z, h⟩, by rw [hν]; simp⟩
        · exact ⟨⟨z, h⟩ ⊗ₜ 1, by rw [hν]; simp⟩
      | algebraMap a => exact ⟨1 ⊗ₜ ⟨_, A.algebraMap_mem a⟩, by rw [hν]; simp⟩
      | add z w _ _ hz hw =>
        obtain ⟨t, ht⟩ := hz
        obtain ⟨t', ht'⟩ := hw
        exact ⟨t + t', by rw [map_add, Subalgebra.coe_add, ht, ht']⟩
      | mul z w _ _ hz hw =>
        obtain ⟨t, ht⟩ := hz
        obtain ⟨t', ht'⟩ := hw
        exact ⟨t * t', by rw [map_mul, MulMemClass.coe_mul, ht, ht']⟩
    intro x
    obtain ⟨t, ht⟩ := hS x (hgen x x.2)
    exact ⟨t, Subtype.ext ht⟩
  exact Algebra.Etale.of_equiv (AlgEquiv.ofBijective ν ⟨hinj, hsurj⟩)
end
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.HomogeneousComponents
