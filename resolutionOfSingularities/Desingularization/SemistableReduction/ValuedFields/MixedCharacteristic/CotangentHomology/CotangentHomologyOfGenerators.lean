import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomology.CotangentHomologyVanishing
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomologyValuationRing.BaseChangeCriterion
open Algebra KaehlerDifferential
open scoped TensorProduct
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CotangentHomology

section
variable {O B V : Type u} [CommRing O] [CommRing B] [CommRing V] [Algebra O B] [Algebra O V] [Algebra B V] [IsScalarTower O B V]
  {n : ℕ} (t : Fin n → B)

theorem span_range_derivation_eq_top_of_adjoin (s : Set B) (hs : Algebra.adjoin O s = ⊤) : Submodule.span B (D O B '' s) = ⊤ := by
  rw [_root_.eq_top_iff, ← span_range_derivation, Submodule.span_le]
  rintro _ ⟨b, rfl⟩
  have hb : b ∈ Algebra.adjoin O s := by rw [hs]; trivial
  induction hb using Algebra.adjoin_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | algebraMap a => rw [SetLike.mem_coe, Derivation.map_algebraMap]; exact zero_mem _
  | add x y _ _ ihx ihy => rw [SetLike.mem_coe, map_add]; exact add_mem ihx ihy
  | mul x y _ _ ihx ihy =>
    rw [SetLike.mem_coe, Derivation.leibniz]
    exact add_mem (Submodule.smul_mem _ _ ihy) (Submodule.smul_mem _ _ ihx)

theorem span_derivation_range_eq_top (ht : Algebra.adjoin O (Set.range t) = ⊤) : Submodule.span B (Set.range fun i => D O B (t i)) = ⊤ := by
  have h := span_range_derivation_eq_top_of_adjoin (O := O) (Set.range t) ht
  rwa [← Set.range_comp] at h

theorem span_tmul_derivation_eq_top (ht : Algebra.adjoin O (Set.range t) = ⊤) :
    Submodule.span V (Set.range fun i => (1 : V) ⊗ₜ[B] D O B (t i)) = ⊤ := by
  rw [_root_.eq_top_iff]
  rintro x -
  induction x using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem ha hb
  | tmul a ω =>
    have hω : ω ∈ Submodule.span B (Set.range fun i => D O B (t i)) := by
      rw [span_derivation_range_eq_top t ht]; trivial
    induction hω using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      have e : a ⊗ₜ[B] D O B (t i) = a • ((1 : V) ⊗ₜ[B] D O B (t i)) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [TensorProduct.tmul_add]; exact add_mem hy hz
    | smul b y _ hy =>
      have e : a ⊗ₜ[B] (b • y) = (algebraMap B V b) • (a ⊗ₜ[B] y) := by
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
          Algebra.smul_def, smul_eq_mul]
      rw [e]
      exact Submodule.smul_mem _ _ hy

theorem firstCotangentHomology_subsingleton_of_generators {N : Type*} [AddCommGroup N] [Module O N] [Module V N] [IsScalarTower O V N]
    (ht : Algebra.adjoin O (Set.range t) = ⊤) (δ : Fin n → Derivation O V N)
    (h0 : ∀ i j, i ≠ j → δ i (algebraMap B V (t j)) = 0) (h1 : ∀ i (a : V), a • δ i (algebraMap B V (t i)) = 0 → a = 0)
    (hV : Subsingleton (H1Cotangent O V)) : Subsingleton (H1Cotangent B V) := by
  refine FormalSmoothness.subsingleton_firstCotangentHomology_of_injective_mapBaseChange O B V hV ?_
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hx' : x ∈ Submodule.span V (Set.range fun i => (1 : V) ⊗ₜ[B] D O B (t i)) := by
    rw [span_tmul_derivation_eq_top t ht]; trivial
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun V).1 hx'
  have hm : ∀ i, mapBaseChange O B V ((1 : V) ⊗ₜ[B] D O B (t i)) = D O V (algebraMap B V (t i)) := by
    intro i
    rw [mapBaseChange_tmul, one_smul, map_D]
  simp only [map_sum, map_smul, hm] at hx
  have ha : ∀ j, a j = 0 := by
    intro j
    apply h1 j
    have h2 := congrArg (δ j).liftKaehlerDifferential hx
    simp only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, map_zero] at h2
    rw [Finset.sum_eq_single j (fun i _ hij => by rw [h0 j i (Ne.symm hij), smul_zero])
      (fun h => absurd (Finset.mem_univ j) h)] at h2
    exact h2
  simp [ha]

end

variable {O V : Type u} [CommRing O] [CommRing V] [Algebra O V] {n : ℕ} (τ : Fin n → V)

def tau (i : Fin n) : Algebra.adjoin O (Set.range τ) := ⟨τ i, Algebra.subset_adjoin ⟨i, rfl⟩⟩

theorem adjoin_tau_eq_top : Algebra.adjoin O (Set.range (tau (O := O) τ)) = ⊤ := by
  have h : Set.range (tau (O := O) τ) = ((↑) ⁻¹' Set.range τ : Set (Algebra.adjoin O (Set.range τ))) := by
    ext ⟨x, hx⟩
    constructor
    · rintro ⟨i, hi⟩; exact ⟨i, congrArg Subtype.val hi⟩
    · rintro ⟨i, hi⟩; exact ⟨i, Subtype.ext hi⟩
  rw [h]
  exact Algebra.adjoin_adjoin_coe_preimage

theorem firstCotangentHomology_subsingleton_of_adjoin {N : Type*} [AddCommGroup N] [Module O N] [Module V N] [IsScalarTower O V N]
    (δ : Fin n → Derivation O V N) (h0 : ∀ i j, i ≠ j → δ i (τ j) = 0) (h1 : ∀ i (a : V), a • δ i (τ i) = 0 → a = 0)
    (hV : Subsingleton (H1Cotangent O V)) : Subsingleton (H1Cotangent (Algebra.adjoin O (Set.range τ)) V) :=
  firstCotangentHomology_subsingleton_of_generators (tau τ) (adjoin_tau_eq_top τ) δ h0 h1 hV

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CotangentHomology
