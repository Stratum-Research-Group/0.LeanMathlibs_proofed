import Foliation.AllRanks.Global.InvariantIdeals.FoliationLinearEquations

universe u

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace Foliation.AllRanks.Global.InvariantIdeals

open Desingularization.LogRegularModels Compat.Torification
open Statement.RationalCharts

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem derivation_mapsTo_spanIn (C : Subalgebra k E) (S : Set E) (δ : Derivation k E E) (hδC : ∀ c ∈ C, δ c ∈ C)
    (hδS : ∀ b ∈ S, δ b ∈ spanIn C S) : ∀ y ∈ spanIn C S, δ y ∈ spanIn C S := by
  intro y hy
  change y ∈ Submodule.span C S at hy
  change δ y ∈ Submodule.span C S
  induction hy using Submodule.span_induction with
  | mem b hb => exact hδS b hb
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a ha' ha =>
    have e : δ (c • a) = c • δ a + (⟨δ c, hδC c c.2⟩ : C) • a := by
      simp only [Subalgebra.smul_def, smul_eq_mul, Derivation.leibniz]
      ring
    rw [e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ ha) (Submodule.smul_mem _ _ ha')

theorem sum_smul_mem_foliationLogDerivationExtensions (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (C' : Subalgebra k E)
    (P : Set E) {n : ℕ} (c : Fin n → E) (δ : Fin n → Derivation k E E) (hc : ∀ i, c i ∈ C')
    (hδ : ∀ i, δ i ∈ foliationLogDerivationExtensions K F C' P) : ∑ i, c i • δ i ∈ foliationLogDerivationExtensions K F C' P := by
  have hδ' := fun i => (mem_foliationLogDerivationExtensions_iff K F C' P (δ i)).1 (hδ i)
  rw [mem_foliationLogDerivationExtensions_iff]
  refine ⟨Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hδ' i).1), ?_, ?_⟩
  · intro y hy
    rw [derivation_finsetSum_apply]
    exact C'.sum_mem (fun i _ => by
      rw [Derivation.smul_apply, smul_eq_mul]; exact C'.mul_mem (hc i) ((hδ' i).2.1 y hy))
  · intro y hy hyP
    rw [derivation_finsetSum_apply]
    change _ ∈ Submodule.span C' P
    refine Submodule.sum_mem _ (fun i _ => ?_)
    rw [Derivation.smul_apply, smul_eq_mul]
    have : c i * δ i y = (⟨c i, hc i⟩ : C') • δ i y := by rw [Subalgebra.smul_def]; rfl
    rw [this]
    exact Submodule.smul_mem _ _ ((hδ' i).2.2 y hy hyP)

theorem foliationLogDerivationExtensions_subset_of_isEtaleOver (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (C C' : Subalgebra k E)
    (P : Set E) (hP : P ⊆ C) (hCC' : IsEtaleOver C C') (δ : Derivation k E E) (hδ : δ ∈ foliationLogDerivationExtensions K F C P) :
    δ ∈ foliationLogDerivationExtensions K F C' P := by
  obtain ⟨h, he⟩ := hCC'
  rw [mem_foliationLogDerivationExtensions_iff] at hδ ⊢
  obtain ⟨hF, hδC, hδP⟩ := hδ
  have hC' : ∀ y ∈ C', δ y ∈ C' := by
    letI : Algebra C C' := (Subalgebra.inclusion h).toRingHom.toAlgebra
    haveI : Algebra.Etale C C' := he
    haveI : IsScalarTower k C C' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    haveI : IsScalarTower C C' E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    let W : Derivation k C' E := δ.compAlgebraMap C'
    obtain ⟨V, hV⟩ := Curves.GaloisCharts.derivation_mem_range_of_formallyEtale (k := k) (S := C) (R := C') (M := E)
      (restrictDerivationSubalgebra C δ hδC) W (fun s => rfl)
    intro y hy
    have e := hV ⟨y, hy⟩
    have e2 : W ⟨y, hy⟩ = δ y := rfl
    rw [e2] at e
    rw [e]
    exact (V ⟨y, hy⟩).2
  refine ⟨hF, hC', fun y _ hy => ?_⟩
  have hsub : ∀ b ∈ P, δ b ∈ spanIn C' P := fun b hb =>
    spanIn_mono_ring h (hδP b (hP hb) (Submodule.subset_span hb))
  exact derivation_mapsTo_spanIn C' P δ hC' hsub y hy

theorem exists_finset_generators_spanIn (C : Subalgebra k E) (hC : C.FG) (P : Set E) (hP : P ⊆ C) :
    ∃ t : Finset E, (↑t : Set E) ⊆ P ∧ ∀ p ∈ P, p ∈ spanIn C (↑t : Set E) := by
  classical
  haveI : Algebra.FiniteType k C := (Subalgebra.fg_iff_finiteType C).1 hC
  haveI : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing k C
  obtain ⟨T0, hT0⟩ := (IsNoetherian.noetherian (boundaryIdeal C P) : (boundaryIdeal C P).FG)
  have hmem : ∀ y ∈ T0, ∃ T : Finset C, (↑T : Set C) ⊆ {c : C | (c : E) ∈ P} ∧
      y ∈ Submodule.span C (↑T : Set C) := by
    intro y hy
    have : y ∈ boundaryIdeal C P := by rw [← hT0]; exact Submodule.subset_span hy
    exact Submodule.mem_span_finite_of_mem_span this
  choose! T hTP hyT using hmem
  let t' : Finset C := T0.biUnion T
  have ht'C : (↑(t'.image (fun c : C => (c : E))) : Set E) ⊆ C := by
    intro z hz
    simp only [Finset.coe_image, Set.mem_image] at hz
    obtain ⟨c, -, rfl⟩ := hz
    exact c.2
  refine ⟨t'.image (fun c : C => (c : E)), ?_, ?_⟩
  · intro z hz
    simp only [Finset.coe_image, Set.mem_image] at hz
    obtain ⟨c, hc, rfl⟩ := hz
    obtain ⟨y, hy, hcy⟩ := Finset.mem_biUnion.1 hc
    exact hTP y hy hcy
  · intro p hp
    have h1 : (⟨p, hP hp⟩ : C) ∈ boundaryIdeal C P := Submodule.subset_span hp
    rw [← hT0] at h1
    have h2 : Submodule.span C (↑T0 : Set C) ≤ Submodule.span C (↑t' : Set C) := by
      apply Submodule.span_le.2
      intro y hy
      exact Submodule.span_mono (fun z hz => Finset.mem_biUnion.2 ⟨y, hy, hz⟩) (hyT y hy)
    have h3 : (⟨p, hP hp⟩ : C) ∈ boundaryIdeal C (↑(t'.image (fun c : C => (c : E))) : Set E) := by
      refine Submodule.span_mono ?_ (h2 h1)
      intro c hc
      exact Finset.mem_image_of_mem _ hc
    exact (mem_boundaryIdeal_iff C _ ht'C ⟨p, hP hp⟩).1 h3

end Foliation.AllRanks.Global.InvariantIdeals
