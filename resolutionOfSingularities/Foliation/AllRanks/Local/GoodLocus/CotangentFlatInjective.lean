import Mathlib
import Foliation.Curves.Local.Uniformization.DerivationCotangentLinearPart
import Foliation.AllRanks.Local.GoodLocus.ResidueExtensionLinearAlgebra

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing

theorem exists_maximalIdeal_gens_finrank_cotangent (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    ∃ x : Fin (Module.finrank (ResidueField R) (CotangentSpace R)) → R,
      (∀ j, x j ∈ maximalIdeal R) ∧ Ideal.span (Set.range x) = maximalIdeal R := by
  classical
  set b := Module.finBasis (ResidueField R) (CotangentSpace R)
  choose z hz using fun j => (maximalIdeal R).toCotangent_surjective (b j)
  refine ⟨fun j => (z j : R), fun j => (z j).2, ?_⟩
  have h1 : Submodule.span (ResidueField R) ((maximalIdeal R).toCotangent '' Set.range z) = ⊤ := by
    rw [← Set.range_comp]
    have : (maximalIdeal R).toCotangent ∘ z = b := funext hz
    rw [this, b.span_eq]
  rw [CotangentSpace.span_image_eq_top_iff] at h1
  have h2 := congrArg (Submodule.map (maximalIdeal R).subtype) h1
  rw [Submodule.map_span, Submodule.map_subtype_top] at h2
  rw [← Set.range_comp] at h2
  exact h2

variable {O O' : Type*} [CommRing O] [CommRing O'] [Algebra O O'] [IsLocalRing O] [IsLocalRing O']
  [IsLocalHom (algebraMap O O')]

theorem cotangent_classes_linearIndependent_of_flat_regularFibre [IsRegularLocalRing O] [IsRegularLocalRing O'] [Module.Flat O O']
    (hF : IsRegularLocalRing (O' ⧸ (maximalIdeal O).map (algebraMap O O')))
    (x : Fin (Module.finrank (ResidueField O) (CotangentSpace O)) → O) (hxm : ∀ j, x j ∈ maximalIdeal O)
    (hx : Ideal.span (Set.range x) = maximalIdeal O) :
    LinearIndependent (ResidueField O') (fun j => (maximalIdeal O').toCotangent
      ⟨algebraMap O O' (x j), map_nonunit _ _ (hxm j)⟩) := by
  classical
  set I := (maximalIdeal O).map (algebraMap O O') with hI
  set F := O' ⧸ I
  haveI := hF
  set π := Ideal.Quotient.mk I
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  obtain ⟨y0, hy0m, hy0⟩ := exists_maximalIdeal_gens_finrank_cotangent F
  choose y hy using fun t => hπ (y0 t)

  have hym : ∀ t, y t ∈ maximalIdeal O' := by
    intro t
    have : π (y t) ∈ maximalIdeal F := by rw [hy t]; exact hy0m t
    by_contra h
    have hu : IsUnit (y t) := by rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at h
    exact (IsLocalRing.mem_maximalIdeal _).1 this (hu.map π)

  let g : Fin (Module.finrank (ResidueField O) (CotangentSpace O)) ⊕
      Fin (Module.finrank (ResidueField F) (CotangentSpace F)) → O' := Sum.elim (fun j => algebraMap O O' (x j)) y
  have hgm : ∀ i, g i ∈ maximalIdeal O' := by
    rintro (j | t)
    · exact map_nonunit _ _ (hxm j)
    · exact hym t
  have hspan : Ideal.span (Set.range g) = maximalIdeal O' := by
    refine le_antisymm (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hgm i)) ?_
    intro z hz
    have hzF : π z ∈ maximalIdeal F := by
      rw [← IsLocalRing.map_maximalIdeal_of_surjective π hπ]; exact Ideal.mem_map_of_mem _ hz
    rw [← hy0, Ideal.mem_span_range_iff_exists_fun] at hzF
    obtain ⟨cF, hcF⟩ := hzF
    choose c hc using fun t => hπ (cF t)
    have hdiff : z - ∑ t, c t * y t ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change π (z - ∑ t, c t * y t) = 0
      rw [map_sub, map_sum, ← hcF]
      simp only [map_mul, hc, hy, sub_self]
    have hdiff' : z - ∑ t, c t * y t ∈ Ideal.map (algebraMap O O') (Ideal.span (Set.range x)) := by
      rw [hx]; exact hdiff
    rw [Ideal.map_span, ← Set.range_comp, Ideal.mem_span_range_iff_exists_fun] at hdiff'
    obtain ⟨a, ha⟩ := hdiff'
    have hz' : z = ∑ j, a j * g (Sum.inl j) + ∑ t, c t * g (Sum.inr t) := by
      simp only [g, Sum.elim_inl, Sum.elim_inr]
      rw [show (fun j => a j * (algebraMap O O') (x j)) = fun j => a j * ((algebraMap O O') ∘ x) j from rfl, ha]
      ring
    rw [hz']
    exact add_mem (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩))
      (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩))

  have hdim : Module.finrank (ResidueField O') (CotangentSpace O') =
      Module.finrank (ResidueField O) (CotangentSpace O) + Module.finrank (ResidueField F) (CotangentSpace F) := by
    have h1 := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal O) (maximalIdeal O')
    rw [IsLocalRing.map_maximalIdeal_of_surjective π hπ] at h1
    have hO := (IsRegularLocalRing.iff_finrank_cotangentSpace O).1 inferInstance
    have hO' := (IsRegularLocalRing.iff_finrank_cotangentSpace O').1 inferInstance
    have hFr := (IsRegularLocalRing.iff_finrank_cotangentSpace F).1 hF
    rw [← maximalIdeal_height_eq_ringKrullDim] at hO hO' hFr
    rw [h1] at hO'
    have hO2 : (maximalIdeal O).height = Module.finrank (ResidueField O) (CotangentSpace O) := by
      exact_mod_cast hO.symm
    have hF2 : (maximalIdeal F).height = Module.finrank (ResidueField F) (CotangentSpace F) := by
      exact_mod_cast hFr.symm
    rw [hO2, hF2] at hO'
    exact_mod_cast hO'

  have htop : ⊤ ≤ Submodule.span (ResidueField O')
      (Set.range fun i => (maximalIdeal O').toCotangent ⟨g i, hgm i⟩) := by
    have := (CotangentSpace.span_image_eq_top_iff (R := O')
      (s := Set.range fun i => (⟨g i, hgm i⟩ : maximalIdeal O'))).2 ?_
    · rw [← Set.range_comp] at this; rw [← this]; rfl
    · apply Submodule.map_injective_of_injective (maximalIdeal O').injective_subtype
      rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp]
      exact hspan
  have hli := linearIndependent_of_top_le_span_of_card_eq_finrank htop (by simp [hdim])
  exact hli.comp Sum.inl Sum.inl_injective

theorem cotangent_map_injective_of_flat_regularFibre [IsRegularLocalRing O] [IsRegularLocalRing O'] [Module.Flat O O']
    (hF : IsRegularLocalRing (O' ⧸ (maximalIdeal O).map (algebraMap O O')))
    {n : ℕ} (f : Fin n → O) (hfm : ∀ i, f i ∈ maximalIdeal O)
    (hf : ∀ b : Fin n → O, ∑ i, b i * f i ∈ maximalIdeal O ^ 2 → ∀ i, b i ∈ maximalIdeal O)
    (c : Fin n → O') (hc : ∑ i, c i * algebraMap O O' (f i) ∈ maximalIdeal O' ^ 2) :
    ∀ i, c i ∈ maximalIdeal O' := by
  classical
  obtain ⟨x, hxm, hx⟩ := exists_maximalIdeal_gens_finrank_cotangent O
  have li := cotangent_classes_linearIndependent_of_flat_regularFibre hF x hxm hx

  have hA : ∀ A : Fin _ → O', ∑ j, A j * algebraMap O O' (x j) ∈ maximalIdeal O' ^ 2 →
      ∀ j, A j ∈ maximalIdeal O' := by
    intro A hAm j
    have hmem : ∑ j, A j * algebraMap O O' (x j) ∈ maximalIdeal O' :=
      Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (map_nonunit _ _ (hxm j))
    have h0 := (Ideal.toCotangent_eq_zero (maximalIdeal O') ⟨_, hmem⟩).2 hAm
    have e : (⟨_, hmem⟩ : maximalIdeal O') =
        ∑ j, A j • (⟨algebraMap O O' (x j), map_nonunit _ _ (hxm j)⟩ : maximalIdeal O') := by
      ext; simp [Submodule.coe_sum, smul_eq_mul]
    rw [e, map_sum] at h0
    simp only [map_smul, ← Curves.Local.Uniformization.residue_smul_cotangentSpace] at h0
    have := Fintype.linearIndependent_iff.1 li _ h0 j
    exact (residue_eq_zero_iff _).1 this
  choose M hM using fun i => (Ideal.mem_span_range_iff_exists_fun).1 (hx.symm ▸ hfm i : f i ∈ Ideal.span (Set.range x))
  have hsum : ∑ i, c i * algebraMap O O' (f i) =
      ∑ j, (∑ i, c i * algebraMap O O' (M i j)) * algebraMap O O' (x j) := by
    simp only [← hM, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [hsum] at hc
  have hAj := hA _ hc
  obtain ⟨p, C, Λ, hcC, hCind⟩ := exists_decomposition_linearIndependent_over_extension (κ := ResidueField O) (κ' := ResidueField O') (fun i => residue O' (c i))

  have hμ : ∀ j α, ∑ i, Λ α i * residue O (M i j) = 0 := by
    intro j
    have h0 : residue O' (∑ i, c i * algebraMap O O' (M i j)) = 0 := (residue_eq_zero_iff _).2 (hAj j)
    have e : residue O' (∑ i, c i * algebraMap O O' (M i j)) =
        ∑ α, algebraMap (ResidueField O) (ResidueField O') (∑ i, Λ α i * residue O (M i j)) * C α := by
      simp only [map_sum, map_mul, ← ResidueField.algebraMap_residue, hcC, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => by ring
    rw [e] at h0
    exact fun α => congrFun (hCind _ h0) α

  have hΛ : ∀ α i, Λ α i = 0 := by
    intro α
    choose l hl using fun i => residue_surjective (R := O) (Λ α i)
    have hsq : ∑ i, l i * f i ∈ maximalIdeal O ^ 2 := by
      have e : ∑ i, l i * f i = ∑ j, (∑ i, l i * M i j) * x j := by
        simp only [← hM, Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
      rw [e, sq]
      refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_mul ?_ (hxm j)
      rw [← residue_eq_zero_iff, map_sum]
      simp only [map_mul, hl]
      exact hμ j α
    intro i
    rw [← hl i]
    exact (residue_eq_zero_iff _).2 (hf l hsq i)
  intro i
  rw [← residue_eq_zero_iff, hcC i]
  simp [hΛ]

end Foliation.AllRanks.Local.GoodLocus
