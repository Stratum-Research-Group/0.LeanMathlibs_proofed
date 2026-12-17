import Desingularization.SemistableReduction.ValuedFields.SemistableModel.ResolutionProblems
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarEqualityTransfer

section
variable {k k' K K' : Type u} [Field k] [Field k'] [Field K] [Field K'] [Algebra k K] [Algebra k' K']

theorem comap_eq (e : k ≃+* k') (ι : K →+* K') (he : ∀ a, ι (algebraMap k K a) = algebraMap k' K' (e a))
    {v : Valuation K ℝ≥0} {v' : Valuation K' ℝ≥0} (hv : ∀ x, v' (ι x) = v x) (c : k) :
    (v'.comap (algebraMap k' K')) (e c) = (v.comap (algebraMap k K)) c := by
  simp only [Valuation.comap_apply, ← he, hv]

theorem valuation_independent_of (e : k ≃+* k') (ι : K →+* K') (he : ∀ a, ι (algebraMap k K a) = algebraMap k' K' (e a))
    {v : Valuation K ℝ≥0} {v' : Valuation K' ℝ≥0} (hv : ∀ x, v' (ι x) = v x) {m : ℕ} {x : Fin m → K}
    {y : Fin m → K'} (hy : ∀ i, ι (x i) = y i) (h : Desingularization.SemistableReduction.RegularModels.IsValueIndependent k' v' y) : Desingularization.SemistableReduction.RegularModels.IsValueIndependent k v x := by
  obtain ⟨h0, h1⟩ := h
  refine ⟨fun i hi => h0 i (by rw [← hy, hi, map_zero]), fun a γ hγ hp => h1 a (e γ) ((map_ne_zero e).2 hγ) ?_⟩
  rw [comap_eq e ι he hv, ← hp]
  simp only [← hy, hv]

theorem aeval_eq (e : k ≃+* k') (ι : K →+* K') (he : ∀ a, ι (algebraMap k K a) = algebraMap k' K' (e a))
    {m : ℕ} (W : Fin m → K) (P : MvPolynomial (Fin m) k) :
    MvPolynomial.aeval (fun i => ι (W i)) (MvPolynomial.map e.toRingHom P) = ι (MvPolynomial.aeval W P) := by
  have hr : (algebraMap k' K').comp e.toRingHom = ι.comp (algebraMap k K) := RingHom.ext fun a => (he a).symm
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hr, MvPolynomial.eval₂_comp_left]
  rfl

theorem algebraicIndependent_residue_of (e : k ≃+* k') (ι : K →+* K') (he : ∀ a, ι (algebraMap k K a) = algebraMap k' K' (e a))
    {v : Valuation K ℝ≥0} {v' : Valuation K' ℝ≥0} (hv : ∀ x, v' (ι x) = v x) {m : ℕ} {W : Fin m → K}
    {W' : Fin m → K'} (hy : ∀ i, ι (W i) = W' i) (h : Desingularization.SemistableReduction.RegularModels.IsResidueAlgIndependent k' v' W') : Desingularization.SemistableReduction.RegularModels.IsResidueAlgIndependent k v W := by
  intro P h1 h2
  have hW : W' = fun i => ι (W i) := funext fun i => (hy i).symm
  subst hW
  obtain ⟨d, hd⟩ := h2
  have key := h (MvPolynomial.map e.toRingHom P)
    (fun d => by rw [MvPolynomial.coeff_map]; exact (comap_eq e ι he hv _).trans_le (h1 d))
    ⟨d, by rw [MvPolynomial.coeff_map]; exact (comap_eq e ι he hv _).trans hd⟩
  rw [aeval_eq e ι he, hv] at key
  exact key

theorem symm_eq (e : k ≃+* k') (φ : K ≃+* K') (he : ∀ a, φ (algebraMap k K a) = algebraMap k' K' (e a)) :
    ∀ a, φ.symm (algebraMap k' K' a) = algebraMap k K (e.symm a) := fun a => by
  apply φ.injective
  rw [RingEquiv.apply_symm_apply, he, RingEquiv.apply_symm_apply]

theorem rationalRank_eq (e : k ≃+* k') (φ : K ≃+* K') (he : ∀ a, φ (algebraMap k K a) = algebraMap k' K' (e a))
    {v : Valuation K ℝ≥0} {v' : Valuation K' ℝ≥0} (hv : ∀ x, v' (φ x) = v x) :
    Desingularization.SemistableReduction.RegularModels.rationalRank k v = Desingularization.SemistableReduction.RegularModels.rationalRank k' v' := by
  have hv' : ∀ x, v (φ.symm x) = v' x := fun x => by rw [← hv, RingEquiv.apply_symm_apply]
  unfold Desingularization.SemistableReduction.RegularModels.rationalRank
  congr 1
  ext m
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨fun i => φ (x i), valuation_independent_of e.symm φ.symm.toRingHom (symm_eq e φ he) hv'
      (fun i => RingEquiv.symm_apply_apply φ (x i)) hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨fun i => φ.symm (x i), valuation_independent_of e φ.toRingHom he hv (fun i => RingEquiv.apply_symm_apply φ (x i)) hx⟩

theorem residueField_trdeg_eq (e : k ≃+* k') (φ : K ≃+* K') (he : ∀ a, φ (algebraMap k K a) = algebraMap k' K' (e a))
    {v : Valuation K ℝ≥0} {v' : Valuation K' ℝ≥0} (hv : ∀ x, v' (φ x) = v x) :
    Desingularization.SemistableReduction.RegularModels.residueTranscendenceDegree k v = Desingularization.SemistableReduction.RegularModels.residueTranscendenceDegree k' v' := by
  have hv' : ∀ x, v (φ.symm x) = v' x := fun x => by rw [← hv, RingEquiv.apply_symm_apply]
  unfold Desingularization.SemistableReduction.RegularModels.residueTranscendenceDegree
  congr 1
  ext m
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨fun i => φ (x i), algebraicIndependent_residue_of e.symm φ.symm.toRingHom (symm_eq e φ he) hv'
      (fun i => RingEquiv.symm_apply_apply φ (x i)) hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨fun i => φ.symm (x i), algebraicIndependent_residue_of e φ.toRingHom he hv (fun i => RingEquiv.apply_symm_apply φ (x i)) hx⟩

theorem trdeg_le (e : k ≃+* k') (φ : K ≃+* K') (he : ∀ a, φ (algebraMap k K a) = algebraMap k' K' (e a)) :
    Algebra.trdeg k K ≤ Algebra.trdeg k' K' := by
  rw [Algebra.trdeg]
  refine ciSup_le' fun s => ?_
  have hs : AlgebraicIndependent k ((↑) : s.1 → K) := s.2
  have h2 : AlgebraicIndependent k' (φ ∘ ((↑) : s.1 → K)) :=
    (algebraicIndependent_ringHom_iff_of_comp_eq e φ φ.injective (RingHom.ext fun a => (he a).symm)).2 hs
  exact h2.cardinalMk_le_trdeg

theorem trdeg_eq (e : k ≃+* k') (φ : K ≃+* K') (he : ∀ a, φ (algebraMap k K a) = algebraMap k' K' (e a)) :
    Algebra.trdeg k K = Algebra.trdeg k' K' :=
  le_antisymm (trdeg_le e φ he) (trdeg_le e.symm φ.symm (symm_eq e φ he))

theorem essFiniteType (e : k ≃+* k') (φ : K ≃+* K') (he : ∀ a, φ (algebraMap k K a) = algebraMap k' K' (e a))
    (h : Algebra.EssFiniteType k K) : Algebra.EssFiniteType k' K' := by
  classical
  obtain ⟨σ, hσ⟩ := (Algebra.essFiniteType_iff k K).1 h
  have hmap : ∀ s ∈ Algebra.adjoin k (σ : Set K), φ s ∈ Algebra.adjoin k' ((σ.image φ : Finset K') : Set K') := by
    intro s hs
    induction hs using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hx)))
    | algebraMap r => rw [he]; exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  refine (Algebra.essFiniteType_iff k' K').2 ⟨σ.image φ, fun s => ?_⟩
  obtain ⟨t, ht, hu, hst⟩ := hσ (φ.symm s)
  refine ⟨φ t, hmap t ht, hu.map φ, ?_⟩
  have := hmap _ hst
  rwa [map_mul, RingEquiv.apply_symm_apply] at this

theorem isAlgClosedNontrivialCountableValued_of (e : k ≃+* k') (ι : K →+* K') (he : ∀ a, ι (algebraMap k K a) = algebraMap k' K' (e a))
    {v : Valuation K ℝ≥0} {v' : Valuation K' ℝ≥0} (hv : ∀ x, v' (ι x) = v x)
    (hG : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (v.comap (algebraMap k K))) : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (v'.comap (algebraMap k' K')) := by
  obtain ⟨h1, ⟨t, ht0, ht1⟩, h3⟩ := hG
  refine ⟨IsAlgClosed.of_ringEquiv k k' e, ⟨e t, by rw [comap_eq e ι he hv]; exact ht0,
    by rw [comap_eq e ι he hv]; exact ht1⟩, h3.mono ?_⟩
  rintro _ ⟨c, rfl⟩
  exact ⟨e.symm c, by rw [← comap_eq e ι he hv, RingEquiv.apply_symm_apply]⟩

end
end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarEqualityTransfer
