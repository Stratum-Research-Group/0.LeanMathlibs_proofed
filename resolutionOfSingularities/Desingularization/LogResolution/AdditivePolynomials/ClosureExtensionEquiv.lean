import Desingularization.LogResolution.AdditivePolynomials.CombinationClosure
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

open Topology Filter

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {K' : Subfield P}
  {L : Subring P}

lemma closureExtensionHom_comp {d d' : K' →+* K'} (hd : IsIsometricOnCombinations (L := L) d) (hd' : IsIsometricOnCombinations (L := L) d')
    (hdd : ∀ k, d (d' k) = k) : (closureExtensionHom hd).comp (closureExtensionHom hd') = RingHom.id _ := by
  ext1 y
  rw [RingHom.comp_apply, RingHom.id_apply]
  refine isClosed_property (p := fun y => closureExtensionHom hd (closureExtensionHom hd' y) = y) denseRange_toCombinationClosure ?_ (fun a => ?_) y
  · exact isClosed_eq ((continuous_closureExtensionHom hd).comp (continuous_closureExtensionHom hd')) continuous_id
  · apply Subtype.ext
    have h1 : closureExtensionHom hd' (toCombinationClosure K' L a) = toCombinationClosure K' L ⟨mapCoeffsOnCombination L d' a.1, mapCoeffsOnCombination_mem hd' a.2⟩ :=
      Subtype.ext (closureExtensionHom_toCombinationClosure hd' a)
    show (closureExtensionHom hd (closureExtensionHom hd' (toCombinationClosure K' L a)) : P) = a.1
    rw [h1, closureExtensionHom_toCombinationClosure hd]
    exact mapCoeffsOnCombination_mapCoeffsOnCombination hd hd' hdd a.2

noncomputable def closureExtensionEquiv (d : K' ≃+* K') (hd : IsIsometricOnCombinations (L := L) (d : K' →+* K'))
    (hd' : IsIsometricOnCombinations (L := L) (d.symm : K' →+* K')) : combinationClosure K' L ≃+* combinationClosure K' L :=
  RingEquiv.ofRingHom (closureExtensionHom hd) (closureExtensionHom hd') (closureExtensionHom_comp hd hd' fun k => d.apply_symm_apply k)
    (closureExtensionHom_comp hd' hd fun k => d.symm_apply_apply k)

lemma norm_closureExtensionHom {d : K' →+* K'} (hd : IsIsometricOnCombinations (L := L) d) (y : combinationClosure K' L) :
    ‖(closureExtensionHom hd y : P)‖ = ‖(y : P)‖ := norm_continuousExtension hd y

lemma closureExtensionHom_of_eq_scalar {d : K' →+* K'} (hd : IsIsometricOnCombinations (L := L) d) (y : combinationClosure K' L) (k : K') (hy : (y : P) = k) :
    (closureExtensionHom hd y : P) = d k := by
  have hm : (k : P) ∈ combinationSubring K' L := by
    rw [combinationSubring_eq_closure]
    exact Subring.subset_closure (Or.inl k.2)
  have hy' : y = toCombinationClosure K' L ⟨k, hm⟩ := Subtype.ext hy
  rw [hy', closureExtensionHom_toCombinationClosure hd]
  exact mapCoeffsOnCombination_coe_scalar hd k

lemma closureExtensionHom_of_eq_invariant {d : K' →+* K'} (hd : IsIsometricOnCombinations (L := L) d) (y : combinationClosure K' L) (g : L) (hy : (y : P) = g) :
    (closureExtensionHom hd y : P) = g := by
  have hm : (g : P) ∈ combinationSubring K' L := by
    rw [combinationSubring_eq_closure]
    exact Subring.subset_closure (Or.inr g.2)
  have hy' : y = toCombinationClosure K' L ⟨g, hm⟩ := Subtype.ext hy
  rw [hy', closureExtensionHom_toCombinationClosure hd]
  exact mapCoeffsOnCombination_coe_invariant hd g

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P} {L : Subring P}

theorem ringHom_ext_of_isometry (A : Subring P) (hA : (A : Set P) = closure (combinationSubring K' L : Set P)) (φ φ' : A →+* A)
    (hφ : ∀ y, ‖(φ y : P)‖ = ‖(y : P)‖) (hφ' : ∀ y, ‖(φ' y : P)‖ = ‖(y : P)‖)
    (hK : ∀ y : A, (y : P) ∈ K' → φ y = φ' y) (hL : ∀ y : A, (y : P) ∈ L → φ y = φ' y) : φ = φ' := by
  have hsub : ∀ x ∈ combinationSubring K' L, x ∈ A := fun x hx => by
    rw [← SetLike.mem_coe, hA]
    exact subset_closure hx
  let e : combinationSubring K' L → A := fun x => ⟨x.1, hsub _ x.2⟩
  have hden : DenseRange e := by
    intro y
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
    have hy : (y : P) ∈ closure (combinationSubring K' L : Set P) := by
      rw [← hA]
      exact y.2
    refine closure_mono (fun x (hx : x ∈ (combinationSubring K' L : Set P)) => ?_) hy
    exact ⟨e ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  have hc : ∀ ψ : A →+* A, (∀ y, ‖(ψ y : P)‖ = ‖(y : P)‖) → Continuous ψ := fun ψ hψ => by
    refine (Isometry.of_dist_eq fun x y => ?_).continuous
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have h1 := hψ (x - y)
    rw [map_sub] at h1
    simpa using h1
  ext1 y
  refine isClosed_property (p := fun y => φ y = φ' y) hden
    (isClosed_eq (hc φ hφ) (hc φ' hφ')) (fun a => ?_) y
  obtain ⟨x, hx⟩ := a
  obtain ⟨ι, _, c, g, rfl⟩ := hx
  have hcm : ∀ i, ((c i : K') : P) ∈ A := fun i => hsub _ (by
    rw [combinationSubring_eq_closure]
    exact Subring.subset_closure (Or.inl (c i).2))
  have hgm : ∀ i, ((g i : L) : P) ∈ A := fun i => hsub _ (by
    rw [combinationSubring_eq_closure]
    exact Subring.subset_closure (Or.inr (g i).2))
  have he : e ⟨_, ⟨ι, inferInstance, c, g, rfl⟩⟩ = ∑ i, (⟨_, hcm i⟩ : A) * ⟨_, hgm i⟩ := by
    apply Subtype.ext
    simp [e]
  show φ (e _) = φ' (e _)
  rw [he, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, hK _ (c i).2, hL _ (g i).2]

end
end Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
