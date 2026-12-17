import Desingularization.SemistableReduction.LevelSubgroups.CombinationClosure
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.AdmissibleAutomorphismAction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

open Topology Filter

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {K' : Subfield P}
  {L : Subring P}

lemma closureExtendRingHom_comp_of_inverse {d d' : K' →+* K'} (hd : IsIsometricOnCombinations (L := L) d) (hd' : IsIsometricOnCombinations (L := L) d')
    (hdd : ∀ k, d (d' k) = k) : (closureExtendRingHom hd).comp (closureExtendRingHom hd') = RingHom.id _ := by
  ext1 y
  rw [RingHom.comp_apply, RingHom.id_apply]
  refine isClosed_property (p := fun y => closureExtendRingHom hd (closureExtendRingHom hd' y) = y) denseRange_combinationToClosure ?_ (fun a => ?_) y
  · exact isClosed_eq ((continuous_closureExtendRingHom hd).comp (continuous_closureExtendRingHom hd')) continuous_id
  · apply Subtype.ext
    have h1 : closureExtendRingHom hd' (combinationToClosure K' L a) = combinationToClosure K' L ⟨mapCoeffsOnCombination L d' a.1, mapCoeffsOnCombination_mem hd' a.2⟩ :=
      Subtype.ext (closureExtendRingHom_combinationToClosure hd' a)
    show (closureExtendRingHom hd (closureExtendRingHom hd' (combinationToClosure K' L a)) : P) = a.1
    rw [h1, closureExtendRingHom_combinationToClosure hd]
    exact mapCoeffsOnCombination_mapCoeffsOnCombination_of_inverse hd hd' hdd a.2

noncomputable def closureExtendRingEquiv (d : K' ≃+* K') (hd : IsIsometricOnCombinations (L := L) (d : K' →+* K'))
    (hd' : IsIsometricOnCombinations (L := L) (d.symm : K' →+* K')) : combinationClosure K' L ≃+* combinationClosure K' L :=
  RingEquiv.ofRingHom (closureExtendRingHom hd) (closureExtendRingHom hd') (closureExtendRingHom_comp_of_inverse hd hd' fun k => d.apply_symm_apply k)
    (closureExtendRingHom_comp_of_inverse hd' hd fun k => d.symm_apply_apply k)

lemma norm_closureExtendRingHom {d : K' →+* K'} (hd : IsIsometricOnCombinations (L := L) d) (y : combinationClosure K' L) :
    ‖(closureExtendRingHom hd y : P)‖ = ‖(y : P)‖ := norm_closureExtend hd y

lemma closureExtendRingHom_of_coe_eq_left {d : K' →+* K'} (hd : IsIsometricOnCombinations (L := L) d) (y : combinationClosure K' L) (k : K') (hy : (y : P) = k) :
    (closureExtendRingHom hd y : P) = d k := by
  have hm : (k : P) ∈ combinationSubring K' L := by
    rw [combinationSubring_eq_closure]
    exact Subring.subset_closure (Or.inl k.2)
  have hy' : y = combinationToClosure K' L ⟨k, hm⟩ := Subtype.ext hy
  rw [hy', closureExtendRingHom_combinationToClosure hd]
  exact mapCoeffsOnCombination_coe_left hd k

lemma closureExtendRingHom_of_coe_eq_right {d : K' →+* K'} (hd : IsIsometricOnCombinations (L := L) d) (y : combinationClosure K' L) (g : L) (hy : (y : P) = g) :
    (closureExtendRingHom hd y : P) = g := by
  have hm : (g : P) ∈ combinationSubring K' L := by
    rw [combinationSubring_eq_closure]
    exact Subring.subset_closure (Or.inr g.2)
  have hy' : y = combinationToClosure K' L ⟨g, hm⟩ := Subtype.ext hy
  rw [hy', closureExtendRingHom_combinationToClosure hd]
  exact mapCoeffsOnCombination_coe_right hd g

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P} {L : Subring P}

theorem ringHom_eq_of_isometry_of_eqOn (A : Subring P) (hA : (A : Set P) = closure (combinationSubring K' L : Set P)) (φ φ' : A →+* A)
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
end Desingularization.SemistableReduction.AnalyticFrames.AdmissibleAutomorphismAction
