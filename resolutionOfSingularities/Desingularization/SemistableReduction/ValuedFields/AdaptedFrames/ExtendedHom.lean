import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.CompletionEmbedding
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TorsorAction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

open Topology Filter

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {K' : Subfield P}
  {L : Subring P}

lemma extendedHom_comp {d d' : K' →+* K'} (hd : IsIsomorphic (L := L) d) (hd' : IsIsomorphic (L := L) d')
    (hdd : ∀ k, d (d' k) = k) : (extensionHom hd).comp (extensionHom hd') = RingHom.id _ := by
  ext1 y
  rw [RingHom.comp_apply, RingHom.id_apply]
  refine isClosed_property (p := fun y => extensionHom hd (extensionHom hd' y) = y) denseRange_embedding ?_ (fun a => ?_) y
  · exact isClosed_eq ((continuous_extendedHom hd).comp (continuous_extendedHom hd')) continuous_id
  · apply Subtype.ext
    have h1 : extensionHom hd' (embedding K' L a) = embedding K' L ⟨FundamentalDomain L d' a.1, degreeHom_mem hd' a.2⟩ :=
      Subtype.ext (extendedHom_comp_embedding hd' a)
    show (extensionHom hd (extensionHom hd' (embedding K' L a)) : P) = a.1
    rw [h1, extendedHom_comp_embedding hd]
    exact degreeHom_comp hd hd' hdd a.2

noncomputable def extensionEquiv (d : K' ≃+* K') (hd : IsIsomorphic (L := L) (d : K' →+* K'))
    (hd' : IsIsomorphic (L := L) (d.symm : K' →+* K')) : actionClosure K' L ≃+* actionClosure K' L :=
  RingEquiv.ofRingHom (extensionHom hd) (extensionHom hd') (extendedHom_comp hd hd' fun k => d.apply_symm_apply k)
    (extendedHom_comp hd' hd fun k => d.symm_apply_apply k)

lemma norm_extendedHom {d : K' →+* K'} (hd : IsIsomorphic (L := L) d) (y : actionClosure K' L) :
    ‖(extensionHom hd y : P)‖ = ‖(y : P)‖ := norm_inverseMap hd y

lemma extendedHom_baseField {d : K' →+* K'} (hd : IsIsomorphic (L := L) d) (y : actionClosure K' L) (k : K') (hy : (y : P) = k) :
    (extensionHom hd y : P) = d k := by
  have hm : (k : P) ∈ Combination K' L := by
    rw [linearCombinations_eq_closure]
    exact Subring.subset_closure (Or.inl k.2)
  have hy' : y = embedding K' L ⟨k, hm⟩ := Subtype.ext hy
  rw [hy', extendedHom_comp_embedding hd]
  exact degreeHom_of_mem_baseField hd k

lemma extendedHom_extensionField {d : K' →+* K'} (hd : IsIsomorphic (L := L) d) (y : actionClosure K' L) (g : L) (hy : (y : P) = g) :
    (extensionHom hd y : P) = g := by
  have hm : (g : P) ∈ Combination K' L := by
    rw [linearCombinations_eq_closure]
    exact Subring.subset_closure (Or.inr g.2)
  have hy' : y = embedding K' L ⟨g, hm⟩ := Subtype.ext hy
  rw [hy', extendedHom_comp_embedding hd]
  exact degreeHom_of_mem_extensionField hd g

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P} {L : Subring P}

theorem hom_unique (A : Subring P) (hA : (A : Set P) = closure (Combination K' L : Set P)) (φ φ' : A →+* A)
    (hφ : ∀ y, ‖(φ y : P)‖ = ‖(y : P)‖) (hφ' : ∀ y, ‖(φ' y : P)‖ = ‖(y : P)‖)
    (hK : ∀ y : A, (y : P) ∈ K' → φ y = φ' y) (hL : ∀ y : A, (y : P) ∈ L → φ y = φ' y) : φ = φ' := by
  have hsub : ∀ x ∈ Combination K' L, x ∈ A := fun x hx => by
    rw [← SetLike.mem_coe, hA]
    exact subset_closure hx
  let e : Combination K' L → A := fun x => ⟨x.1, hsub _ x.2⟩
  have hden : DenseRange e := by
    intro y
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
    have hy : (y : P) ∈ closure (Combination K' L : Set P) := by
      rw [← hA]
      exact y.2
    refine closure_mono (fun x (hx : x ∈ (Combination K' L : Set P)) => ?_) hy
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
    rw [linearCombinations_eq_closure]
    exact Subring.subset_closure (Or.inl (c i).2))
  have hgm : ∀ i, ((g i : L) : P) ∈ A := fun i => hsub _ (by
    rw [linearCombinations_eq_closure]
    exact Subring.subset_closure (Or.inr (g i).2))
  have he : e ⟨_, ⟨ι, inferInstance, c, g, rfl⟩⟩ = ∑ i, (⟨_, hcm i⟩ : A) * ⟨_, hgm i⟩ := by
    apply Subtype.ext
    simp [e]
  show φ (e _) = φ' (e _)
  rw [he, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, hK _ (c i).2, hL _ (g i).2]

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TorsorAction
