import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrobeniusTruncationAndPresentation
namespace Desingularization.FunctorialResolution.KaehlerRank.JetWeights
universe u

section

section

private lemma sub_sum_weight_component_mem {A K Γ : Type*} [DecidableEq Γ] [CommRing A] [CommRing K] [Algebra A K] (N : Γ → Submodule A K)
    (hind : iSupIndep N) (P : Submodule A K) (hP : P ≤ ⨆ a, (P ⊓ N a)) {ι : Type*} [Fintype ι] (v : ι → K)
    (wt : ι → Γ) (hv : ∀ i, v i ∈ N (wt i)) (γ : Γ) (x : K) (hx : x ∈ N γ) (t : ι → A)
    (h : x - ∑ i, t i • v i ∈ P) : x - ∑ i, (if wt i = γ then t i • v i else 0) ∈ P := by
  classical
  have hz := hP h
  rw [iSup_split_single _ γ] at hz
  obtain ⟨zγ, hzγ, z', hz', hzz⟩ := Submodule.mem_sup.1 hz
  have hle : (⨆ (a) (_ : a ≠ γ), P ⊓ N a) ≤ ⨆ (a) (_ : a ≠ γ), N a := iSup₂_mono fun a _ => inf_le_right
  have hz'W : z' ∈ ⨆ (a) (_ : a ≠ γ), N a := hle hz'
  have h1 : ∑ i, (if wt i = γ then t i • v i else 0) ∈ N γ := by
    refine Submodule.sum_mem _ fun i _ => ?_
    split_ifs with hi
    · rw [← hi]; exact Submodule.smul_mem _ _ (hv i)
    · exact zero_mem _
  have h2 : ∑ i, (if wt i = γ then 0 else t i • v i) ∈ ⨆ (a) (_ : a ≠ γ), N a := by
    refine Submodule.sum_mem _ fun i _ => ?_
    split_ifs with hi
    · exact zero_mem _
    · exact Submodule.mem_iSup_of_mem (wt i) (Submodule.mem_iSup_of_mem hi (Submodule.smul_mem _ _ (hv i)))
  have hsplit : ∑ i, t i • v i =
      ∑ i, (if wt i = γ then t i • v i else 0) + ∑ i, (if wt i = γ then 0 else t i • v i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have hG : x - ∑ i, (if wt i = γ then t i • v i else 0) - zγ =
      z' + ∑ i, (if wt i = γ then 0 else t i • v i) := by
    linear_combination hsplit - hzz
  have hmemN : x - ∑ i, (if wt i = γ then t i • v i else 0) - zγ ∈ N γ :=
    sub_mem (sub_mem hx h1) (Submodule.mem_inf.1 hzγ).2
  have hmemW : x - ∑ i, (if wt i = γ then t i • v i else 0) - zγ ∈ ⨆ (a) (_ : a ≠ γ), N a := by
    rw [hG]; exact add_mem hz'W h2
  have h0 := Submodule.disjoint_def.1 (hind γ) _ hmemN hmemW
  have he : x - ∑ i, (if wt i = γ then t i • v i else 0) = zγ := by linear_combination h0
  rw [he]
  exact (Submodule.mem_inf.1 hzγ).1

private lemma jet_component_mem_of_weight {k : Type u} [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
    {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {Γ : Type} {N : Γ → Submodule A K} (hS : _root_.Desingularization.FunctorialResolution.GoodSetups.SplitsAlong Q N) {q m : ℕ}
    {κ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m} {J : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)} {w : Fin J.rank → K} {wt : Fin J.rank → Γ}
    (hJ : Q.IsJetBasis q m κ J w) (hw : ∀ i, w i ∈ N (wt i)) (ν : ℕ × ℕ) (hν : ν.1 + ν.2 ≤ J.degreeBound) (x : K)
    (hxM : x ∈ Q.piece ν) (γ : Γ) (hxN : x ∈ N γ) (c : {l // J.degree l = ν} → _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)
    (hc : x - ∑ l, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ (c l)) • w l.1 ∈ Q.baseIdeal ^ m • Q.piece ν) (l : {l // J.degree l = ν}) (hl : c l ≠ 0) :
    wt l.1 = γ := by
  classical
  have hP : Q.baseIdeal ^ m • Q.piece ν ≤ ⨆ a, (Q.baseIdeal ^ m • Q.piece ν ⊓ N a) := by
    refine Submodule.smul_le.2 fun r hr y hy => ?_
    obtain ⟨s, yy, hyy, rfl⟩ := hS.2 ν y hy
    rw [Finset.smul_sum]
    exact Submodule.sum_mem _ fun a ha => Submodule.mem_iSup_of_mem a
      (Submodule.mem_inf.2 ⟨Submodule.smul_mem_smul hr (hyy a ha).1, Submodule.smul_mem _ r (hyy a ha).2⟩)
  have hwM : ∀ l : {l // J.degree l = ν}, w l.1 ∈ Q.piece ν := fun l =>
    Eq.subst (motive := fun μ => w l.1 ∈ Q.piece μ) l.2 (hJ.1 l.1)
  have h1 := sub_sum_weight_component_mem N hS.1 _ hP (fun l : {l // J.degree l = ν} => w l.1) (fun l => wt l.1) (fun l => hw l.1) γ x hxN
    (fun l => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ (c l))) hc
  have h0 : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift (Q.baseIdeal ^ m) (κ 0) ∈ Q.baseIdeal ^ m := by
    rw [map_zero]
    exact (Ideal.Quotient.eq_zero_iff_mem).1
      (Function.surjInv_eq (f := Ideal.Quotient.mk (Q.baseIdeal ^ m)) Ideal.Quotient.mk_surjective 0)
  have hc' : x - ∑ l, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ (if wt l.1 = γ then c l else 0)) • w l.1 ∈ Q.baseIdeal ^ m • Q.piece ν := by
    have e : x - ∑ l, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ (if wt l.1 = γ then c l else 0)) • w l.1 =
        (x - ∑ l : {l // J.degree l = ν}, (if wt l.1 = γ then _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ (c l)) • w l.1 else 0)) -
          ∑ l : {l // J.degree l = ν}, (if wt l.1 = γ then 0 else _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift (Q.baseIdeal ^ m) (κ 0) • w l.1) := by
      rw [sub_sub, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> simp
    rw [e]
    refine sub_mem h1 (Submodule.sum_mem _ fun l _ => ?_)
    split_ifs
    · exact zero_mem _
    · exact Submodule.smul_mem_smul h0 (hwM l)
  have hcc := ExistsUnique.unique (y₂ := fun (l : {l // J.degree l = ν}) => if wt l.1 = γ then c l else 0)
    (hJ.2.1 ν hν x hxM) hc hc'
  by_contra hne
  have := congrFun hcc l
  simp only [hne, if_false] at this
  exact hl this

private theorem jetWeights_of_splits_aux : _root_.Desingularization.FunctorialResolution.GoodSetups.JetWeightsOfSplitting.{u} := by
  intro k _ A K _ _ _ _ Q Γ _ N hS h1 hmul q m κ J w wt hJ hw
  refine ⟨fun i j l hij hc => ?_, fun l hu => ?_, fun i l hf => ?_⟩
  · exact jet_component_mem_of_weight hS hJ hw (J.degree i + J.degree j) hij (w i * w j) (Q.mul_mem_piece _ _ _ _ (hJ.1 i) (hJ.1 j)) _
      (hmul _ _ _ _ (hw i) (hw j)) (fun l => J.mulCoeff i j l.1) (hJ.2.2.1 i j hij) ⟨l, J.mulCoeff_degree i j l hc⟩ hc
  · exact jet_component_mem_of_weight hS hJ hw 0 (by simp) 1 Q.one_mem_piece 0 h1 (fun l => J.unitCoeff l.1) hJ.2.2.2.1 ⟨l, J.unitCoeff_degree l hu⟩ hu
  · obtain ⟨n, n', hi, hl⟩ := J.levelMap_degree i l hf
    have hν : (n + 1, n').1 + (n + 1, n').2 ≤ J.degreeBound := by
      have := J.degree_le i
      rw [hi] at this
      simp only at this ⊢
      omega
    have hxM : w i ∈ Q.piece (n + 1, n') := Q.piece_step n n' (by rw [← hi]; exact hJ.1 i)
    exact jet_component_mem_of_weight hS hJ hw (n + 1, n') hν (w i) hxM (wt i) (hw i) (fun l => J.levelMap i l.1) (hJ.2.2.2.2 i n n' hi)
      ⟨l, hl⟩ hf

end

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.jetWeights_of_splits : _root_.Desingularization.FunctorialResolution.GoodSetups.JetWeightsOfSplitting.{u} := jetWeights_of_splits_aux

end

end Desingularization.FunctorialResolution.KaehlerRank.JetWeights
