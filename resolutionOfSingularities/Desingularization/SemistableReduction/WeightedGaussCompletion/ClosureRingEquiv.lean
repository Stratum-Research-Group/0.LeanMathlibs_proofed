import Desingularization.SemistableReduction.WeightedGaussCompletion.TopologicalClosure
open Filter Topology

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

variable {K : Type u} [NormedField K] [CompleteSpace K]

theorem exists_ringEquiv_topologicalClosure_extend (S : Subfield K) (γ : S ≃+* S) (hγ : ∀ x, ‖(γ x : K)‖ = ‖(x : K)‖) :
    ∃ E : topologicalClosure S ≃+* topologicalClosure S, Continuous E ∧ (∀ x, ‖(E x : K)‖ = ‖(x : K)‖) ∧
      ∀ a : S, (E (Subfield.inclusion (le_topologicalClosure S) a) : K) = γ a := by
  obtain ⟨F1, hc1, hn1, he1⟩ := exists_continuous_extension_topologicalClosure S γ.toRingHom hγ
  have hγ' : ∀ x, ‖(γ.symm x : K)‖ = ‖(x : K)‖ := fun x => by
    rw [← hγ (γ.symm x), RingEquiv.apply_symm_apply]
  obtain ⟨F2, hc2, hn2, he2⟩ := exists_continuous_extension_topologicalClosure S γ.symm.toRingHom hγ'
  have e1 : ∀ a : S, F1 (Subfield.inclusion (le_topologicalClosure S) a) =
      Subfield.inclusion (le_topologicalClosure S) (γ a) :=
    fun a => Subtype.ext (he1 a)
  have e2 : ∀ a : S, F2 (Subfield.inclusion (le_topologicalClosure S) a) =
      Subfield.inclusion (le_topologicalClosure S) (γ.symm a) :=
    fun a => Subtype.ext (he2 a)
  have h21 : (fun z => F2 (F1 z)) = id :=
    topologicalClosure_ext_of_continuous S (hc2.comp hc1) continuous_id fun a => by
      simp only [id, e1, e2, RingEquiv.symm_apply_apply]
  have h12 : (fun z => F1 (F2 z)) = id :=
    topologicalClosure_ext_of_continuous S (hc1.comp hc2) continuous_id fun a => by
      simp only [id, e1, e2, RingEquiv.apply_symm_apply]
  exact ⟨RingEquiv.ofRingHom F1 F2 (RingHom.ext fun z => congrFun h12 z)
    (RingHom.ext fun z => congrFun h21 z), hc1, hn1, he1⟩

theorem extension_mapsTo_closure (S T : Subfield K) (hTS : T ≤ S) (E : topologicalClosure S ≃+* topologicalClosure S) (hE : Continuous E)
    (γ : S ≃+* S) (he : ∀ a : S, (E (Subfield.inclusion (le_topologicalClosure S) a) : K) = γ a)
    (hγT : ∀ a : S, (a : K) ∈ T → (γ a : K) ∈ T) :
    ∀ z : topologicalClosure S, (z : K) ∈ closure (T : Set K) → (E z : K) ∈ closure (T : Set K) := by
  intro z hz
  set A : Set (topologicalClosure S) := {w | (w : K) ∈ T}
  have hzA : z ∈ closure A := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    refine closure_mono ?_ hz
    intro y hy
    exact ⟨⟨y, le_topologicalClosure S (hTS hy)⟩, hy, rfl⟩
  have hc : Continuous fun w : topologicalClosure S => (E w : K) := continuous_subtype_val.comp hE
  have hmem := (hc.continuousWithinAt (s := A)).mem_closure_image hzA
  refine closure_mono ?_ hmem
  rintro _ ⟨w, hw, rfl⟩
  have hwS : (w : K) ∈ S := hTS hw
  have hw' : w = Subfield.inclusion (le_topologicalClosure S) ⟨w, hwS⟩ := rfl
  change (E w : K) ∈ T
  rw [hw', he]
  exact hγT _ hw

variable [IsUltrametricDist K]

theorem norm_extension_sub_lt_one (S T : Subfield K) (hTS : T ≤ S) (E : topologicalClosure S ≃+* topologicalClosure S)
    (hn : ∀ x, ‖(E x : K)‖ = ‖(x : K)‖) (γ : S ≃+* S)
    (he : ∀ a : S, (E (Subfield.inclusion (le_topologicalClosure S) a) : K) = γ a)
    (hγT : ∀ a : S, (a : K) ∈ T → ‖(a : K)‖ ≤ 1 → ‖(γ a : K) - a‖ < 1) :
    ∀ z : topologicalClosure S, (z : K) ∈ closure (T : Set K) → ‖(z : K)‖ ≤ 1 → ‖(E z : K) - z‖ < 1 := by
  intro z hz hz1
  obtain ⟨a, haT, hza⟩ := Metric.mem_closure_iff.1 hz 1 one_pos
  rw [dist_eq_norm] at hza
  have ha1 : ‖a‖ ≤ 1 := by
    have hrw : a = (z : K) - ((z : K) - a) := by ring
    rw [hrw, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le hz1 (by rw [norm_neg]; exact hza.le))
  set a' : S := ⟨a, hTS haT⟩
  have hEa := he a'
  have hsub : ((E z : K) - E (Subfield.inclusion (le_topologicalClosure S) a')) =
      (E (z - Subfield.inclusion (le_topologicalClosure S) a') : K) := by
    rw [map_sub]; rfl
  have h1 : ‖(E z : K) - E (Subfield.inclusion (le_topologicalClosure S) a')‖ < 1 := by
    rw [hsub, hn]; exact hza
  have h2 : ‖(γ a' : K) - a‖ < 1 := hγT a' haT ha1
  have hdec : (E z : K) - z = ((E z : K) - E (Subfield.inclusion (le_topologicalClosure S) a')) +
      ((γ a' : K) - a) + (a - z) := by rw [hEa]; ring
  rw [hdec]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt
    (lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h1 h2)) ?_)
  rw [norm_sub_rev]
  exact hza

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
