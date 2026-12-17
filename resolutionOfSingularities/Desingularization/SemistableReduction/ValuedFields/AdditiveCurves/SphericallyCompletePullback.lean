import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.StabilityCriterion
open Polynomial IntermediateField

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves
namespace StabilizerClosure

theorem map_sphericallyComplete {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B] (g : A → B)
    (hg : ∀ x y, dist (g x) (g y) = dist x y) (hs : Function.Surjective g)
    (hA : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete A) : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete B := by
  intro S hne hpair
  set S' : Set (A × ℝ) := {q | (g q.1, q.2) ∈ S}
  obtain ⟨⟨b, r⟩, hbr⟩ := hne
  obtain ⟨a, rfl⟩ := hs b
  have hne' : S'.Nonempty := ⟨(a, r), hbr⟩
  have hpair' : ∀ q1 ∈ S', ∀ q2 ∈ S',
      (Metric.closedBall q1.1 q1.2 ∩ Metric.closedBall q2.1 q2.2).Nonempty := by
    intro q1 h1 q2 h2
    obtain ⟨c, hc1, hc2⟩ := hpair _ h1 _ h2
    obtain ⟨a', rfl⟩ := hs c
    refine ⟨a', ?_, ?_⟩
    · rw [Metric.mem_closedBall, ← hg]; exact hc1
    · rw [Metric.mem_closedBall, ← hg]; exact hc2
  obtain ⟨x, hx⟩ := hA S' hne' hpair'
  refine ⟨g x, ?_⟩
  rw [Set.mem_iInter₂] at hx ⊢
  rintro ⟨b', r'⟩ hq
  obtain ⟨a', rfl⟩ := hs b'
  have := hx (a', r') hq
  rw [Metric.mem_closedBall] at this ⊢
  rw [hg]; exact this

variable {M : Type u} [NormedField M] {Ω : Type u} [NormedField Ω] (ι : M →+* Ω)

attribute [local instance] Classical.propDecidable

noncomputable def pullbackPoint {e : ℕ} (K : Subfield M) (G : MvPolynomial (Fin e) Ω) : MvPolynomial (Fin e) M :=
  ∑ I ∈ G.support, MvPolynomial.monomial I
    (if h : G.coeff I ∈ K.map ι then (Subfield.mem_map.1 h).choose else 0)

theorem map_pullbackPolynomial {e : ℕ} (K : Subfield M) (G : MvPolynomial (Fin e) Ω) (hGK : ∀ I, G.coeff I ∈ K.map ι) :
    (∀ I, (pullbackPoint ι K G).coeff I ∈ K) ∧ MvPolynomial.map ι (pullbackPoint ι K G) = G := by
  classical
  have hc : ∀ I, (pullbackPoint ι K G).coeff I =
      if I ∈ G.support then (Subfield.mem_map.1 (hGK I)).choose else 0 := by
    intro I
    simp only [pullbackPoint, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs <;> simp_all
  refine ⟨fun I => ?_, MvPolynomial.ext _ _ fun I => ?_⟩
  · rw [hc]; split_ifs
    · exact (Subfield.mem_map.1 (hGK I)).choose_spec.1
    · exact K.zero_mem
  · rw [MvPolynomial.coeff_map, hc]
    split_ifs with h
    · exact (Subfield.mem_map.1 (hGK I)).choose_spec.2
    · rw [map_zero]; exact (MvPolynomial.notMem_support_iff.1 h).symm

theorem eval_map_algebraMap {e : ℕ} (s : Fin e → M) (G : MvPolynomial (Fin e) M) :
    MvPolynomial.eval (fun i => ι (s i)) (MvPolynomial.map ι G) = ι (MvPolynomial.eval s G) := by
  rw [MvPolynomial.eval_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_comp_left]
  rfl

end StabilizerClosure
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
