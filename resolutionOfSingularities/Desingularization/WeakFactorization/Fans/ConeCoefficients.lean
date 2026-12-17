import Desingularization.WeakFactorization.Fans.ProjectionDesingularizationProperties
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

variable {d : ℕ}

theorem exists_cone_coefficients {s : Finset (Fin d → ℤ)} {x : Fin d → ℚ} (hx : x ∈ rationalCone s) :
    ∃ c : (Fin d → ℤ) → ℚ, (∀ v, 0 ≤ c v) ∧ (∀ v ∉ s, c v = 0) ∧ x = ∑ v ∈ s, c v • toRatVec v := by
  obtain ⟨c, hc0, hx⟩ := hx
  refine ⟨fun v => if v ∈ s then c v else 0, ?_, ?_, ?_⟩
  · intro v
    by_cases hv : v ∈ s
    · simp only [hv, if_true]; exact hc0 v
    · simp only [hv, if_false]; exact le_refl 0
  · intro v hv
    simp only [hv, if_false]
  · rw [hx]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    simp only [hv, if_true]
    rfl

theorem sum_smul_cast_mem_cone {s : Finset (Fin d → ℤ)} {c : (Fin d → ℤ) → ℚ} (hc : ∀ v ∈ s, 0 ≤ c v) :
    ∑ v ∈ s, c v • toRatVec v ∈ rationalCone s := by
  refine ⟨fun v => if v ∈ s then c v else 0, ?_, ?_⟩
  · intro v
    by_cases hv : v ∈ s
    · simp only [hv, if_true]; exact hc v hv
    · simp only [hv, if_false]; exact le_refl 0
  · refine Finset.sum_congr rfl (fun v hv => ?_)
    simp only [hv, if_true]
    rfl

theorem cast_mem_cone_self {s : Finset (Fin d → ℤ)} {u : Fin d → ℤ} (hu : u ∈ s) : toRatVec u ∈ rationalCone s := by
  refine ⟨fun v => if v = u then 1 else 0, ?_, ?_⟩
  · intro v
    by_cases hv : v = u
    · simp only [hv, if_true]; exact zero_le_one
    · simp only [hv, if_false]; exact le_refl 0
  · have key : ∑ v ∈ s, (if v = u then (1 : ℚ) else 0) • (fun i => ((v i : ℤ) : ℚ)) = fun i => ((u i : ℤ) : ℚ) := by
      simp only [ite_smul, one_smul, zero_smul]
      rw [Finset.sum_ite_eq' s u]
      simp only [hu, if_true]
    exact key.symm

theorem coeff_eq_of_sum_eq_of_linearIndependent {s : Finset (Fin d → ℤ)}
    (hs : LinearIndependent ℚ (fun v : (s : Set (Fin d → ℤ)) => toRatVec (v : Fin d → ℤ)))
    {c c' : (Fin d → ℤ) → ℚ} (h : ∑ v ∈ s, c v • toRatVec v = ∑ v ∈ s, c' v • toRatVec v) : ∀ v ∈ s, c v = c' v := by
  intro v hv
  have hsum : ∑ w : (s : Set (Fin d → ℤ)), (c (w : Fin d → ℤ) - c' (w : Fin d → ℤ)) • toRatVec (w : Fin d → ℤ) = 0 := by
    have e : ∑ w : (s : Set (Fin d → ℤ)), (c (w : Fin d → ℤ) - c' (w : Fin d → ℤ)) • toRatVec (w : Fin d → ℤ)
        = ∑ w ∈ s, (c w - c' w) • toRatVec w :=
      Finset.sum_coe_sort s (fun w => (c w - c' w) • toRatVec w)
    rw [e]
    simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
  have key := (Fintype.linearIndependent_iff.mp hs) (fun w => c (w : Fin d → ℤ) - c' (w : Fin d → ℤ)) hsum ⟨v, hv⟩
  exact sub_eq_zero.mp key

def IsConeCoefficients (σ : Finset (Fin d → ℤ)) (x : Fin d → ℚ) (c : (Fin d → ℤ) → ℚ) : Prop :=
  (∀ v, 0 ≤ c v) ∧ (∀ v ∉ σ, c v = 0) ∧ x = ∑ v ∈ σ, c v • toRatVec v

theorem IsConeCoefficients.mem_cone {σ : Finset (Fin d → ℤ)} {x : Fin d → ℚ} {c : (Fin d → ℤ) → ℚ} (h : IsConeCoefficients σ x c) :
    x ∈ rationalCone σ := by
  exact ⟨c, h.1, h.2.2⟩

theorem IsConeCoefficients.mono {σ τ : Finset (Fin d → ℤ)} {x : Fin d → ℚ} {c : (Fin d → ℤ) → ℚ} (h : IsConeCoefficients σ x c)
    (hst : σ ⊆ τ) : IsConeCoefficients τ x c := by
  refine ⟨h.1, fun v hv => h.2.1 v (fun hvσ => hv (hst hvσ)), ?_⟩
  refine h.2.2.trans (Finset.sum_subset hst (fun v _ hv => ?_))
  rw [h.2.1 v hv, zero_smul]

theorem IsConeCoefficients.eq_of_linearIndependent {σ : Finset (Fin d → ℤ)} {x : Fin d → ℚ} {c c' : (Fin d → ℤ) → ℚ}
    (hs : LinearIndependent ℚ (fun v : (σ : Set (Fin d → ℤ)) => toRatVec (v : Fin d → ℤ)))
    (h : IsConeCoefficients σ x c) (h' : IsConeCoefficients σ x c') : c = c' := by
  funext v
  by_cases hv : v ∈ σ
  · exact coeff_eq_of_sum_eq_of_linearIndependent hs (h.2.2.symm.trans h'.2.2) v hv
  · rw [h.2.1 v hv, h'.2.1 v hv]

theorem SimplicialFan.coneCoefficients_unique (S : SimplicialFan d) {σ σ' : Finset (Fin d → ℤ)} {x : Fin d → ℚ} {c c' : (Fin d → ℤ) → ℚ}
    (hσ : σ ∈ S.cones) (hσ' : σ' ∈ S.cones) (h : IsConeCoefficients σ x c) (h' : IsConeCoefficients σ' x c') : c = c' := by
  have hx : x ∈ rationalCone (σ ∩ σ') := by
    rw [← S.cone_inter σ hσ σ' hσ']
    exact ⟨h.mem_cone, h'.mem_cone⟩
  obtain ⟨e, he⟩ := exists_cone_coefficients hx
  have he : IsConeCoefficients (σ ∩ σ') x e := he
  have h1 : c = e := h.eq_of_linearIndependent (S.linearIndependent σ hσ) (he.mono Finset.inter_subset_left)
  have h2 : c' = e := h'.eq_of_linearIndependent (S.linearIndependent σ' hσ') (he.mono Finset.inter_subset_right)
  rw [h1, h2]

theorem exists_isConeCoefficients {σ : Finset (Fin d → ℤ)} {x : Fin d → ℚ} (hx : x ∈ rationalCone σ) : ∃ c, IsConeCoefficients σ x c := by
  obtain ⟨c, hc⟩ := exists_cone_coefficients hx
  exact ⟨c, hc⟩

theorem InRelativeInterior.exists_pos_coefficients {τ : Finset (Fin d → ℤ)} {v : Fin d → ℤ} (h : InRelativeInterior τ v) :
    ∃ c : (Fin d → ℤ) → ℚ, IsConeCoefficients τ (toRatVec v) c ∧ ∀ u ∈ τ, 0 < c u := by
  obtain ⟨c, hpos, hv⟩ := h
  refine ⟨fun u => if u ∈ τ then c u else 0, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro u
    by_cases hu : u ∈ τ
    · simp only [hu, if_true]; exact le_of_lt (hpos u hu)
    · simp only [hu, if_false]; exact le_refl 0
  · intro u hu
    simp only [hu, if_false]
  · rw [hv]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    simp only [hu, if_true]
  · intro u hu
    simp only [hu, if_true]
    exact hpos u hu

theorem InRelativeInterior.mem_cone {τ : Finset (Fin d → ℤ)} {v : Fin d → ℤ} (h : InRelativeInterior τ v) : toRatVec v ∈ rationalCone τ := by
  obtain ⟨c, hc, -⟩ := h.exists_pos_coefficients
  exact hc.mem_cone

theorem SimplicialFan.subset_of_inRelativeInterior (S : SimplicialFan d) {τ ρ : Finset (Fin d → ℤ)} {v : Fin d → ℤ}
    (hτ : τ ∈ S.cones) (hρ : ρ ∈ S.cones) (hv : InRelativeInterior τ v) (hvρ : toRatVec v ∈ rationalCone ρ) : τ ⊆ ρ := by
  obtain ⟨c, hc, hpos⟩ := hv.exists_pos_coefficients
  have hx : toRatVec v ∈ rationalCone (τ ∩ ρ) := by
    rw [← S.cone_inter τ hτ ρ hρ]
    exact ⟨hc.mem_cone, hvρ⟩
  obtain ⟨e, he⟩ := exists_isConeCoefficients hx
  have hce : c = e := hc.eq_of_linearIndependent (S.linearIndependent τ hτ) (he.mono Finset.inter_subset_left)
  intro u hu
  by_contra huρ
  have hzero : e u = 0 := he.2.1 u (fun hmem => huρ (Finset.mem_inter.mp hmem).2)
  have hp := hpos u hu
  rw [hce, hzero] at hp
  exact lt_irrefl 0 hp

theorem SimplicialFan.not_mem_of_inRelativeInterior (S : SimplicialFan d) {τ ρ : Finset (Fin d → ℤ)} {v : Fin d → ℤ}
    (hτ : τ ∈ S.cones) (hρ : ρ ∈ S.cones) (hv : InRelativeInterior τ v) (hn : ¬ τ ⊆ ρ) : v ∉ ρ := by
  intro hvρ
  exact hn (S.subset_of_inRelativeInterior hτ hρ hv (cast_mem_cone_self hvρ))

end Desingularization.WeakFactorization.Fans
