import Desingularization.LogResolution.OrthonormalFrames.CoeffFieldClosed
import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorRestrictionEssFiniteType
open scoped Topology
universe u
namespace Desingularization.LogResolution.DeckTransformations.ReductionRelations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

private theorem adjoin_toSubmodule_le_span_of_forall_mem_span (Kc : Subfield E) (A : Subring E) {d : ℕ} (b : Fin d → E)
    (hA : ∀ a ∈ A, a ∈ Submodule.span Kc (Set.range b)) :
    Subalgebra.toSubmodule (Algebra.adjoin Kc (A : Set E)) ≤ Submodule.span Kc (Set.range b) := by
  rw [Algebra.adjoin_eq_span, Submodule.span_le]
  intro x hx
  have h : Submonoid.closure (A : Set E) ≤ A.toSubmonoid := Submonoid.closure_le.2 (fun y hy => hy)
  exact hA x (h hx)

private theorem mem_span_of_mem_adjoin (Kc : Subfield E) (A : Subring E) {s : E}
    (hs : s ∈ Algebra.adjoin Kc (A : Set E)) : s ∈ Submodule.span Kc (A : Set E) := by
  have h1 : s ∈ Subalgebra.toSubmodule (Algebra.adjoin Kc (A : Set E)) := hs
  rw [Algebra.adjoin_eq_span] at h1
  refine Submodule.span_mono (fun a ha => ?_) h1
  have h : Submonoid.closure (A : Set E) ≤ A.toSubmonoid := Submonoid.closure_le.2 (fun y hy => hy)
  exact h ha

private theorem inv_mem_adjoin_of_forall_mem_span (Kc : Subfield E) (A : Subring E) {d : ℕ} (b : Fin d → E)
    (hA : ∀ a ∈ A, a ∈ Submodule.span Kc (Set.range b)) {z : E} (hz : z ∈ A) :
    z⁻¹ ∈ Algebra.adjoin Kc (A : Set E) := by
  haveI : FiniteDimensional Kc (Submodule.span Kc (Set.range b)) :=
    FiniteDimensional.span_of_finite Kc (Set.finite_range b)
  haveI h1 : FiniteDimensional Kc (Subalgebra.toSubmodule (Algebra.adjoin Kc (A : Set E))) :=
    Submodule.finiteDimensional_of_le (adjoin_toSubmodule_le_span_of_forall_mem_span Kc A b hA)
  haveI : FiniteDimensional Kc (Algebra.adjoin Kc (A : Set E)) :=
    Subalgebra.finiteDimensional_toSubmodule.1 h1
  have hzS : z ∈ Algebra.adjoin Kc (A : Set E) := Algebra.subset_adjoin hz
  have hint : IsIntegral Kc (⟨z, hzS⟩ : Algebra.adjoin Kc (A : Set E)) := Algebra.IsIntegral.isIntegral _
  have halg : IsAlgebraic Kc ((⟨z, hzS⟩ : Algebra.adjoin Kc (A : Set E)) : E) :=
    (hint.map (Algebra.adjoin Kc (A : Set E)).val).isAlgebraic
  exact Subalgebra.inv_mem_of_algebraic (Algebra.adjoin Kc (A : Set E)) halg

private theorem exists_mem_norm_sub_mul_lt_one (K' Kc : Subfield E) {m : ℕ} (w : Fin m → E)
    (hKc : (Kc : Set E) = closure (adjoinVariables K' w : Set E)) (hval : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r)
    (A : Subring E) (hK'A : ∀ c ∈ K', c ∈ A) (hwA : ∀ i, w i ∈ A) {d : ℕ} (b : Fin d → E)
    (hA : ∀ a ∈ A, a ∈ Submodule.span Kc (Set.range b))
    {x : E} (hx : x ∈ closure (Subfield.closure (A : Set E) : Set E)) :
    ∃ e ∈ A, ∃ t ∈ Kc, ‖t‖ = 1 ∧ ‖e - t * x‖ < 1 := by
  classical
  obtain ⟨f, hf, hxf⟩ := Metric.mem_closure_iff.1 hx 1 one_pos
  obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hf
  rw [Subring.closure_eq] at hy hz
  have hS : y / z ∈ Algebra.adjoin Kc (A : Set E) := by
    rw [div_eq_mul_inv]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin hy) (inv_mem_adjoin_of_forall_mem_span Kc A b hA hz)
  obtain ⟨n, c, g, hcg⟩ := Submodule.mem_span_set'.1 (mem_span_of_mem_adjoin Kc A hS)
  have hr : ∀ k, ∃ r ∈ adjoinVariables K' w, ‖(c k : E) - r‖ < 1 / (‖(g k : E)‖ + 1) := by
    intro k
    have hk : (c k : E) ∈ (Kc : Set E) := (c k).2
    rw [hKc] at hk
    obtain ⟨r, hrR, hd⟩ := Metric.mem_closure_iff.1 hk (1 / (‖(g k : E)‖ + 1))
      (div_pos one_pos (add_pos_of_nonneg_of_pos (norm_nonneg (g k : E)) one_pos))
    exact ⟨r, hrR, by rwa [dist_eq_norm] at hd⟩
  choose r hrR hrc using hr
  have hcg' : ∑ k, (c k : E) * (g k : E) = y / z := by
    rw [← hcg]; exact Finset.sum_congr rfl fun k _ => rfl
  set S' : Subring E := Subring.closure ((K' : Set E) ∪ Set.range w) with hS'
  have hRat : adjoinVariables K' w = Subfield.closure ((K' : Set E) ∪ Set.range w) := by
    rw [Subfield.closure_union, Subfield.closure_eq]; rfl
  have hS'A : ∀ q ∈ S', q ∈ A := fun q hq => by
    have : S' ≤ A := by
      rw [hS', Subring.closure_le]
      rintro x (hx | ⟨i, rfl⟩)
      · exact hK'A x hx
      · exact hwA i
    exact this hq
  have hS'R : ∀ q ∈ S', q ∈ adjoinVariables K' w := fun q hq => by
    rw [hRat]; exact Subfield.subring_closure_le _ hq
  have hrS' : ∀ k ∈ (Finset.univ : Finset (Fin n)), r k ∈ Subfield.closure (S' : Set E) := by
    intro k _
    have h1 : Subfield.closure ((K' : Set E) ∪ Set.range w) ≤ Subfield.closure (S' : Set E) :=
      Subfield.closure_mono Subring.subset_closure
    exact h1 (hRat ▸ hrR k)
  obtain ⟨D, hDS, hD0, hDr⟩ := Desingularization.LogResolution.DeckTransformations.ShiftedMonomials.exists_mul_mem_of_mem_subfieldClosure S' Finset.univ r hrS'
  obtain ⟨lam, hlamK, hlam⟩ := hval ‖D‖⁻¹ (inv_nonneg.2 (norm_nonneg _))
  have hK'R : K' ≤ adjoinVariables K' w := by unfold Desingularization.LogResolution.DeckTransformations.adjoinVariables; exact le_sup_left
  set t : E := lam * D with ht
  have ht1 : ‖t‖ = 1 := by rw [ht, norm_mul, hlam, inv_mul_cancel₀ (norm_ne_zero_iff.2 hD0)]
  have htR : t ∈ adjoinVariables K' w := (adjoinVariables K' w).mul_mem (hK'R hlamK) (hS'R _ hDS)
  have htKc : t ∈ Kc := by
    have : t ∈ (Kc : Set E) := by rw [hKc]; exact subset_closure htR
    exact this
  refine ⟨∑ k, (lam * (D * r k)) * (g k : E), ?_, t, htKc, ht1, ?_⟩
  · exact Subring.sum_mem _ fun k _ => A.mul_mem (A.mul_mem (hK'A _ hlamK)
      (hS'A _ (hDr k (Finset.mem_univ k)))) (g k).2
  · have e1 : ∑ k, (lam * (D * r k)) * (g k : E) - t * (y / z) =
        t * ∑ k, (r k - (c k : E)) * (g k : E) := by
      rw [← hcg', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ht]; ring
    have e2 : ∑ k, (lam * (D * r k)) * (g k : E) - t * x =
        (∑ k, (lam * (D * r k)) * (g k : E) - t * (y / z)) + t * (y / z - x) := by ring
    rw [e2, e1]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_mul, ht1, one_mul]
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; simp
      · haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        obtain ⟨k, -, hk⟩ := IsUltrametricDist.exists_norm_finsetSum_le (Finset.univ : Finset (Fin n))
          (fun k => (r k - (c k : E)) * (g k : E))
        refine lt_of_le_of_lt hk ?_
        rw [norm_mul, norm_sub_rev]
        have hg0 : 0 ≤ ‖(g k : E)‖ := norm_nonneg _
        calc ‖(c k : E) - r k‖ * ‖(g k : E)‖ ≤ 1 / (‖(g k : E)‖ + 1) * ‖(g k : E)‖ :=
              mul_le_mul_of_nonneg_right (hrc k).le hg0
          _ < 1 := by
              rw [div_mul_eq_mul_div, one_mul, div_lt_one (by linarith)]; linarith
    · rw [norm_mul, ht1, one_mul, norm_sub_rev, ← dist_eq_norm]; exact hxf

private theorem norm_coeff_le_norm_sum_of_norm_sub_mul_lt_one (Kc : Subfield E) {d : ℕ} (b e t : Fin d → E) (ht : ∀ i, t i ∈ Kc)
    (ht1 : ∀ i, ‖t i‖ = 1) (hlt : ∀ i, ‖e i - t i * b i‖ < 1)
    (horth : ∀ c : Fin d → E, (∀ i, c i ∈ Kc) → ∀ i, ‖c i‖ ≤ ‖∑ i', c i' * b i'‖) :
    ∀ c : Fin d → E, (∀ i, c i ∈ Kc) → ∀ i, ‖c i‖ ≤ ‖∑ i', c i' * e i'‖ := by
  intro c hc i
  set X := ∑ i', (c i' * t i') * b i' with hXdef
  set Y := ∑ i', c i' * (e i' - t i' * b i') with hYdef
  have hXY : ∑ i', c i' * e i' = X + Y := by
    rw [hXdef, hYdef, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i' _ => by ring
  have hX : ∀ i', ‖c i'‖ ≤ ‖X‖ := fun i' => by
    have h := horth (fun i => c i * t i) (fun i => Kc.mul_mem (hc i) (ht i)) i'
    rwa [norm_mul, ht1, mul_one] at h
  rw [hXY]
  by_cases hX0 : ‖X‖ = 0
  · have h := hX i
    rw [hX0] at h
    exact h.trans (norm_nonneg _)
  · have hXpos : 0 < ‖X‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hX0)
    have hY : ‖Y‖ < ‖X‖ := by
      haveI : Nonempty (Fin d) := ⟨i⟩
      obtain ⟨j, -, hj⟩ := IsUltrametricDist.exists_norm_finsetSum_le (Finset.univ : Finset (Fin d))
        (fun i' => c i' * (e i' - t i' * b i'))
      refine lt_of_le_of_lt hj ?_
      rw [norm_mul]
      by_cases hcj : ‖c j‖ = 0
      · rw [hcj, zero_mul]; exact hXpos
      · calc ‖c j‖ * ‖e j - t j * b j‖ < ‖c j‖ * 1 :=
              mul_lt_mul_of_pos_left (hlt j) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hcj))
          _ = ‖c j‖ := mul_one _
          _ ≤ ‖X‖ := hX j
    have h2 := IsUltrametricDist.norm_add_le_max (X + Y) (-Y)
    rw [add_neg_cancel_right, norm_neg] at h2
    have h3 : ‖X‖ ≤ ‖X + Y‖ := by
      rcases le_max_iff.1 h2 with h | h
      · exact h
      · exact absurd h (not_le.2 hY)
    exact (hX i).trans h3

private theorem span_le_span_of_norm_coeff_le (Kc : Subfield E) {d : ℕ} (b e : Fin d → E)
    (hle : ∀ i, e i ∈ Submodule.span Kc (Set.range b))
    (horth : ∀ c : Fin d → E, (∀ i, c i ∈ Kc) → ∀ i, ‖c i‖ ≤ ‖∑ i', c i' * e i'‖) :
    Submodule.span Kc (Set.range b) ≤ Submodule.span Kc (Set.range e) := by
  have hli : LinearIndependent Kc e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := horth (fun i => (g i : E)) (fun i => (g i).2) i
    have h0 : ∑ i', (g i' : E) * e i' = 0 := by
      rw [← hg]; exact Finset.sum_congr rfl fun i' _ => rfl
    rw [h0, norm_zero] at h
    exact Subtype.ext (norm_le_zero_iff.1 h)
  have hU : Submodule.span Kc (Set.range e) ≤ Submodule.span Kc (Set.range b) :=
    Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hle i)
  haveI : FiniteDimensional Kc (Submodule.span Kc (Set.range b)) :=
    FiniteDimensional.span_of_finite Kc (Set.finite_range b)
  have h1 := finrank_span_eq_card hli
  have h2 := finrank_range_le_card (R := Kc) b
  exact (Submodule.eq_of_le_of_finrank_le hU (by rw [h1]; exact h2)).ge

theorem exists_orthogonal_family_mem_subring_of_basis {E : Type u} [NormedField E] [IsUltrametricDist E]
    (K' Kc : Subfield E) {m : ℕ} (w : Fin m → E) (hKc : (Kc : Set E) = closure (adjoinVariables K' w : Set E))
    (hval : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r)
    (A : Subring E) (hK'A : ∀ c ∈ K', c ∈ A) (hwA : ∀ i, w i ∈ A)
    {d : ℕ} (b : Fin d → E) (hb1 : ∀ i, ‖b i‖ = 1)
    (hbF : ∀ i, b i ∈ closure (Subfield.closure (A : Set E) : Set E))
    (horth : ∀ c : Fin d → E, (∀ i, c i ∈ Kc) → ∀ i, ‖c i‖ ≤ ‖∑ i', c i' * b i'‖)
    (hspan : ∀ a ∈ closure (Subfield.closure (A : Set E) : Set E), ∃ c : Fin d → E, (∀ i, c i ∈ Kc) ∧
      a = ∑ i, c i * b i) :
    ∃ e : Fin d → E, (∀ i, e i ∈ A ∧ ‖e i‖ ≤ 1) ∧
      (∀ c : Fin d → E, (∀ i, c i ∈ Kc) → ∀ i, ‖c i‖ ≤ ‖∑ i', c i' * e i'‖) ∧
      ∀ y ∈ closure (A : Set E), y ∈ Submodule.span Kc (Set.range e) := by
  classical
  have hAF : ∀ a ∈ A, a ∈ closure (Subfield.closure (A : Set E) : Set E) := fun a ha =>
    subset_closure (Subfield.subset_closure ha)
  have hspanB : ∀ a ∈ closure (Subfield.closure (A : Set E) : Set E),
      a ∈ Submodule.span Kc (Set.range b) := by
    intro a ha
    obtain ⟨c, hc, rfl⟩ := hspan a ha
    refine Submodule.sum_mem _ fun i _ => ?_
    have : c i * b i = (⟨c i, hc i⟩ : Kc) • b i := rfl
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hA : ∀ a ∈ A, a ∈ Submodule.span Kc (Set.range b) := fun a ha => hspanB a (hAF a ha)
  choose e he t ht ht1 hlt using fun i => exists_mem_norm_sub_mul_lt_one K' Kc w hKc hval A hK'A hwA b hA (hbF i)
  have horthE := norm_coeff_le_norm_sum_of_norm_sub_mul_lt_one Kc b e t ht ht1 hlt horth
  refine ⟨e, fun i => ⟨he i, ?_⟩, horthE, fun y hy => ?_⟩
  · have h1 : ‖t i * b i‖ = 1 := by rw [norm_mul, ht1, hb1, one_mul]
    calc ‖e i‖ = ‖(e i - t i * b i) + t i * b i‖ := by rw [sub_add_cancel]
      _ ≤ max ‖e i - t i * b i‖ ‖t i * b i‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := max_le (hlt i).le h1.le
  · have hyF : y ∈ closure (Subfield.closure (A : Set E) : Set E) :=
      closure_mono (fun a ha => Subfield.subset_closure ha) hy
    exact span_le_span_of_norm_coeff_le Kc b e (fun i => hA _ (he i)) horthE (hspanB y hyF)

end
end Desingularization.LogResolution.DeckTransformations.ReductionRelations
