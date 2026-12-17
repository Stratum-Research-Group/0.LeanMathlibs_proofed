import Foliation.Curves.GaloisCharts.SaturationModuleLocalRings

set_option linter.style.haveILetI false

universe u

namespace Foliation.Curves.GaloisCharts

open Statement.CompleteModels

variable {k L : Type u} [Field k] [Field L] [Algebra k L] {E : Subalgebra k L} (δ : Derivation k L L)

lemma exists_derivation_ne_zero_of_hasFractionField (hfr : HasFractionField k E) (hδ : δ ≠ 0) : ∃ a ∈ E, δ a ≠ 0 := by
  by_contra h
  push Not at h
  apply hδ
  ext x
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hfr x
  rw [Derivation.leibniz_div, h a ha, h b hb]
  simp

lemma exists_uniform_denominator_saturation (hfg : E.FG) (hfr : HasFractionField k E) (hδ : δ ≠ 0) (Q : Ideal E) [hQ : Q.IsPrime] {c : L} (hc0 : c ≠ 0)
    (hc : ∀ j, MulDerivationMapsInto E δ j → j / c ∈ localizationSet k E Q) :
    ∃ e : E, e ∉ Q ∧ ∀ j, MulDerivationMapsInto E δ j → (e : L) * j / c ∈ E := by
  classical
  obtain ⟨a0, ha0, hd⟩ := exists_derivation_ne_zero_of_hasFractionField δ hfr hδ
  set d := δ a0 with hddef
  let I : Ideal E :=
    { carrier := {e : E | MulDerivationMapsInto E δ ((e : L) * d⁻¹)}
      add_mem' := by
        intro x y hx hy a ha
        have := Subalgebra.add_mem _ (hx a ha) (hy a ha)
        simp only [Set.mem_ofPred_eq, Subalgebra.coe_add] at *
        convert this using 1; ring
      zero_mem' := by intro a ha; simp
      smul_mem' := by
        intro r x hx a ha
        have := Subalgebra.mul_mem _ r.2 (hx a ha)
        simp only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul] at *
        convert this using 1; ring }
  haveI : IsNoetherianRing E := isNoetherianRing_of_fg hfg
  obtain ⟨t, ht⟩ := (IsNoetherian.noetherian I : I.FG)
  have hex : ∀ g : E, ∃ a s : E, g ∈ t → s ∉ Q ∧ (g : L) * d⁻¹ / c = (a : L) / (s : L) := by
    intro g
    by_cases hg : g ∈ t
    · have hgI : g ∈ I := by rw [← ht]; exact Ideal.subset_span hg
      obtain ⟨a, s, hs, he⟩ := hc _ hgI
      exact ⟨a, s, fun _ => ⟨hs, he⟩⟩
    · exact ⟨0, 0, fun h => absurd h hg⟩
  choose a s hs using hex
  refine ⟨∏ g ∈ t, s g, ?_, ?_⟩
  · rw [Ideal.IsPrime.prod_mem_iff]
    rintro ⟨g, hg, h⟩
    exact (hs g hg).1 h
  · intro j hj
    have hx : (⟨j * d, hj a0 ha0⟩ : E) ∈ Submodule.span E (t : Set E) := by
      rw [ht]
      show MulDerivationMapsInto E δ ((j * d) * d⁻¹)
      rwa [mul_assoc, mul_inv_cancel₀ hd, mul_one]
    have key : ∀ x ∈ Submodule.span E (t : Set E),
        ((∏ g ∈ t, s g : E) : L) * ((x : L) * d⁻¹) / c ∈ E := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem g hg =>
        rw [← Finset.mul_prod_erase t s hg, mul_div_assoc, (hs g hg).2]
        have hs0 := coe_ne_zero_of_notMem_prime (hs g hg).1
        have : ((s g * ∏ x ∈ t.erase g, s x : E) : L) * ((a g : L) / (s g : L)) =
            ((∏ x ∈ t.erase g, s x : E) : L) * (a g : L) := by
          push_cast; field_simp
        rw [this]
        exact Subalgebra.mul_mem _ (SetLike.coe_mem _) (SetLike.coe_mem _)
      | zero => simp
      | add x y _ _ hx hy =>
        have := Subalgebra.add_mem _ hx hy
        convert this using 1; push_cast; ring
      | smul r x _ hx =>
        have := Subalgebra.mul_mem _ r.2 hx
        convert this using 1
        simp only [smul_eq_mul, Subalgebra.coe_mul]; ring
    have := key _ hx
    simp only at this
    rwa [mul_assoc j, mul_inv_cancel₀ hd, mul_one] at this

lemma exists_saturation_generator_at_prime (hfg : E.FG) (P : Ideal E) [hP : P.IsPrime] {cP : L} (hcP0 : cP ≠ 0)
    (hcP : ∀ a ∈ localizationSet k E P, cP * δ a ∈ localizationSet k E P)
    (hmax : ∀ c' : L, (∀ a ∈ localizationSet k E P, c' * δ a ∈ localizationSet k E P) → c' / cP ∈ localizationSet k E P) :
    ∃ c : L, c ≠ 0 ∧ MulDerivationMapsInto E δ c ∧ ∀ j, MulDerivationMapsInto E δ j → j / c ∈ localizationSet k E P := by
  classical
  obtain ⟨t, ht⟩ := hfg
  have hex : ∀ x : L, ∃ a s : E, x ∈ t → s ∉ P ∧ cP * δ x = (a : L) / (s : L) := by
    intro x
    by_cases hx : x ∈ t
    · have hxE : x ∈ E := by rw [← ht]; exact Algebra.subset_adjoin hx
      obtain ⟨a, s, hs, he⟩ := hcP x (mem_localizationSet_of_mem P hxE)
      exact ⟨a, s, fun _ => ⟨hs, he⟩⟩
    · exact ⟨0, 0, fun h => absurd h hx⟩
  choose a s hs using hex
  have hS : (∏ x ∈ t, s x) ∉ P := by
    rw [Ideal.IsPrime.prod_mem_iff]
    rintro ⟨g, hg, h⟩
    exact (hs g hg).1 h
  have hS0 := coe_ne_zero_of_notMem_prime hS
  refine ⟨((∏ x ∈ t, s x : E) : L) * cP, mul_ne_zero hS0 hcP0, ?_, ?_⟩
  · refine mulDerivationMapsInto_of_adjoin δ (t : Set L) ht ?_
    intro x hx
    rw [mul_assoc, (hs x hx).2, ← Finset.mul_prod_erase t s hx]
    have hs0 := coe_ne_zero_of_notMem_prime (hs x hx).1
    have : ((s x * ∏ y ∈ t.erase x, s y : E) : L) * ((a x : L) / (s x : L)) =
        ((∏ y ∈ t.erase x, s y : E) : L) * (a x : L) := by
      push_cast; field_simp
    rw [this]
    exact Subalgebra.mul_mem _ (SetLike.coe_mem _) (SetLike.coe_mem _)
  · intro j hj
    have h1 := hmax j (fun a ha => mulDerivationMapsInto_localizationSet δ hj P ha)
    have : j / (((∏ x ∈ t, s x : E) : L) * cP) = (j / cP) * ((∏ x ∈ t, s x : E) : L)⁻¹ := by
      field_simp
    rw [this]
    exact mul_mem_localizationSet P h1 (inv_mem_localizationSet P hS)

lemma exists_separating_elements_maximal (S : Finset (Ideal E)) (hS : ∀ Q ∈ S, Q.IsMaximal) :
    ∃ ε : Ideal E → E, ∀ Q ∈ S, ε Q ∉ Q ∧ ∀ Q' ∈ S, Q' ≠ Q → ε Q ∈ Q' := by
  classical
  have hex : ∀ Q' Q : Ideal E, ∃ a : E, Q' ∈ S → Q ∈ S → Q' ≠ Q → a ∈ Q' ∧ a ∉ Q := by
    intro Q' Q
    by_cases h : Q' ∈ S ∧ Q ∈ S ∧ Q' ≠ Q
    · obtain ⟨h1, h2, h3⟩ := h
      have : ¬ Q' ≤ Q := fun hle => h3 ((hS Q' h1).eq_of_le (hS Q h2).ne_top hle)
      obtain ⟨a, ha, haQ⟩ := Set.not_subset.1 this
      exact ⟨a, fun _ _ _ => ⟨ha, haQ⟩⟩
    · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose a ha using hex
  refine ⟨fun Q => ∏ Q' ∈ S.erase Q, a Q' Q, fun Q hQ => ⟨?_, fun Q' hQ' hne => ?_⟩⟩
  · haveI := (hS Q hQ).isPrime
    rw [Ideal.IsPrime.prod_mem_iff]
    rintro ⟨Q', hQ', h⟩
    exact (ha Q' Q (Finset.mem_of_mem_erase hQ') hQ (Finset.ne_of_mem_erase hQ')).2 h
  · have hm : Q' ∈ S.erase Q := Finset.mem_erase.2 ⟨hne, hQ'⟩
    show ∏ Q'' ∈ S.erase Q, a Q'' Q ∈ Q'
    rw [← Finset.mul_prod_erase _ _ hm]
    exact Q'.mul_mem_right _ (ha Q' Q hQ' hQ hne).1

lemma sum_mul_not_mem_maximal (S : Finset (Ideal E)) (hS : ∀ Q ∈ S, Q.IsMaximal) (ε : Ideal E → E)
    (hε : ∀ Q ∈ S, ε Q ∉ Q ∧ ∀ Q' ∈ S, Q' ≠ Q → ε Q ∈ Q') (x : Ideal E → E) (hx : ∀ Q ∈ S, x Q ∉ Q) :
    ∀ Q ∈ S, ∑ Q' ∈ S, ε Q' * x Q' ∉ Q := by
  classical
  intro Q hQ hmem
  haveI := (hS Q hQ).isPrime
  rw [← Finset.add_sum_erase _ _ hQ] at hmem
  have hrest : ∑ Q' ∈ S.erase Q, ε Q' * x Q' ∈ Q := by
    refine Ideal.sum_mem _ fun Q' hQ' => Q.mul_mem_right _ ?_
    exact (hε Q' (Finset.mem_of_mem_erase hQ')).2 Q hQ (Finset.ne_of_mem_erase hQ').symm
  have := Q.sub_mem hmem hrest
  rw [add_sub_cancel_right] at this
  exact ((Ideal.IsPrime.mem_or_mem ‹_› this).elim (hε Q hQ).1 (hx Q hQ))

lemma sum_saturation_generators_combined (S : Finset (Ideal E)) (hS : ∀ Q ∈ S, Q.IsMaximal) (ε : Ideal E → E)
    (hε : ∀ Q ∈ S, ε Q ∉ Q ∧ ∀ Q' ∈ S, Q' ≠ Q → ε Q ∈ Q') (cQ : Ideal E → L)
    (hcQ : ∀ Q ∈ S, cQ Q ≠ 0 ∧ MulDerivationMapsInto E δ (cQ Q) ∧ ∀ j, MulDerivationMapsInto E δ j → j / cQ Q ∈ localizationSet k E Q) :
    MulDerivationMapsInto E δ (∑ Q ∈ S, (ε Q : L) * cQ Q) ∧ ∀ Q ∈ S, (∑ Q ∈ S, (ε Q : L) * cQ Q) ≠ 0 ∧
      ∀ j, MulDerivationMapsInto E δ j → j / (∑ Q ∈ S, (ε Q : L) * cQ Q) ∈ localizationSet k E Q := by
  classical
  refine ⟨fun a ha => ?_, fun Q hQ => ?_⟩
  · rw [Finset.sum_mul]
    refine Subalgebra.sum_mem _ fun Q hQ => ?_
    rw [mul_assoc]
    exact Subalgebra.mul_mem _ (ε Q).2 ((hcQ Q hQ).2.1 a ha)
  · haveI := (hS Q hQ).isPrime
    obtain ⟨hc0, -, hcg⟩ := hcQ Q hQ
    have hsplit : (∑ Q ∈ S, (ε Q : L) * cQ Q) / cQ Q =
        (ε Q : L) + ∑ Q' ∈ S.erase Q, (ε Q' : L) * (cQ Q' / cQ Q) := by
      rw [← Finset.add_sum_erase _ _ hQ, add_div, mul_div_assoc, div_self hc0, mul_one]
      congr 1
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => mul_div_assoc _ _ _
    have hm : ∑ Q' ∈ S.erase Q, (ε Q' : L) * (cQ Q' / cQ Q) ∈ localizationMaximalSet Q := by
      refine sum_mem_localizationMaximalSet Q _ _ fun Q' hQ' => mul_mem_localizationMaximalSet Q ?_ (hcg _ (hcQ Q' (Finset.mem_of_mem_erase hQ')).2.1)
      exact (hε Q' (Finset.mem_of_mem_erase hQ')).2 Q hQ (Finset.ne_of_mem_erase hQ').symm
    obtain ⟨hu0, hui⟩ := add_localizationMaximalSet_unit Q (hε Q hQ).1 hm
    rw [← hsplit] at hu0 hui
    have hcs0 : (∑ Q ∈ S, (ε Q : L) * cQ Q) ≠ 0 := fun h => hu0 (by rw [h, zero_div])
    refine ⟨hcs0, fun j hj => ?_⟩
    have : j / (∑ Q ∈ S, (ε Q : L) * cQ Q) = (j / cQ Q) * ((∑ Q ∈ S, (ε Q : L) * cQ Q) / cQ Q)⁻¹ := by
      rw [inv_div]; field_simp
    rw [this]
    exact mul_mem_localizationSet Q (hcg j hj) hui

end Foliation.Curves.GaloisCharts
