import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.VanishingEvaluation
universe u

namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LinearIndependenceModulo

noncomputable section
open MvPolynomial Module Submodule

theorem sum_eq_sum_over_digits (p : ℕ) [Fact p.Prime] {E : Type u} [Field E] [CharP E p] {N : ℕ}
    (G : AddSubgroup (Fin N → E)) (hG : (G : Set (Fin N → E)).Infinite) :
    ∃ G₀ : AddSubgroup (Fin N → E), G₀ ≤ G ∧ (G₀ : Set (Fin N → E)).Finite ∧
    ∀ G₁ : AddSubgroup (Fin N → E), G₀ ≤ G₁ → G₁ ≤ G → (G₁ : Set (Fin N → E)).Finite →
      ∃ (m : ℕ) (χ : Fin m → Fin N → Polynomial E), 0 < m ∧
        (∀ l, ∀ z ∈ G₁, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.applyMap p (χ l) z = 0) ∧
        ∀ f : MvPolynomial (Fin N) E, (∀ z ∈ G, ∀ e ∈ G₁, eval (z + e) f = eval z f) →
          ∃! f' : MvPolynomial (Fin m) E, ∀ z ∈ G,
            eval z f = eval (fun l => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.applyMap p (χ l) z) f' := by
  classical
  obtain ⟨n, hn⟩ := exists_eventually_stable (E := E) p (zeroLocus G)
  obtain ⟨F, hF⟩ := exists_finset_separating (X := G) (V := linearForms (E := E) p (zeroLocus G) (n + 1))
    (fun g => (LinearMap.proj g : (G → E) →ₗ[E] E).comp (linearForms (E := E) p (zeroLocus G) (n + 1)).subtype)
    (fun x hx => Subtype.ext (funext hx))
  refine ⟨(spanPoints p G F).range, ?_, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact mem_span_points p G F t
  · rw [AddMonoidHom.coe_range]
    exact Set.finite_range _
  intro G₁ h01 h1G h1fin
  have hUF : ∀ x ∈ allIndices (E := E) p (zeroLocus G) ⊓ vanishingSubspace G G₁,
      x ^ p ∈ allIndices (E := E) p (zeroLocus G) ⊓ vanishingSubspace G G₁ :=
    fun x hx => mem_inf.2 ⟨pow_mem_allIndices p (zeroLocus G) (mem_inf.1 hx).1, fun g hg => by
      simp [(mem_inf.1 hx).2 g hg, zero_pow (Fact.out : p.Prime).ne_zero]⟩
  have hUL : ∀ x ∈ allIndices (E := E) p (zeroLocus G) ⊓ vanishingSubspace G G₁, ∃ e, x ∈ linearForms (E := E) p (zeroLocus G) e :=
    fun x hx => mem_adjoinAll_of_mem_level p (zeroLocus G) (mem_inf.1 hx).1
  have hU0 : (allIndices (E := E) p (zeroLocus G) ⊓ vanishingSubspace G G₁) ⊓ linearForms p (zeroLocus G) (n + 1) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨hxU, hxL⟩ := mem_inf.1 hx
    have := hF ⟨x, hxL⟩ (fun g hg => (mem_inf.1 hxU).2 g (h01 (point_mem_span_points p G F g hg)))
    exact (mem_bot E).2 (congrArg Subtype.val this)
  obtain ⟨m, χ, hχU, hχli, hUspan⟩ := exists_adapted_basis p (zeroLocus G) _ hUF hn hU0 hUL
  have hχA : ∀ l, χ l ∈ allIndices (E := E) p (zeroLocus G) := fun l => (mem_inf.1 (hχU l)).1
  choose χp hχp using fun l => mem_adjoinAll_evaluation p (zeroLocus G) (hχA l)
  have hχval : ∀ l (g : G), χ l g = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.applyMap p (χp l) (g : Fin N → E) := by
    intro l g
    rw [hχp l]
    exact evaluation_map p (Pi.evalAlgHom E (fun _ : G => E) g) (χp l) (zeroLocus G)
  refine ⟨m, χp, ?_, ?_, ?_⟩
  · by_contra hm
    obtain ⟨y, hyA, hyV, hy0⟩ := exists_ne_zero_mem_vanishingIdeal p G hG G₁ h1G h1fin
    have := hUspan (mem_inf.2 ⟨hyA, hyV⟩)
    have hm0 : m = 0 := by omega
    subst hm0
    rw [Set.range_eq_empty, span_empty] at this
    exact hy0 ((mem_bot E).1 this)
  · intro l e he
    have := (mem_inf.1 (hχU l)).2 ⟨e, h1G he⟩ he
    rw [hχval] at this
    exact this
  intro f hf
  obtain ⟨r, β, hβA, hAβ, hβli⟩ := exists_generator p G G₁ h1G h1fin
  have hUP : allIndices (E := E) p (zeroLocus G) ⊓ vanishingSubspace G G₁ ≤
      Subalgebra.toSubmodule (Algebra.adjoin E (Set.range χ)) :=
    hUspan.trans (span_le.2 (by
      rintro _ ⟨q, rfl⟩
      exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self q.1)) _))
  have hAPβ : ∀ a ∈ allIndices (E := E) p (zeroLocus G),
      a ∈ Subalgebra.toSubmodule (Algebra.adjoin E (Set.range χ)) ⊔ span E (Set.range β) :=
    fun a ha => sup_le_sup_right hUP _ (hAβ ha)
  have hβp : ∀ j, β j ^ p ∈
      Subalgebra.toSubmodule (Algebra.adjoin E (Set.range χ)) ⊔ span E (Set.range β) :=
    fun j => hAPβ _ (pow_mem_allIndices p (zeroLocus G) (hβA j))
  have hFt : aeval (zeroLocus G) f ∈
      Algebra.adjoin E (((Algebra.adjoin E (Set.range χ)) : Set (G → E)) ∪ Set.range β) := by
    have h1 : Algebra.adjoin E (Set.range (zeroLocus G)) ≤
        Algebra.adjoin E (((Algebra.adjoin E (Set.range χ)) : Set (G → E)) ∪ Set.range β) := by
      apply Algebra.adjoin_le
      rintro _ ⟨i, rfl⟩
      have hzi : zeroLocus G i ∈ allIndices (E := E) p (zeroLocus G) := subset_span ⟨(i, 0), by simp⟩
      obtain ⟨y, hy, w, hw, hyw⟩ := mem_sup.1 (hAPβ _ hzi)
      rw [← hyw]
      refine add_mem (Algebra.subset_adjoin (Or.inl hy)) ?_
      have hw' : w ∈ Subalgebra.toSubmodule (Algebra.adjoin E (Set.range β)) :=
        (Algebra.span_le_adjoin E _) hw
      exact Algebra.adjoin_mono Set.subset_union_right hw'
    apply h1
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨f, rfl⟩
  obtain ⟨x, hxP, hxF⟩ := monomialSpan_repr p _ β (adjoin_le_monomialSpan p _ β hβp hFt)
  have hinv : ∀ g e : G, (e : Fin N → E) ∈ G₁ → aeval (zeroLocus G) f (g + e) = aeval (zeroLocus G) f g := by
    intro g e he
    rw [aeval_groupPoint, aeval_groupPoint]
    exact hf _ g.2 _ he
  have hx0 := eval_eq_zero_of_vanishing p G G₁ h1G χ hχU β hβA hβli x hxP _ hxF hinv
  have hF0 : aeval (zeroLocus G) f = x 0 := by
    rw [hxF, Finset.sum_eq_single 0 (fun k _ hk => by rw [hx0 k hk, zero_mul]) (by simp)]
    simp [baseMonomial]
  obtain ⟨f', hf'⟩ : ∃ f', aeval χ f' = x 0 := by
    have := hxP 0
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    exact this
  have hval : ∀ (q : MvPolynomial (Fin m) E) (g : G),
      (aeval χ q) g = eval (fun l => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.applyMap p (χp l) (g : Fin N → E)) q := by
    intro q g
    rw [aeval_pi_apply]
    simp only [hχval]
  have hEvalEq : ∀ g : G, eval (g : Fin N → E) f =
      eval (fun l => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.applyMap p (χp l) (g : Fin N → E)) f' := by
    intro g
    have h1 := congrFun hF0 g
    rw [aeval_groupPoint] at h1
    rw [h1, ← hf', hval]
  refine ⟨f', fun w hw => hEvalEq ⟨w, hw⟩, fun f'' hf'' => ?_⟩
  have hpbw : ∀ J, LinearIndependent E (baseMonomial p (pointFamily p χ J)) := by
    intro J
    have hA : ∀ i, pointFamily p χ J i ∈ allIndices (E := E) p (zeroLocus G) :=
      fun i => pow_pow_mem_adjoinAll p G (hχA _) _
    let α : Fin (m * J) → (G →+ E) := fun i => toHom p G (hA i) G le_rfl
    have hα : (fun i => ⇑(α i)) = pointFamily p χ J := rfl
    have hind : LinearIndependent E (pointFamily p χ J) := by
      have := hχli.comp
        (fun i : Fin (m * J) => ((finProdFinEquiv.symm i).1, ((finProdFinEquiv.symm i).2 : ℕ)))
        (by
          intro i i' h
          simp only [Prod.mk.injEq] at h
          apply finProdFinEquiv.symm.injective
          exact Prod.ext h.1 (Fin.ext h.2))
      exact this
    have := orderedMonomials_group p α (by rw [hα]; exact hind)
    rw [hα] at this
    exact this
  have h2 : aeval χ (f'' - f') = 0 := by
    funext g
    rw [map_sub, Pi.sub_apply, hval, hval, ← hf'' g.1 g.2, hEvalEq g, sub_self]
    rfl
  exact sub_eq_zero.1 (algebraicIndependent_of_orderedMonomials p χ hpbw _ h2)

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LinearIndependenceModulo
