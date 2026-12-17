import Desingularization.WeakFactorization.ToricTowers.TowerHypotheses
import Desingularization.WeakFactorization.ToricTowers.PresentationOfTest
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mul_mem_span_of_forall {R : Subalgebra k K} {S S' : Set K} (c : K) {f : K} (hf : f ∈ _root_.Desingularization.LogRegularModels.spanIn R S)
    (h : ∀ s ∈ S, c * s ∈ _root_.Desingularization.LogRegularModels.spanIn R S') : c * f ∈ _root_.Desingularization.LogRegularModels.spanIn R S' := by
  simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hf h ⊢
  induction hf using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

theorem eq_zero_of_mem_span_zero {R : Subalgebra k K} {S : Set K} (h : ∀ s ∈ S, s = 0) : ∀ f ∈ _root_.Desingularization.LogRegularModels.spanIn R S, f = 0 := by
  intro f hf
  simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rfl
  | add x y _ _ hx hy => rw [hx, hy, add_zero]
  | smul r x _ hx => rw [hx, smul_zero]

theorem eq_zero_of_mem_mulIdeal_left {I J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : ∀ f ∈ I R, f = 0) :
    ∀ f ∈ Desingularization.SemistableReduction.BallPresentations.mulIdeal I J R, f = 0 := by
  intro f hf
  unfold Desingularization.SemistableReduction.BallPresentations.mulIdeal at hf
  refine eq_zero_of_mem_span_zero ?_ f hf
  rintro s ⟨a, ha, b, _, rfl⟩
  rw [h a ha, zero_mul]

theorem eq_zero_of_mem_mulIdeal_right {I J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : ∀ f ∈ J R, f = 0) :
    ∀ f ∈ Desingularization.SemistableReduction.BallPresentations.mulIdeal I J R, f = 0 := by
  intro f hf
  unfold Desingularization.SemistableReduction.BallPresentations.mulIdeal at hf
  refine eq_zero_of_mem_span_zero ?_ f hf
  rintro s ⟨a, _, b, hb, rfl⟩
  rw [h b hb, mul_zero]

end

private theorem mem_spanIn_of_mem' {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {S : Set K} {x : K}
    (hx : x ∈ S) : x ∈ _root_.Desingularization.LogRegularModels.spanIn R S := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  exact Submodule.subset_span hx

private theorem spanIn_subset_spanIn_of_subset' {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K}
    {S S' : Set K} (h : S ⊆ _root_.Desingularization.LogRegularModels.spanIn R S') :
    _root_.Desingularization.LogRegularModels.spanIn R S ⊆ _root_.Desingularization.LogRegularModels.spanIn R S' := by
  unfold _root_.Desingularization.LogRegularModels.spanIn at h ⊢
  intro x hx
  exact (Submodule.span_le.mpr h) hx

private theorem image_exponentVectors_center' {k K : Type u} [Field k] [Field K] [Algebra k K] {X : ToricChart k K}
    (T : ToricBasis X) (A : Finset T.UnitIndex) (io : Option (Fin T.numCoords)) :
    X.monomial '' T.exponentVectors '' ↑((Finset.map ⟨fun j => Sum.inr (Sum.inl j), fun a b h => by simpa using h⟩ A ∪
      io.elim ∅ fun i => {Sum.inl i} : Finset (Fin T.numCoords ⊕ T.UnitIndex ⊕ Fin T.numExtra))) = T.unit '' ↑A ∪ io.elim ∅ fun i => {T.coordinate i} := by
  rw [Set.image_image, Finset.coe_union, Set.image_union, Finset.coe_map, Set.image_image]
  refine congrArg₂ (fun A B : Set K => A ∪ B) rfl ?_
  cases io
  · simp
  · simp [ToricBasis.coordinate]

theorem key_lemma_at_points_of_coordinates (k : Type u) [Field k] [PerfectField k] (hPC : KeyConditionOfPresentationCenter k) : KeyConditionAtPoint k := by
  classical
  intro K _ _ X N sg R D C T cf Λ Sg w hX hR hN hsg hSΛ hΛ _hDR hlog hne _hC1 hcoord
  obtain ⟨Pp, ex, ey, hex, hey⟩ :=
    leading_monomial_presentation_of_test k K X N sg R D (coefficientIdeal X cf.coefficient Sg w) T hX hR hlog hne
  have hpres := Pp.presentation_eq
  have hmono : ∀ b : Fin Pp.coordinates.r → ℕ,
      MonomialTowers.monomial Pp.coordinates b = ∏ l, T.coordinate l ^ b (ex.symm l) := by
    intro b
    unfold MonomialTowers.monomial
    rw [← Equiv.prod_comp ex (fun l => T.coordinate l ^ b (ex.symm l))]
    simp [hex]
  rcases hcoord Pp with ⟨i, i', _hii, hCR⟩ | ⟨hCR', hsubI⟩
  · 
    refine ⟨{Sum.inl (ex i), Sum.inl (ex i')}, ⟨⟨_, Finset.mem_insert_self _ _⟩, ?_, ?_⟩, ?_⟩
    · intro l hl l' hll'
      subst hll'
      simp at hl
    · rw [hCR, hex i, hex i']
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
      rfl
    · intro j hj
      simp at hj
  · 
    have hCnz : ¬ ∀ f ∈ C R, f = 0 := by
      intro h0
      obtain ⟨e, he, hne0⟩ := hne
      exact hne0 (eq_zero_of_mem_mulIdeal_left h0 e (hsubI he))
    have hHnz : ¬ ∀ f ∈ MonomialTowers.monomialHull D (coefficientIdeal X cf.coefficient Sg w) R, f = 0 := by
      intro h0
      obtain ⟨e, he, hne0⟩ := hne
      exact hne0 (eq_zero_of_mem_mulIdeal_right h0 e (hsubI he))
    let A : Finset T.UnitIndex := (Finset.univ.filter (fun j => _root_.Desingularization.LogRegularModels.spanIn R
      (MonomialTowers.monomial Pp.coordinates '' Pp.size j) = MonomialTowers.monomialHull D (coefficientIdeal X cf.coefficient Sg w) R)).map ey.toEmbedding
    have hA : ∀ j, j ∈ A ↔ ∃ j', _root_.Desingularization.LogRegularModels.spanIn R
        (MonomialTowers.monomial Pp.coordinates '' Pp.size j') = MonomialTowers.monomialHull D (coefficientIdeal X cf.coefficient Sg w) R ∧ ey j' = j := by
      intro j
      simp only [A, Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        exact ⟨ey.symm j, h, by simp⟩
      · rintro ⟨j', h, rfl⟩
        simpa using h
    have hYA : (fun j => Pp.coordinates.y (Pp.unit j)) '' {j | _root_.Desingularization.LogRegularModels.spanIn R
        (MonomialTowers.monomial Pp.coordinates '' Pp.size j) =
          MonomialTowers.monomialHull D (coefficientIdeal X cf.coefficient Sg w) R} = T.unit '' ↑A := by
      ext x
      constructor
      · rintro ⟨j', hj', rfl⟩
        exact ⟨ey j', (hA _).2 ⟨j', hj', rfl⟩, (hey j').symm⟩
      · rintro ⟨j, hj, rfl⟩
        obtain ⟨j', hj', rfl⟩ := (hA j).1 hj
        exact ⟨j', hj', hey j'⟩
    have key : ∀ io : Option (Fin T.numCoords),
        C R = _root_.Desingularization.LogRegularModels.spanIn R (T.unit '' ↑A ∪ io.elim ∅ fun i => {T.coordinate i}) →
        (A.Nonempty ∨ io.isSome) →
        ∃ Tc, CoordinatesWithCenter T.toToricBasis Tc C R ∧ KeyCondition T.toToricBasis Tc := by
      intro io hCio hne'
      refine ⟨Finset.map ⟨fun j => Sum.inr (Sum.inl j), fun a b h => by simpa using h⟩ A ∪
        io.elim ∅ fun i => {Sum.inl i}, ⟨?_, ?_, ?_⟩, ?_⟩
      · rcases hne' with ⟨j, hj⟩ | hio
        · exact ⟨_, Finset.mem_union_left _ (Finset.mem_map_of_mem _ hj)⟩
        · obtain ⟨i, rfl⟩ := Option.isSome_iff_exists.mp hio
          exact ⟨Sum.inl i, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
      · intro l hl l' hll'
        subst hll'
        cases io <;> simp at hl <;> (obtain ⟨a, b, -, h⟩ := hl; cases h)
      · rw [hCio, image_exponentVectors_center']
      · by_cases hAne : A.Nonempty
        · obtain ⟨j, hj⟩ := hAne
          obtain ⟨j₀, hj₀, -⟩ := (hA j).1 hj
          let G : Set (Fin T.numCoords → ℕ) := {a | (fun i => a (ex i)) ∈ Pp.size j₀}
          have hGmono : ∀ b ∈ Pp.size j₀, (fun l => b (ex.symm l)) ∈ G ∧
              MonomialTowers.monomial Pp.coordinates b = ∏ l, T.coordinate l ^ (fun l => b (ex.symm l)) l :=
            fun b hb => ⟨by simpa [G] using hb, hmono b⟩
          have hGmono' : ∀ a : Fin T.numCoords → ℕ,
              ∏ l, T.coordinate l ^ a l = MonomialTowers.monomial Pp.coordinates (fun i => a (ex i)) := by
            intro a
            rw [hmono]
            simp
          refine hPC K X N sg R D C T cf Λ Sg w A io G hX hN hsg hSΛ hΛ ?_ ?_ ?_ hCio
          · rcases (Pp.size j₀).eq_empty_or_nonempty with hemp | ⟨b, hb⟩
            · exfalso
              apply hHnz
              rw [← hj₀, hemp, Set.image_empty]
              exact eq_zero_of_mem_span_zero (by simp)
            · exact ⟨_, (hGmono b hb).1⟩
          · intro j' hj' a ha
            obtain ⟨j₁, hj₁, rfl⟩ := (hA j').1 hj'
            rw [← hey j₁, hGmono' a, mul_comm, hpres]
            have hm : MonomialTowers.monomial Pp.coordinates (fun i => a (ex i)) ∈
                _root_.Desingularization.LogRegularModels.spanIn R (MonomialTowers.monomial Pp.coordinates '' Pp.size j₁) := by
              rw [hj₁, ← hj₀]
              exact mem_spanIn_of_mem' (Set.mem_image_of_mem _ ha)
            refine mul_mem_span_of_forall _ hm ?_
            rintro s ⟨b, hb, rfl⟩
            apply mem_spanIn_of_mem'
            exact Or.inr (Set.mem_iUnion.mpr ⟨j₁, b, hb, mul_comm _ _⟩)
          · refine hsubI.trans ?_
            unfold Desingularization.SemistableReduction.BallPresentations.mulIdeal
            apply spanIn_subset_spanIn_of_subset'
            rintro f ⟨g, hg, h, hh, rfl⟩
            rw [← hj₀] at hh
            refine mul_mem_span_of_forall g hh ?_
            rintro s ⟨b, hb, rfl⟩
            exact mem_spanIn_of_mem' ⟨g, hg, _, (hGmono b hb).1, by rw [(hGmono b hb).2]⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hAne
          intro j hj
          cases io <;> simp [hAne] at hj
    rcases hCR' with hCR | ⟨i, hCR⟩
    · refine key none (by rw [hCR, hYA]; simp) (Or.inl ?_)
      by_contra hAe
      rw [Finset.not_nonempty_iff_eq_empty] at hAe
      apply hCnz
      rw [hCR, hYA, hAe]
      exact eq_zero_of_mem_span_zero (by simp)
    · refine key (some (ex i)) ?_ (Or.inr rfl)
      rw [hCR, hYA, hex i]
      show _ = _root_.Desingularization.LogRegularModels.spanIn R (T.unit '' ↑A ∪ {T.coordinate (ex i)})
      rw [Set.insert_eq, Set.union_comm]

end Desingularization.WeakFactorization.ToricTowers
