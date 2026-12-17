import Desingularization.SemistableReduction.SncBlowups.StandardEtaleOfRange
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsPreparedChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations
universe u

theorem fg_adjoin_range {k K : Type u} [Field k] [Field K] [Algebra k K] {ι : Type} [Fintype ι] (x : ι → K) :
    (Algebra.adjoin k (Set.range x)).FG := by
  classical
  have hr : Set.range x = ((Finset.univ.image x : Finset K) : Set K) := by simp
  rw [hr]
  exact Subalgebra.fg_adjoin_finset _

theorem exists_invariant_ball_and_isStandardEtale {k : Type u} [Field k] (hB : SubalgebraSpectrumProperties k) (hA : CoeffSpanProperties k) (hG : WeightedBoundProperties k) (hW : CarriedDeformationsSeparablyAlgebraic k) (hFS : ExistsSeparatingInvariantCoordinates k)
    (hFib : SmallFiberBallsInvariant k) (hBS : BallsAndStandardEtaleFormsExist k) {K : Type u} [Field K] [Algebra k K] {j : ℕ} {K₀ : IntermediateField k K}
    {χ : Fin j → K} {η : Desingularization.LogRegularModels.SeminormPoint k K} {A R₀ : Subalgebra k K} {P : List (LocalPresentation k K)} (hS : TorusInvariantData K₀ χ η A R₀ P) :
    ∃ (m e : ℕ) (q : Fin m → K) (v : Fin e → K) (B0 : SeriesAlgHom k K (Fin m ⊕ Fin e)) (r : ℝ) (A' : Subalgebra k K) (h0 : K),
      (∀ p ∈ P, ∀ a, p.τ (q a) = C (q a)) ∧ IsCoordinateBall k B0 (Sum.elim q v) (fun _ => false) ∧ 0 < r ∧
      IsInvariantUnderPolydisc η (Sum.elim (fun _ => 0) fun _ => r) B0 ∧ A ≤ A' ∧ A'.FG ∧ (∀ f ∈ A', η.v f ≤ 1) ∧
      IsStandardEtale (Sum.elim q v) A' h0 := by
  have hEss := essFiniteType_of_fg_of_isFrac hS.fg hS.frac
  obtain ⟨m, e, q, v, hsep, htr, hfixq, hq1, hv1, l, hl, hind⟩ := hFS P η hS.val hEss
  obtain ⟨ω, hω, hωm⟩ := hA.word_hom l
  have hR₀loc : IsLocalSubalgebra R₀ := (hB.spec_iff.1 hS.mem).1
  have he : (⇑ω) = (composeList l).τ := funext hω
  have hfixω : IsInvariantUnderUnitPolydisc η ω := by
    rw [he]
    exact hG.invariant_word l (fun p hp => (hS.fam p (hl p hp)).choose_spec.fixes_valuation)
  have hsepω : IsSeparableAlgebraic k ω := by
    rw [he]
    exact hW.word l (fun p hp => hW.car p.τ hR₀loc (hS.fam p (hl p hp)).choose_spec.frac p.id0
      (hS.fam p (hl p hp)).choose_spec.car)
  have hωq : ∀ a, ω (q a) = C (q a) := fun a => by
    rw [hω]
    exact composeList_expand_eq_C l (q a) (fun p hp => hfixq p (hl p hp) a)
  have hindω : AlgebraicIndependent K (fun a => ω (v a)) := by
    have h1 : (fun a => ω (v a)) = fun a => (composeList l).τ (v a) := funext fun a => hω _
    rw [h1]
    exact hind
  have hcard : Algebra.trdeg k K = ((Fintype.card (Fin m ⊕ Fin e) : ℕ) : Cardinal) := by
    rw [htr]
    simp
  obtain ⟨⟨B0, hB0⟩, hstd⟩ := hBS (Sum.elim q v) (fun _ => false) hsep hcard (fun _ h => by simp at h)
  have := (composeList l).fin
  obtain ⟨r, hr, hfr⟩ := hFib η ω m e q v B0 hS.val hωm hfixω hsepω hωq hindω hB0
  set A1 := A ⊔ Algebra.adjoin k (Set.range (Sum.elim q v)) with hA1
  have hA1fg : A1.FG := Subalgebra.FG.sup hS.fg (fg_adjoin_range _)
  have hAA1 : A ≤ A1 := le_sup_left
  have hxA1 : ∀ i, Sum.elim q v i ∈ A1 := fun i =>
    (le_sup_right : Algebra.adjoin k (Set.range (Sum.elim q v)) ≤ A1) (Algebra.subset_adjoin (Set.mem_range_self i))
  have hA1frac : SpansFractionField A1 := fun x => by
    obtain ⟨a, ha, b, hb, hb0, hx⟩ := hS.frac x
    exact ⟨a, hAA1 ha, b, hAA1 hb, hb0, hx⟩
  obtain ⟨A', h0, hA1A', hA'fg, hint, hstd'⟩ := hstd A1 hA1fg hA1frac hxA1
  have hAR₀ : A ≤ R₀ := (hB.spec_iff.1 hS.mem).2.1
  have hA1v : A1 ≤ valuationSubalgebra η hS.val := by
    refine sup_le (fun f hf => (hS.cen.2 f (hAR₀ hf)).1) (Algebra.adjoin_le ?_)
    rintro _ ⟨i, rfl⟩
    rcases i with a | a
    · exact hq1 a
    · exact hv1 a
  refine ⟨m, e, q, v, B0, r, A', h0, hfixq, hB0, hr, hfr, hAA1.trans hA1A', hA'fg, fun f hf => ?_, hstd'⟩
  exact apply_le_one_of_isIntegral hB hS.val (fun g hg => hA1v hg) (hint f hf)

end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsPreparedChart
