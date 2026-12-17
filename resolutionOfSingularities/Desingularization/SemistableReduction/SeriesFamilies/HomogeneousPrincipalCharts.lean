import Desingularization.SemistableReduction.SeriesFamilies.IdealOfSpanRadical
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.HomogeneousPrincipalCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

structure IsHomogeneousPrincipalChart {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (A₀ : Subalgebra k K) (g : K) : Prop where
  chart : Desingularization.LogRegularModels.IsAffineChart A₀
  inv : F.G.IsInvariant A₀
  sub : Desingularization.LogRegularModels.spec A₀ ⊆ F.X
  mem : g ∈ A₀
  ne : g ≠ 0
  hom : IsHomogeneous F.G g
  gen : ∀ R ∈ Desingularization.LogRegularModels.spec A₀, F.π R = Desingularization.LogRegularModels.spanIn R {g}

theorem isHomogeneous_div {j} (G : Desingularization.LogRegularModels.TorusGrading k K j) {a b : K} (ha : IsHomogeneous G a) (hb : IsHomogeneous G b) : IsHomogeneous G (a / b) := by
  obtain ⟨l, hl⟩ := ha
  obtain ⟨l', hl'⟩ := hb
  exact ⟨l + -l', by rw [div_eq_mul_inv]; exact G.mul _ _ _ _ hl (G.inv _ _ hl')⟩

theorem exists_isHomogeneousPrincipalChart_mem_spec (hB : SubalgebraSpectrumProperties k) (hI : CoherentIdealProperties k) (hG : GradingProperties k) {j} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (hP : IsPrincipalUniformizer F)
    {R : Subalgebra k K} (hR : R ∈ F.X) : ∃ A₀ g, IsHomogeneousPrincipalChart F A₀ g ∧ R ∈ Desingularization.LogRegularModels.spec A₀ := by
  obtain ⟨A, hA, hAi, hRA, hAX⟩ := F.inv R hR
  obtain ⟨S, hSf, ⟨hSA, hSg⟩, hSh, hS0, hSne⟩ := hI.inv_fin F.idl F.πinv hA hAi hAX
  obtain ⟨g0, hg0⟩ := hP R hR
  have hloc : IsLocalSubalgebra R := (hB.spec_iff.1 hRA).1
  have hπR := hSg R hRA
  have hg00 : g0 ≠ 0 := ne_zero_of_spanIn_eq_spanIn_singleton (hπR.symm.trans hg0)
    (by obtain ⟨f, hf⟩ := hSne; exact ⟨f, hf, hS0 f hf⟩)
  obtain ⟨t, htS, ht0, hSt⟩ := hB.gen_of_princ hloc hg00 (hπR.symm.trans hg0)
  set T : Set K := (fun s => s / t) '' S with hTdef
  have hTf : T.Finite := hSf.image _
  have hAR : A ≤ R := le_of_mem_spec hB hRA
  have hTR : T ⊆ R := by
    rintro _ ⟨s, hs, rfl⟩
    have : s ∈ Desingularization.LogRegularModels.spanIn R {t} := hSt ▸ Submodule.subset_span hs
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 this
    show s / t ∈ R
    rw [← ha, Subalgebra.smul_def, smul_eq_mul, mul_div_assoc, div_self ht0, mul_one]
    exact a.2
  have hBi : F.G.IsInvariant (Algebra.adjoin k ((A : Set K) ∪ T)) :=
    hG.adjoin hAi (by rintro _ ⟨s, hs, rfl⟩; exact isHomogeneous_div _ (hSh s hs) (hSh t htS))
  have hBfg : (Algebra.adjoin k ((A : Set K) ∪ T)).FG := by
    rw [Algebra.adjoin_union, Algebra.adjoin_eq]
    exact hA.1.sup (Subalgebra.fg_def.2 ⟨T, hTf, rfl⟩)
  have hBR : Algebra.adjoin k ((A : Set K) ∪ T) ≤ R := Algebra.adjoin_le (Set.union_subset hAR hTR)
  obtain ⟨f, hfA, hfh, hfu, hBf⟩ := hG.spread hAi hBi hBfg hRA hBR
  have hf0 : f ≠ 0 := hfu.2.1
  obtain ⟨hch, hsp⟩ := hB.away_chart hA hfA hf0
  refine ⟨away A f, t, ⟨hch, ?_, ?_, ?_, ht0, hSh t htS, ?_⟩, ?_⟩
  · exact hG.adjoin hAi (by rintro _ rfl; obtain ⟨l, hl⟩ := hfh; exact ⟨-l, F.G.inv _ _ hl⟩)
  · rw [hsp]
    exact fun R' hR' => hAX hR'.1
  · exact Algebra.subset_adjoin (Or.inl (hSA htS))
  · intro R' hR'
    have hR'A : R' ∈ Desingularization.LogRegularModels.spec A := by rw [hsp] at hR'; exact hR'.1
    rw [hSg R' hR'A]
    have hle : away A f ≤ R' := le_of_mem_spec hB hR'
    apply Set.Subset.antisymm
    · intro y hy
      refine (Submodule.span_le (p := Submodule.span R' {t})).2 ?_ hy
      intro s hs
      have hsT : s / t ∈ R' := hle (hBf (Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩)))
      exact Submodule.mem_span_singleton.2 ⟨⟨s / t, hsT⟩, by
        rw [Subalgebra.smul_def, smul_eq_mul]; exact div_mul_cancel₀ s ht0⟩
    · intro y hy
      exact Submodule.span_mono (Set.singleton_subset_iff.2 htS) hy
  · rw [hsp]
    exact ⟨hRA, hfu⟩

theorem exists_finite_cover_isHomogeneousPrincipalChart (hB : SubalgebraSpectrumProperties k) (hI : CoherentIdealProperties k) (hG : GradingProperties k) (hV : NormalVarietyProperties k) {j} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (hP : IsPrincipalUniformizer F) :
    ∃ s : Set (Subalgebra k K × K), s.Finite ∧ s.Nonempty ∧ (∀ p ∈ s, IsHomogeneousPrincipalChart F p.1 p.2) ∧
      ∀ R ∈ F.X, ∃ p ∈ s, R ∈ Desingularization.LogRegularModels.spec p.1 := by
  let U : {p : Subalgebra k K × K // IsHomogeneousPrincipalChart F p.1 p.2} → Desingularization.LogRegularModels.Model k K := fun p => Desingularization.LogRegularModels.spec p.1.1
  have hU : ∀ p, Desingularization.LogRegularModels.IsOpenSubspace (U p) F.X := fun p => ⟨p.2.sub, fun R hR => ⟨p.1.1, p.2.chart, hR, subset_rfl⟩⟩
  obtain ⟨s, hsf, hs⟩ := hV.subcover U F.var hU
  have hcov : ∀ R ∈ F.X, ∃ p ∈ s, R ∈ Desingularization.LogRegularModels.spec p.1.1 := by
    intro R hR
    obtain ⟨A₀, g, hgp, hRA⟩ := exists_isHomogeneousPrincipalChart_mem_spec hB hI hG F hP hR
    have : R ∈ ⋃ p, U p := Set.mem_iUnion.2 ⟨⟨(A₀, g), hgp⟩, hRA⟩
    rw [hs] at this
    simp only [Set.mem_iUnion] at this
    obtain ⟨p, hp, hRp⟩ := this
    exact ⟨p, hp, hRp⟩
  refine ⟨Subtype.val '' s, hsf.image _, ?_, ?_, ?_⟩
  · obtain ⟨p, hp, -⟩ := hcov ⊤ (hV.top F.var)
    exact ⟨p.1, p, hp, rfl⟩
  · rintro _ ⟨p, -, rfl⟩
    exact p.2
  · intro R hR
    obtain ⟨p, hp, hRp⟩ := hcov R hR
    exact ⟨p.1, ⟨p, hp, rfl⟩, hRp⟩

end Desingularization.SemistableReduction.BallFamilies.HomogeneousPrincipalCharts
