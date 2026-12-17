import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.SpanInComapMap
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.HomogeneousPrincipalCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

structure HomogeneousPrincipalChart {j : ℕ} (F : TorusVarietyWithBoundary k K j) (A₀ : Subalgebra k K) (g : K) : Prop where
  chart : GlobalPresentations.IsAffineChart A₀
  inv : F.G.IsGradedSubalgebra A₀
  sub : spec A₀ ⊆ F.X
  mem : g ∈ A₀
  ne : g ≠ 0
  hom : IsHomogeneous F.G g
  gen : ∀ R ∈ spec A₀, F.π R = spanIn R {g}

theorem isHomogeneous_div {j} (G : TorusGrading k K j) {a b : K} (ha : IsHomogeneous G a) (hb : IsHomogeneous G b) : IsHomogeneous G (a / b) := by
  obtain ⟨l, hl⟩ := ha
  obtain ⟨l', hl'⟩ := hb
  refine ⟨l + -l', ?_⟩
  rw [div_eq_mul_inv]
  exact G.mul _ _ _ _ hl (G.inv _ _ hl')

theorem exists_homogeneousPrincipalChart_mem_spec (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hG : GradedSubalgebraProperties k) {j} (F : TorusVarietyWithBoundary k K j) (hP : BoundaryIdealPrincipal F)
    {R : Subalgebra k K} (hR : R ∈ F.X) : ∃ A₀ g, HomogeneousPrincipalChart F A₀ g ∧ R ∈ spec A₀ := by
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
    have : s ∈ spanIn R {t} := hSt ▸ Submodule.subset_span hs
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 this
    show s / t ∈ R
    rw [← ha, Subalgebra.smul_def, smul_eq_mul, mul_div_assoc, div_self ht0, mul_one]
    exact a.2
  have hBi : F.G.IsGradedSubalgebra (Algebra.adjoin k ((A : Set K) ∪ T)) :=
    hG.adjoin hAi (by rintro _ ⟨s, hs, rfl⟩; exact isHomogeneous_div _ (hSh s hs) (hSh t htS))
  have hBfg : (Algebra.adjoin k ((A : Set K) ∪ T)).FG := by
    rw [Algebra.adjoin_union, Algebra.adjoin_eq]
    exact hA.1.sup (Subalgebra.fg_def.2 ⟨T, hTf, rfl⟩)
  have hBR : Algebra.adjoin k ((A : Set K) ∪ T) ≤ R :=
    Algebra.adjoin_le (Set.union_subset hAR hTR)
  obtain ⟨f, hfA, hfh, hfu, hBf⟩ := hG.spread hAi hBi hBfg hRA hBR
  have hf0 : f ≠ 0 := hfu.2.1
  obtain ⟨hch, hsp⟩ := hB.away_chart hA hfA hf0
  refine ⟨localizationAway A f, t, ⟨hch, ?_, ?_, ?_, ht0, hSh t htS, ?_⟩, ?_⟩
  · exact hG.adjoin hAi (by rintro _ rfl; obtain ⟨l, hl⟩ := hfh; exact ⟨-l, F.G.inv _ _ hl⟩)
  · rw [hsp]
    exact fun R' hR' => hAX hR'.1
  · exact Algebra.subset_adjoin (Or.inl (hSA htS))
  · intro R' hR'
    have hR'A : R' ∈ spec A := by rw [hsp] at hR'; exact hR'.1
    rw [hSg R' hR'A]
    have hle : localizationAway A f ≤ R' := le_of_mem_spec hB hR'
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

theorem exists_finite_homogeneousPrincipalChart_cover (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hG : GradedSubalgebraProperties k) (hV : VarietyProperties k) {j} (F : TorusVarietyWithBoundary k K j) (hP : BoundaryIdealPrincipal F) :
    ∃ s : Set (Subalgebra k K × K), s.Finite ∧ s.Nonempty ∧ (∀ p ∈ s, HomogeneousPrincipalChart F p.1 p.2) ∧
      ∀ R ∈ F.X, ∃ p ∈ s, R ∈ spec p.1 := by
  let U : {p : Subalgebra k K × K // HomogeneousPrincipalChart F p.1 p.2} → BirationalSpace k K := fun p => spec p.1.1
  have hU : ∀ p, IsOpenIn (U p) F.X :=
    fun p => ⟨p.2.sub, fun R hR => ⟨p.1.1, p.2.chart, hR, subset_rfl⟩⟩
  obtain ⟨s, hsf, hs⟩ := hV.subcover U F.var hU
  have hcov : ∀ R ∈ F.X, ∃ p ∈ s, R ∈ spec p.1.1 := by
    intro R hR
    obtain ⟨A₀, g, hgp, hRA⟩ := exists_homogeneousPrincipalChart_mem_spec hB hI hG F hP hR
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

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.HomogeneousPrincipalCharts
