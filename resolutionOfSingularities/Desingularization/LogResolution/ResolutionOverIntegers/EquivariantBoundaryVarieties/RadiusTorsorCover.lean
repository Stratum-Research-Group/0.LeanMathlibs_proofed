import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorNormalization
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_subset_spanIn {R : Subalgebra k K} {S T : Set K} (h : S ⊆ spanIn R T) : spanIn R S ⊆ spanIn R T := by
  intro x hx
  exact (Submodule.span_le.2 h) hx

theorem le_away (A : Subalgebra k K) (f : K) : A ≤ away A f := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem isHomogeneous_div {j : ℕ} {G : TorusGrading k K j} {t s : K} (ht : IsHomogeneous G t) (hs : IsHomogeneous G s) : IsHomogeneous G (t / s) := by
  obtain ⟨l, hl⟩ := ht
  obtain ⟨l', hl'⟩ := hs
  exact ⟨l + -l', by rw [div_eq_mul_inv]; exact G.mul _ _ _ _ hl (G.inv _ _ hl')⟩

variable [FaithfulSMul k K]

theorem isHomogeneous_away (hgr : GradingProperties k) {j : ℕ} {G : TorusGrading k K j} {A : Subalgebra k K} (hA : G.IsHomogeneous A) {f : K}
    (hf : IsHomogeneous G f) : G.IsHomogeneous (away A f) := by
  obtain ⟨l, hl⟩ := hf
  exact hgr.adjoin hA (fun g hg => ⟨-l, by rw [Set.mem_singleton_iff.1 hg]; exact G.inv _ _ hl⟩)

theorem exists_homogeneous_generator_of_spanIn_eq (hb : ChartAxioms k) (hgr : GradingProperties k) {j : ℕ} {G : TorusGrading k K j} {V' : PointSpace k K} {J : IdealSheaf k K}
    (hJi : G.IsHomogeneousIdeal V' J) {A₀ : Subalgebra k K} (hA₀ : IsNormalAffineChart A₀) (hA₀i : G.IsHomogeneous A₀) (hA₀V : spec A₀ ⊆ V')
    {R : Subalgebra k K} (hR : R ∈ spec A₀) {m : K} (hm0 : m ≠ 0) (hmJ : J R = spanIn R {m}) :
    ∃ s f, s ∈ A₀ ∧ IsHomogeneous G s ∧ f ∈ A₀ ∧ IsHomogeneous G f ∧ IsUnitIn R f ∧ ∀ R'' ∈ spec (away A₀ f), J R'' = spanIn R'' {s} := by
  obtain ⟨S, hSA, hSh, hSJ⟩ := hJi A₀ hA₀ hA₀i hA₀V
  obtain ⟨S₀, hS₀S, hS₀f, hS₀sp⟩ := hb.fin_span (hb.chart hA₀).1 hSA
  have hloc : ∀ R'' ∈ spec A₀, J R'' = spanIn R'' S₀ := by
    intro R'' hR''
    rw [hSJ R'' hR'']
    apply le_antisymm
    · apply spanIn_subset_spanIn
      intro x hx
      have : x ∈ spanIn A₀ S₀ := by rw [hS₀sp]; exact Submodule.subset_span hx
      exact spanIn_mono (le_of_mem_spec hR'') subset_rfl this
    · exact spanIn_mono le_rfl hS₀S
  have hRloc : IsLocalSubalgebra R := (hb.spec_iff.1 hR).1
  obtain ⟨s, hsS₀, hs0, hsgen⟩ := hb.gen_of_princ hRloc hm0 ((hloc R hR).symm.trans hmJ)
  have hsA : s ∈ A₀ := hSA (hS₀S hsS₀)
  have hdivR : ∀ t ∈ S₀, t / s ∈ R := fun t ht =>
    div_mem_of_mem_spanIn hs0 (by rw [← hsgen]; exact Submodule.subset_span ht)
  set B := Algebra.adjoin k ((A₀ : Set K) ∪ (fun t => t / s) '' S₀) with hB
  have hBi : G.IsHomogeneous B := hgr.adjoin hA₀i (by
    rintro _ ⟨t, ht, rfl⟩; exact isHomogeneous_div (hSh t (hS₀S ht)) (hSh s (hS₀S hsS₀)))
  have hBfg : B.FG := by
    classical
    rw [hB, Algebra.adjoin_union, Algebra.adjoin_eq]
    exact hA₀.1.sup (Subalgebra.fg_def.2 ⟨_, hS₀f.image _, rfl⟩)
  have hBR : B ≤ R := Algebra.adjoin_le (by
    rintro x (hx | ⟨t, ht, rfl⟩)
    · exact le_of_mem_spec hR hx
    · exact hdivR t ht)
  obtain ⟨f, hfA, hfh, hfU, hBf⟩ := hgr.spread hA₀i hBi hBfg hR hBR
  refine ⟨s, f, hsA, hSh s (hS₀S hsS₀), hfA, hfh, hfU, fun R'' hR'' => ?_⟩
  have hR''0 : R'' ∈ spec A₀ := by
    rw [(hb.away_chart hA₀ hfA hfU.2.1).2] at hR''; exact hR''.1
  rw [hloc R'' hR''0]
  apply le_antisymm
  · apply spanIn_subset_spanIn
    intro t ht
    have htq : t / s ∈ R'' := le_of_mem_spec hR'' (hBf (Algebra.subset_adjoin (Or.inr ⟨t, ht, rfl⟩)))
    have : t = (t / s) * s := (div_mul_cancel₀ t hs0).symm
    rw [this]
    exact Submodule.smul_mem _ (⟨t / s, htq⟩ : R'') (mem_spanIn_self R'' s)
  · exact spanIn_mono le_rfl (Set.singleton_subset_iff.2 hsS₀)
end

section
variable {k : Type u} [CommRing k]

theorem radiusTorsorChartsCover_of_gradingProperties (hb : ChartAxioms k) (hgr : GradingProperties k) : RadiusTorsorChartsCover k := by
  intro K _ _ _ j F W V' N D r hH R hRV
  obtain ⟨-, -, -, hInv, -, -, -, hNinv, hDinv, -, hMono⟩ := hH
  obtain ⟨A₀, hA₀, hA₀i, hRA₀, hA₀V⟩ := hInv R hRV
  obtain ⟨⟨m, hm, hN⟩, ⟨m', hm', hD'⟩⟩ := hMono R hRV
  obtain ⟨s₁, f₁, hs₁A, hs₁h, hf₁A, hf₁h, hf₁U, hgen₁⟩ := exists_homogeneous_generator_of_spanIn_eq hb hgr hNinv hA₀ hA₀i hA₀V hRA₀ hm.2.1 hN
  have hc₁ := hb.away_chart hA₀ hf₁A hf₁U.2.1
  set A₁ := away A₀ f₁
  have hA₁V : spec A₁ ⊆ V' := fun R'' h => hA₀V (by rw [hc₁.2] at h; exact h.1)
  have hRA₁ : R ∈ spec A₁ := by rw [hc₁.2]; exact ⟨hRA₀, hf₁U⟩
  have hA₁i : F.G.IsHomogeneous A₁ := isHomogeneous_away hgr hA₀i hf₁h
  obtain ⟨s₂, f₂, hs₂A, hs₂h, hf₂A, hf₂h, hf₂U, hgen₂⟩ := exists_homogeneous_generator_of_spanIn_eq hb hgr hDinv hc₁.1 hA₁i hA₁V hRA₁ hm'.2.1 hD'
  have hc₂ := hb.away_chart hc₁.1 hf₂A hf₂U.2.1
  have hsub : ∀ R'' ∈ spec (away A₁ f₂), R'' ∈ spec A₁ := fun R'' h => by rw [hc₂.2] at h; exact h.1
  refine ⟨away A₁ f₂, s₁, s₂, ⟨hc₂.1, isHomogeneous_away hgr hA₁i hf₂h, fun R'' h => hA₁V (hsub R'' h),
    le_away _ _ (le_away _ _ hs₁A), le_away _ _ hs₂A, hs₁h, hs₂h, fun R'' h => ⟨?_, hgen₂ R'' h⟩⟩, ?_⟩
  · exact hgen₁ R'' (hsub R'' h)
  · rw [hc₂.2]; exact ⟨hRA₁, hf₂U⟩
end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor
