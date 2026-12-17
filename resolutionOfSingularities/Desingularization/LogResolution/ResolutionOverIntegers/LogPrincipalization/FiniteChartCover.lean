import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ProjectiveChartFiniteness
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.QuasiProjectiveNormalizedBlowup
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ExistsClosedEmbeddingIntoAmbient
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_subset_spanIn_of_le {A R : Subalgebra k K} {S : Set K} (h : A ≤ R) : spanIn A S ⊆ spanIn R S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    change (a : K) * x ∈ spanIn R S
    exact Submodule.smul_mem _ (⟨a, h a.2⟩ : R) hx

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {x y : K} (hx : x ∈ R) (hy : y ∈ spanIn R S) :
    x * y ∈ spanIn R S :=
  Submodule.smul_mem _ (⟨x, hx⟩ : R) hy

theorem spanIn_subset_of_subset {R : Subalgebra k K} {S T : Set K} (h : S ⊆ spanIn R T) : spanIn R S ⊆ spanIn R T :=
  Submodule.span_le.2 h

theorem subset_spanIn (R : Subalgebra k K) (S : Set K) : S ⊆ spanIn R S := Submodule.subset_span

theorem exists_uniform_bound_of_finite {α : Type*} {P : Set α} (hP : P.Finite) {Q : α → ℕ → Prop}
    (h : ∀ p ∈ P, ∃ n, ∀ m ≥ n, Q p m) : ∃ n, ∀ p ∈ P, ∀ m ≥ n, Q p m := by
  classical
  have h' : ∀ p, ∃ n, p ∈ P → ∀ m ≥ n, Q p m := fun p => by
    by_cases hp : p ∈ P
    · obtain ⟨n, hn⟩ := h p hp
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose nf hnf using h'
  refine ⟨hP.toFinset.sup nf, fun p hp m hm => hnf p hp m (le_trans ?_ hm)⟩
  exact Finset.le_sup (hP.mem_toFinset.2 hp)

def IsChartGeneratedBy {N : ℕ} (s : Fin (N + 1) → K) (X : PointSpace k K) (J : IdealSheaf k K) (τ : Fin (N + 1) × K × Set K) : Prop :=
  τ.2.1 ∈ projectiveChart (k := k) s τ.1 ∧ τ.2.1 ≠ 0 ∧ τ.2.2.Finite ∧ (∃ g ∈ τ.2.2, g ≠ 0) ∧
    τ.2.2 ⊆ away (projectiveChart (k := k) s τ.1) τ.2.1 ∧
    ∀ R ∈ spec (away (projectiveChart (k := k) s τ.1) τ.2.1), R ∈ X ∧ J R = spanIn R τ.2.2

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem away_le {A R : Subalgebra k K} {f : K} (hA : A ≤ R) (hf : f⁻¹ ∈ R) : away A f ≤ R :=
  Algebra.adjoin_le (Set.union_subset hA (by simpa using hf))

theorem le_away (A : Subalgebra k K) (f : K) : A ≤ away A f := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_away (A : Subalgebra k K) (f : K) : f⁻¹ ∈ away A f := Algebra.subset_adjoin (Or.inr rfl)

theorem exists_isUnitIn_isChartGeneratedBy_subset_spec (hB : ChartAxioms k) {X : PointSpace k K} {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J) {N : ℕ}
    {s : Fin (N + 1) → K} (hs : ∀ a, s a ≠ 0) (hXo : IsOpenSubspace X (projectiveClosure (k := k) s)) {A R : Subalgebra k K}
    (hAX : spec A ⊆ X) (hR : R ∈ spec A) : ∃ h ∈ A, IsUnitIn R h ∧ ∃ τ, IsChartGeneratedBy s X J τ ∧
      ∀ R' ∈ spec A, IsUnitIn R' h → R' ∈ spec (away (projectiveChart (k := k) s τ.1) τ.2.1) := by
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 (hXo.1 (hAX hR))
  obtain ⟨f, hf, hfU, S, hSfin, hS0, hSsub, hSgen⟩ := exists_away_neighborhood_of_isOpenSubspace hB hs hXo hJ (hAX hR) ha
  have hCR : projectiveChart (k := k) s a ≤ R := NormalizedBlowupProperties.le_of_mem_spec ha
  obtain ⟨h, hhA, hhU, hsub⟩ := hB.spread hR ((Set.finite_range fun i => s i / s a).union (Set.finite_singleton f⁻¹))
    (Set.union_subset (by rintro _ ⟨i, rfl⟩; exact hCR (div_mem_projectiveChart s a i)) (by simpa using hfU.2.2))
  have hle : away (projectiveChart (k := k) s a) f ≤ away A h :=
    away_le (Algebra.adjoin_le fun x hx => hsub (Or.inl hx)) (hsub (Or.inr rfl))
  refine ⟨h, hhA, hhU, (a, f, S), ⟨hf, hfU.2.1, hSfin, hS0, hSsub, hSgen⟩, fun R' hR' hU' => ?_⟩
  have hR'h : R' ∈ spec (away A h) :=
    hB.mid hR' (le_away A h) (away_le (NormalizedBlowupProperties.le_of_mem_spec hR') hU'.2.2)
  have hC : spec (away (projectiveChart (k := k) s a) f) ⊆ projectiveClosure (k := k) s :=
    (spec_away_subset hB hf hfU.2.1).trans (spec_projectiveChart_subset s a)
  have hD : spec (away A h) ⊆ projectiveClosure (k := k) s :=
    ((spec_away_subset hB hhA hhU.2.1).trans hAX).trans hXo.1
  exact spec_subset_spec_of_le hB hs hle hC hD hR'h

theorem exists_finite_chart_cover (hB : ChartAxioms k) {X : PointSpace k K} {J : IdealSheaf k K} (hXv : IsNormalVariety X) (hJ : IsCoherentIdeal X J) {N : ℕ}
    {s : Fin (N + 1) → K} (hs : ∀ a, s a ≠ 0) (hXo : IsOpenSubspace X (projectiveClosure (k := k) s)) :
    ∃ F : Set (Fin (N + 1) × K × Set K), F.Finite ∧ (∀ τ ∈ F, IsChartGeneratedBy s X J τ) ∧
      ∀ R ∈ X, ∃ τ ∈ F, R ∈ spec (away (projectiveChart (k := k) s τ.1) τ.2.1) := by
  classical
  obtain ⟨⟨cs, hcsfin, -, hcsch, hXeq⟩, -⟩ := hXv
  have hAX : ∀ A ∈ cs, spec A ⊆ X := fun A hA => by
    rw [hXeq]
    exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA
  let T : Subalgebra k K → Set K := fun A => {h | h ∈ A ∧ ∃ τ, IsChartGeneratedBy s X J τ ∧
      ∀ R' ∈ spec A, IsUnitIn R' h → R' ∈ spec (away (projectiveChart (k := k) s τ.1) τ.2.1)}
  have hqc : ∀ A, ∃ T' : Set K, A ∈ cs → T' ⊆ T A ∧ T'.Finite ∧
      ∀ R ∈ spec A, (∃ f ∈ T A, IsUnitIn R f) → ∃ f ∈ T', IsUnitIn R f := fun A => by
    by_cases hA : A ∈ cs
    · obtain ⟨T', h1, h2, h3⟩ := hB.qc (hcsch A hA) (T := T A) (fun x hx => hx.1)
      exact ⟨T', fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨∅, fun h => absurd h hA⟩
  choose T' hT' using hqc
  have hsel : ∀ A (h : K), ∃ τ, h ∈ T A → IsChartGeneratedBy s X J τ ∧
      ∀ R' ∈ spec A, IsUnitIn R' h → R' ∈ spec (away (projectiveChart (k := k) s τ.1) τ.2.1) := fun A h => by
    by_cases hh : h ∈ T A
    · obtain ⟨τ, hτ⟩ := hh.2
      exact ⟨τ, fun _ => hτ⟩
    · exact ⟨(0, 0, ∅), fun h' => absurd h' hh⟩
  choose τf hτf using hsel
  refine ⟨⋃ A ∈ cs, τf A '' T' A, hcsfin.biUnion fun A hA => ((hT' A hA).2.1.image _), ?_, ?_⟩
  · intro τ hτ
    obtain ⟨A, hA, h, hh, rfl⟩ : ∃ A ∈ cs, ∃ h ∈ T' A, τf A h = τ := by simpa using hτ
    exact (hτf A h ((hT' A hA).1 hh)).1
  · intro R hR
    rw [hXeq] at hR
    obtain ⟨A, hA, hRA⟩ : ∃ A ∈ cs, R ∈ spec A := by simpa using hR
    obtain ⟨h, hhA, hhU, τ, hτ, hτR⟩ := exists_isUnitIn_isChartGeneratedBy_subset_spec hB hJ hs hXo (hAX A hA) hRA
    obtain ⟨h', hh', hU'⟩ := (hT' A hA).2.2 R hRA ⟨h, ⟨hhA, τ, hτ, hτR⟩, hhU⟩
    exact ⟨τf A h', Set.mem_biUnion hA ⟨h', hh', rfl⟩, (hτf A h' ((hT' A hA).1 hh')).2 R hRA hU'⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.QuasiProjectiveNormalizedBlowup
