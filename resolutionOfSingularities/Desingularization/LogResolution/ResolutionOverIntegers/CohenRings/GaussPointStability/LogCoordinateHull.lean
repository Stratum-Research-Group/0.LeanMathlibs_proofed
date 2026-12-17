import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SubalgebraToricChartHull
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FiniteMonomialGenerators
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialHullFaces
universe u
variable {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ}
  {ee mt : ℕ} {sb : Fin ee → k} {t : Fin mt → k} {ph : k →+* k}
variable {K : Type u} [Field K] [Algebra k K]

theorem exists_chart_monomialHullGenerators_of_logCoordinates [FaithfulSMul k K] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k)
    (hMo : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartMonomialProperties k) (hFa : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartFaceIdealIsPrime k) (hMin : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsMinimalMonomialExpansion k t) (hPer : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.MinimalExpansionPersists k t) (hN : NormalizedBlowupProperties k)
    {X : PointSpace k K} {π₀ : IdealSheaf k K} {V : PointSpace k K} 
    (hW0 : FrobeniusLiftBase k p κ red sb t ph) (hpu : ¬ IsUnit (p : k)) (hpX : ∀ R ∈ X, (p : K) ∈ π₀ R)
    (htX : ∀ R ∈ X, ∀ i, algebraMap k K (t i) ∈ π₀ R) (hG : IsGoodOverBase X π₀ V) {Jb : IdealSheaf k K}
    {A₀ R : Subalgebra k K} (hA₀ : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A₀) (hA₀V : spec A₀ ⊆ V) (hR : R ∈ V)
    {SI : Set K} (hSIfin : SI.Finite) (hSIA : SI ⊆ A₀) (hSI : ∀ R' ∈ spec A₀, Jb R' = spanIn R' SI)
    (C : LogCoordinates R (pullback X π₀ R)) {s : K} (hsA : s ∈ A₀) (hsU : IsUnitIn R s) {α : Fin C.r → ℤ}
    (T1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.SubalgebraToricChart p (away A₀ s) C.Q C.e α)
    (hprin : ∀ R' ∈ spec (away A₀ s), pullback X π₀ R' = spanIn R' {unitMonomial C.e α}) (hRA1 : R ∈ spec (away A₀ s)) :
    ∃ (A : Subalgebra k K) (T : Set K), Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ V ∧ T.Finite ∧ T ⊆ A ∧
      ∀ R'' ∈ spec A, T ⊆ boundaryMonoid (pullback X π₀) R'' ∧ Jb R'' ⊆ spanIn R'' T ∧
        ∀ M ⊆ boundaryMonoid (pullback X π₀) R'', Jb R'' ⊆ spanIn R'' M → T ⊆ spanIn R'' M := by
  classical
  obtain ⟨hA1, hspec1⟩ := hB.away_chart hA₀ hsA hsU.2.1
  set A1 := away A₀ s with hA1def
  have hA₀A1 : A₀ ≤ A1 := fun y hy => Algebra.subset_adjoin (Or.inl hy)
  have hA1A₀ : spec A1 ⊆ spec A₀ := by rw [hspec1]; exact fun R' h => h.1
  have hA1R := le_of_mem_spec hRA1
  have hloc1 := (hB.spec_iff.1 hRA1).2
  have hface0 : ∀ q ∈ C.Q, IsUnitIn R (unitMonomial C.e q) → q = 0 := fun q hq hU =>
    C.inj q hq 0 C.Q.zero_mem (unitMonomial C.e q) hU
      (by show unitMonomial C.e q = unitMonomial C.e q * unitMonomial C.e 0; rw [ToricChart.ConvexFaceDuality.unitMonomial_zero, mul_one])
  obtain ⟨Sg, hSg, -⟩ := C.fg.exists_minimal_closure_eq
  have hmin : ∀ f : SI, ∃ Tf : Set K, Tf.Finite ∧ Tf ⊆ boundaryMonoid (pullback X π₀) R ∧ (f : K) ∈ spanIn R Tf ∧
      ∀ M ⊆ boundaryMonoid (pullback X π₀) R, (f : K) ∈ spanIn R M → Tf ⊆ spanIn R M := fun f =>
    hMin K X π₀ V p Fact.out hpu hpX htX hG R hR (Or.inl ⟨_, hprin R hRA1⟩) f (hA1R (hA₀A1 (hSIA f.2)))
  choose Tf hTff hTfM hfTf hTfmin using hmin
  have : Finite SI := hSIfin.to_subtype
  set T : Set K := ⋃ f : SI, Tf f with hTdef
  have hTfin : T.Finite := Set.finite_iUnion fun f => hTff f
  have : Finite T := hTfin.to_subtype
  have hTM : T ⊆ boundaryMonoid (pullback X π₀) R := by
    intro t' ht; obtain ⟨f, hf⟩ := Set.mem_iUnion.1 ht; exact hTfM f hf
  have hform : ∀ t' : T, ∃ q ∈ C.Q, ∃ u, IsUnitIn R u ∧ (t' : K) = u * unitMonomial C.e q := fun t' =>
    (exists_pow_eq_mul_and_eq_unit_mul_monomial hMo hW0 hpu T1 hRA1 (hprin R hRA1) (hTM t'.2)).2
  choose qt hqt ut hut hteq using hform
  have hnoeth := (hB.chart hA1).1
  have hcon : ∀ U : Finset (Fin C.r → ℤ), ∃ G : Set K, G.Finite ∧ G ⊆ A1 ∧
      (∀ g ∈ G, g ∈ spanIn R (unitMonomial C.e '' (U : Set (Fin C.r → ℤ)))) ∧
      spanIn A1 G = spanIn A1 {a | a ∈ A1 ∧ a ∈ spanIn R (unitMonomial C.e '' (U : Set (Fin C.r → ℤ)))} := by
    intro U
    obtain ⟨G, hGsub, hGfin, hGspan⟩ := hB.fin_span hnoeth
      (S := {a | a ∈ A1 ∧ a ∈ spanIn R (unitMonomial C.e '' (U : Set (Fin C.r → ℤ)))}) (fun a ha => ha.1)
    exact ⟨G, hGfin, fun a ha => (hGsub ha).1, fun a ha => (hGsub ha).2, hGspan⟩
  choose G hGfin hGA hGRegular hGspan using hcon
  have s2 : ∀ f : SI, ∃ w ∈ R, ∀ B : Subalgebra k K, A1 ≤ B → w ∈ B → (f : K) ∈ spanIn B T := fun f =>
    MonomialHull.exists_denominator_mem_spanIn hB hloc1 (spanIn_subset_of_subset (fun t' ht => mem_spanIn_of_mem (Set.mem_iUnion.2 ⟨f, ht⟩)) (hfTf f))
  choose w2 hw2R hw2 using s2
  have s5 : ∀ (U : Sg.powerset) (g : G U.1), ∃ w ∈ R, ∀ B : Subalgebra k K, A1 ≤ B → w ∈ B →
      (g : K) ∈ spanIn B (unitMonomial C.e '' (U.1 : Set (Fin C.r → ℤ))) := fun U g =>
    MonomialHull.exists_denominator_mem_spanIn hB hloc1 (hGRegular U.1 g g.2)
  choose w5 hw5R hw5 using s5
  have : ∀ U : Sg.powerset, Finite (G U.1) := fun U => (hGfin U.1).to_subtype
  set Wset : Set K := Set.range w2 ∪ Set.range (fun x : (Σ U : Sg.powerset, G U.1) => w5 x.1 x.2) ∪
    Set.range ut ∪ Set.range (fun t' => (ut t')⁻¹) with hWdef
  have hWfin : Wset.Finite :=
    (((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _)
  have hWR : Wset ⊆ R := by
    rintro _ (((⟨f, rfl⟩ | ⟨x, rfl⟩) | ⟨t', rfl⟩) | ⟨t', rfl⟩)
    · exact hw2R f
    · exact hw5R x.1 x.2
    · exact (hut t').1
    · exact (hut t').2.2
  obtain ⟨f, hfA1, hfU, hWA⟩ := hB.spread hRA1 hWfin hWR
  obtain ⟨hA, hspec⟩ := hB.away_chart hA1 hfA1 hfU.2.1
  set A := away A1 f with hAdef
  have hA1A : A1 ≤ A := fun y hy => Algebra.subset_adjoin (Or.inl hy)
  have hAA1 : spec A ⊆ spec A1 := by rw [hspec]; exact fun R' h => h.1
  have hRA : R ∈ spec A := by rw [hspec]; exact ⟨hRA1, hfU⟩
  have hAV : spec A ⊆ V := (hAA1.trans hA1A₀).trans hA₀V
  have hutA : ∀ t' : T, ut t' ∈ A := fun t' => hWA (Or.inl (Or.inr ⟨t', rfl⟩))
  have hutiA : ∀ t' : T, (ut t')⁻¹ ∈ A := fun t' => hWA (Or.inr ⟨t', rfl⟩)
  have hstrat : ∀ U ⊆ Sg, ∀ b ∈ A, b ∈ spanIn R (unitMonomial C.e '' (U : Set (Fin C.r → ℤ))) →
      b ∈ spanIn A (unitMonomial C.e '' (U : Set (Fin C.r → ℤ))) := by
    intro U hU b hb hbR
    have hUp : U ∈ Sg.powerset := Finset.mem_powerset.2 hU
    obtain ⟨n, hn⟩ := (hB.mem_away hfA1 hfU.2.1).1 hb
    have hP : f ^ n * b ∈ spanIn A1 {a | a ∈ A1 ∧ a ∈ spanIn R (unitMonomial C.e '' (U : Set (Fin C.r → ℤ)))} :=
      mem_spanIn_of_mem ⟨hn, mul_mem_spanIn (R.pow_mem (hA1R hfA1) n) hbR⟩
    rw [← hGspan U] at hP
    have hP' : f ^ n * b ∈ spanIn A (unitMonomial C.e '' (U : Set (Fin C.r → ℤ))) :=
      spanIn_subset_of_subset (fun g hg => hw5 ⟨U, hUp⟩ ⟨g, hg⟩ A hA1A (hWA (Or.inl (Or.inl (Or.inr ⟨⟨⟨U, hUp⟩, ⟨g, hg⟩⟩, rfl⟩)))))
        (spanIn_subset_spanIn_of_le hA1A hP)
    have hfinv : f⁻¹ ∈ A := Algebra.subset_adjoin (Or.inr rfl)
    have h3 := mul_mem_spanIn (A.pow_mem hfinv n) hP'
    rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hfU.2.1, one_pow, one_mul] at h3
  have hT : ∀ t' ∈ T, ∃ q ∈ C.Q, ∃ u, u ≠ 0 ∧ u ∈ A ∧ u⁻¹ ∈ A ∧ t' = u * unitMonomial C.e q := fun t' ht =>
    ⟨qt ⟨t', ht⟩, hqt ⟨t', ht⟩, ut ⟨t', ht⟩, (hut ⟨t', ht⟩).2.1, hutA ⟨t', ht⟩, hutiA ⟨t', ht⟩, hteq ⟨t', ht⟩⟩
  have hTmin : ∀ t' ∈ T, ∃ f ∈ SI, ∃ Tf' : Set K, t' ∈ Tf' ∧ Tf'.Finite ∧ Tf' ⊆ boundaryMonoid (pullback X π₀) R ∧
      f ∈ spanIn R Tf' ∧ ∀ M ⊆ boundaryMonoid (pullback X π₀) R, f ∈ spanIn R M → Tf' ⊆ spanIn R M := by
    intro t' ht
    obtain ⟨g, hg⟩ := Set.mem_iUnion.1 ht
    exact ⟨g, g.2, Tf g, hg, hTff g, hTfM g, hfTf g, hTfmin g⟩
  have hJT : SI ⊆ spanIn A T := fun g hg => hw2 ⟨g, hg⟩ A hA1A (hWA (Or.inl (Or.inl (Or.inl ⟨⟨g, hg⟩, rfl⟩))))
  have hSIA' : SI ⊆ A := fun g hg => hA1A (hA₀A1 (hSIA hg))
  have hJ : ∀ R' ∈ spec A, Jb R' = spanIn R' SI := fun R' h => hSI R' (hA1A₀ (hAA1 h))
  have hTA : T ⊆ A := by
    intro t' ht
    obtain ⟨q, hq, u, -, huA, -, rfl⟩ := hT t' ht
    exact A.mul_mem huA (hA1A (T1.emem _ hq))
  exact ⟨A, T, hA, hRA, hAV, hTfin, hTA, monomialHullGenerators_of_subalgebraToricChart hB hMo hFa hPer hN hW0 hpu hpX htX hG T1 hprin hA1A hAA1 hAV hRA
    hface0 hSg hstrat hJ hSIA' hT hTmin hJT⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullChart
