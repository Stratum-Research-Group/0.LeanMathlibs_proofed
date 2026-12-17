import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.LocalGeneratorsIdealOfSheaf
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.CoherentIdealSheaf
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts
universe u
namespace LocalGenerators

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isUnitIn_left_of_mul {R : Subalgebra k K} {f g : K} (hf : f ∈ R) (hg : g ∈ R) (h : IsUnitIn R (f * g)) : IsUnitIn R f := by
  obtain ⟨-, h0, hinv⟩ := h
  refine ⟨hf, left_ne_zero_of_mul h0, ?_⟩
  have e : f⁻¹ = g * (f * g)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_comm g, mul_assoc, mul_inv_cancel₀ (right_ne_zero_of_mul h0), mul_one]
  rw [e]
  exact mul_mem hg hinv

theorem le_of_mem_spec (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) {C R : Subalgebra k K} (hR : R ∈ spec C) : C ≤ R :=
  (hB.spec_iff.1 hR).2.1

theorem exists_finite_generators_of_local (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) {C : Subalgebra k K} (hC : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart C) (J : IdealSheaf k K)
    (hloc : ∀ R ∈ spec C, ∃ f ∈ C, IsUnitIn R f ∧ ∃ T : Set K, T.Finite ∧ T ⊆ C ∧
      ∀ R' ∈ spec C, IsUnitIn R' f → J R' = spanIn R' T) :
    ∃ T0 : Set K, T0.Finite ∧ T0 ⊆ C ∧ ∀ R ∈ spec C, J R = spanIn R T0 := by
  let P : K → Prop := fun f => f ∈ C ∧ ∃ T : Set K, T.Finite ∧ T ⊆ C ∧
    ∀ R' ∈ spec C, IsUnitIn R' f → J R' = spanIn R' T
  obtain ⟨F, hFsub, hFfin, hFcov⟩ := hB.qc hC (T := {f | P f}) (fun f hf => hf.1)
  have hcov : ∀ R ∈ spec C, ∃ f ∈ F, IsUnitIn R f := fun R hR => by
    apply hFcov R hR
    obtain ⟨f, hfC, hfR, T, hT, hTC, hTJ⟩ := hloc R hR
    exact ⟨f, ⟨hfC, T, hT, hTC, hTJ⟩, hfR⟩
  have hP : ∀ f ∈ F, P f := fun f hf => hFsub hf
  choose! Tf hTf using fun f (hf : f ∈ F) => (hP f hf).2
  have Jclosed : ∀ R ∈ spec C, ∀ r z, r ∈ R → z ∈ J R → r * z ∈ J R := by
    intro R hR r z hr hz
    obtain ⟨f, hfF, hfR⟩ := hcov R hR
    rw [(hTf f hfF).2.2 R hR hfR] at hz ⊢
    exact mul_mem_spanIn hr hz
  have Jspan : ∀ R ∈ spec C, ∀ X : Set K, X ⊆ J R → spanIn R X ⊆ J R := by
    intro R hR X hX
    obtain ⟨f, hfF, hfR⟩ := hcov R hR
    rw [(hTf f hfF).2.2 R hR hfR] at hX ⊢
    exact spanIn_subset_of_subset hX
  have hpow : ∀ f ∈ F, f ≠ 0 → ∀ t ∈ Tf f, ∃ N : ℕ, f ^ N * t ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.sections C J := by
    intro f hf hf0 t ht
    have hfC := (hP f hf).1
    have hg : ∀ g ∈ F, ∃ n : ℕ, ∀ R' ∈ spec C, IsUnitIn R' g → f ^ n * t ∈ J R' := by
      intro g hgF
      by_cases hg0 : g = 0
      · exact ⟨0, fun R' _ hu => absurd hg0 hu.2.1⟩
      have hgC := (hP g hgF).1
      have hfg : f * g ∈ C := mul_mem hfC hgC
      have hfg0 : f * g ≠ 0 := mul_ne_zero hf0 hg0
      have hCfg := hB.away_chart hC hfg hfg0
      have h1 : t ∈ spanIn (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away C (f * g)) (Tf g) := by
        rw [hB.span_local]
        intro R'' hR''
        rw [hCfg.2] at hR''
        obtain ⟨hR''C, hu⟩ := hR''
        have hCR := le_of_mem_spec hB hR''C
        have hfu : IsUnitIn R'' f := isUnitIn_left_of_mul (hCR hfC) (hCR hgC) hu
        have hgu : IsUnitIn R'' g := isUnitIn_left_of_mul (hCR hgC) (hCR hfC) (by rw [mul_comm]; exact hu)
        rw [← (hTf g hgF).2.2 R'' hR''C hgu, (hTf f hf).2.2 R'' hR''C hfu]
        exact mem_spanIn_of_mem ht
      obtain ⟨n, hn⟩ := (hB.span_away hfg hfg0).1 h1
      refine ⟨n, fun R' hR' hgR' => ?_⟩
      rw [(hTf g hgF).2.2 R' hR' hgR']
      have e : f ^ n * t = (g⁻¹) ^ n * ((f * g) ^ n * t) := by
        rw [mul_pow, ← mul_assoc, ← mul_assoc, mul_comm (g⁻¹ ^ n), mul_assoc (f ^ n), ← mul_pow,
          inv_mul_cancel₀ hg0, one_pow, mul_one]
      rw [e]
      exact mul_mem_spanIn (pow_mem hgR'.2.2 _) (spanIn_mono_subalgebra (le_of_mem_spec hB hR') hn)
    choose! ng hng using hg
    refine ⟨∑ g ∈ hFfin.toFinset, ng g, mul_mem (pow_mem hfC _) ((hTf f hf).2.1 ht), ?_⟩
    intro R' hR'
    obtain ⟨g, hgF, hgR'⟩ := hcov R' hR'
    have hle : ng g ≤ ∑ g ∈ hFfin.toFinset, ng g :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (hFfin.mem_toFinset.2 hgF)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle
    rw [hm, pow_add, mul_comm (f ^ ng g), mul_assoc]
    exact Jclosed R' hR' _ _ (pow_mem (le_of_mem_spec hB hR' hfC) _) (hng g hgF R' hR' hgR')
  obtain ⟨T0, hT0a, hT0fin, hT0span⟩ :=
    hB.fin_span (hB.chart hC).1 (show Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.sections C J ⊆ (C : Set K) from fun f hf => hf.1)
  refine ⟨T0, hT0fin, fun f hf => (hT0a hf).1, ?_⟩
  intro R hR
  apply Set.Subset.antisymm
  · obtain ⟨f, hfF, hfR⟩ := hcov R hR
    rw [(hTf f hfF).2.2 R hR hfR]
    apply spanIn_subset_of_subset
    intro t ht
    obtain ⟨N, hN⟩ := hpow f hfF hfR.2.1 t ht
    have h1 : f ^ N * t ∈ spanIn C T0 := by
      rw [hT0span]
      exact mem_spanIn_of_mem hN
    have h2 := spanIn_mono_subalgebra (le_of_mem_spec hB hR) h1
    rw [eq_inv_pow_mul_pow_mul hfR.2.1 N t]
    exact mul_mem_spanIn (pow_mem hfR.2.2 _) h2
  · exact Jspan R hR _ (fun z hz => (hT0a hz).2 R hR)
end LocalGenerators

theorem isCoherentIdealIdealOfSheaf_of_specAxioms (k : Type u) [CommRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) : IsCoherentIdealIdealOfSheaf k := by
  intro K _ _ S _ M I hI hW C hC hCW
  obtain ⟨T0, hT0fin, hT0C, key⟩ := LocalGenerators.exists_finite_generators_of_local hB hC (M.idealOfSheaf I) (LocalGenerators.exists_local_generators_idealOfSheaf M hB hW I hC hCW)
  refine ⟨T0, hT0fin, hT0C, ?_, key⟩
  by_contra hcon
  push Not at hcon
  have htop : (⊤ : Subalgebra k K) ∈ spec C := hB.top hC.2.1
  obtain ⟨x, hx⟩ := hCW htop
  let V : S.affineOpens := ⟨LocalGenerators.affineOpenNhd x, LocalGenerators.isAffineOpen_affineOpenNhd x⟩
  have hxV : x ∈ (V : S.Opens) := LocalGenerators.mem_affineOpenNhd x
  have hne := LocalGenerators.ideal_ne_bot_of_genericPoint_mem I hI V (LocalGenerators.genericPoint_mem hxV)
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have h1 : LocalGenerators.sectionsToField M V (LocalGenerators.genericPoint_mem hxV) c ∈ M.idealOfSheaf I (M.point x) := by
    rw [LocalGenerators.idealOfSheaf_point_eq_spanIn M I V x hxV]
    exact LocalGenerators.mem_spanIn_of_mem ⟨c, hc, rfl⟩
  rw [hx, key ⊤ htop] at h1
  have h2 : LocalGenerators.sectionsToField M V (LocalGenerators.genericPoint_mem hxV) c = 0 := by
    have hbot : Submodule.span (⊤ : Subalgebra k K) T0 = ⊥ := Submodule.span_eq_bot.2 hcon
    have hmem : LocalGenerators.sectionsToField M V (LocalGenerators.genericPoint_mem hxV) c ∈ Submodule.span (⊤ : Subalgebra k K) T0 := h1
    rw [hbot] at hmem
    exact (Submodule.mem_bot _).1 hmem
  exact hc0 (LocalGenerators.sectionsToField_injective M V _ (h2.trans (map_zero _).symm))
end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.CoherentIdealSheaf
