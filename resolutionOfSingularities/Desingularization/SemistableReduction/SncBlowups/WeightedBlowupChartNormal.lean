import Desingularization.SemistableReduction.SncBlowups.InterSubmoduleOfResidueImage
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartBlowupSnc
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem adjoin_union_fg {A : Subalgebra k K} (hA : A.FG) {T : Set K} (hT : T.Finite) :
    (Algebra.adjoin k ((A : Set K) ∪ T)).FG := by
  obtain ⟨s, hs, hsA⟩ := Subalgebra.fg_def.1 hA
  refine Subalgebra.fg_def.2 ⟨s ∪ T, hs.union hT, le_antisymm ?_ ?_⟩
  · refine Algebra.adjoin_le (Set.union_subset (fun z hz => ?_)
      (fun z hz => Algebra.subset_adjoin (Or.inr hz)))
    have hzA : z ∈ A := by rw [← hsA]; exact Algebra.subset_adjoin hz
    exact Algebra.subset_adjoin (Or.inl hzA)
  · refine Algebra.adjoin_le (Set.union_subset (fun z hz => ?_)
      (fun z hz => Algebra.subset_adjoin (Or.inr hz)))
    rw [SetLike.mem_coe, ← hsA] at hz
    exact Algebra.adjoin_mono Set.subset_union_left hz

theorem weightedBlowupChart_fg (hB : SubalgebraSpectrumProperties k) {O ξ : Subalgebra k K} (hO : Desingularization.LogRegularModels.IsAffineChart O) {Jset : Set K} (hJO : Jset ⊆ O)
    {r : ℕ} (x : Fin r → K) (j : K) (e : ℕ) : (weightedBlowupChart O ξ Jset x j e).FG := by
  have hN := (hB.chart hO).1
  obtain ⟨T1, hT1J, hT1f, hT1⟩ := hB.fin_span hN hJO
  obtain ⟨T2, hT2P, hT2f, hT2⟩ := hB.fin_span hN (S := {f | f ∈ O ∧ f ∈ Desingularization.LogRegularModels.nonUnits ξ}) (fun f hf => hf.1)
  set D := Algebra.adjoin k ((O : Set K) ∪ ((fun f => f / j) '' T1 ∪ Set.range (fun i => x i / j ^ (e + 2 * e)) ∪
    (fun f => f / j ^ (2 * e)) '' T2))
  have hOD : O ≤ D := fun z hz => Algebra.subset_adjoin (Or.inl hz)
  have hCD : weightedBlowupChart O ξ Jset x j e = D := by
    apply le_antisymm
    · refine Algebra.adjoin_le ?_
      rintro z (((hz | ⟨f, hf, rfl⟩) | ⟨i, rfl⟩) | ⟨f, hf, rfl⟩)
      · exact hOD hz
      · have hf' : f ∈ Desingularization.LogRegularModels.spanIn O T1 := by rw [hT1]; exact hf
        exact div_mem_of_mem_spanIn hOD (fun z hz => Algebra.subset_adjoin (Or.inr (Or.inl (Or.inl ⟨z, hz, rfl⟩)))) f hf'
      · exact Algebra.subset_adjoin (Or.inr (Or.inl (Or.inr ⟨i, rfl⟩)))
      · have hf' : f ∈ Desingularization.LogRegularModels.spanIn O T2 := by rw [hT2]; exact hf
        exact div_mem_of_mem_spanIn hOD (fun z hz => Algebra.subset_adjoin (Or.inr (Or.inr ⟨z, hz, rfl⟩))) f hf'
    · refine Algebra.adjoin_le (Set.union_subset (fun z hz => le_weightedBlowupChart hz) ?_)
      rintro z ((⟨f, hf, rfl⟩ | ⟨i, rfl⟩) | ⟨f, hf, rfl⟩)
      · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨f, Submodule.subset_span (hT1J hf), rfl⟩)))
      · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
      · exact Algebra.subset_adjoin (Or.inr ⟨f, Submodule.subset_span (hT2P hf), rfl⟩)
  rw [hCD]
  exact adjoin_union_fg hO.1 (((hT1f.image _).union (Set.finite_range _)).union (hT2f.image _))

theorem nonUnits_eq_spanIn_closureIdeal (hB : SubalgebraSpectrumProperties k) {ξ R : Subalgebra k K} (hξl : IsLocalSubalgebra ξ) (hξR : ξ ∈ Desingularization.LogRegularModels.spec R) (hRξ : R ≤ ξ) :
    Desingularization.LogRegularModels.nonUnits ξ = Desingularization.LogRegularModels.spanIn ξ (closureIdeal ξ R) := by
  apply Set.eq_of_subset_of_subset
  · intro f hf
    obtain ⟨a, haR, s, hsR, hsU, rfl⟩ := (hB.spec_iff.1 hξR).2.2 f hf.1
    have ha : a ∈ closureIdeal ξ R := by
      refine (mem_closureIdeal hRξ).2 ⟨haR, ?_⟩
      have e1 : a = s * (a / s) := by field_simp [hsU.2.1]
      rw [e1]; exact mul_mem_nonUnits (hRξ hsR) hf
    have hm := (Submodule.span ξ (closureIdeal ξ R)).smul_mem (⟨s⁻¹, hsU.2.2⟩ : ξ) (Submodule.subset_span ha)
    rw [Subalgebra.smul_def, smul_eq_mul] at hm
    rwa [div_eq_inv_mul]
  · exact fun f hf => mem_nonUnits_of_mem_span_nonUnits hξl f (Submodule.span_mono (fun z hz => ((mem_closureIdeal hRξ).1 hz).2) hf)

theorem isNormal_residueImage_and_trdeg_eq_of_cutWithBoundaryIdeals (hB : SubalgebraSpectrumProperties k) (hCB : ConsequencesOfCut k) (hSncLogCoordProperties : SncLogCoordProperties k) {O ξ R : Subalgebra k K} {ρ : ξ →ₐ[k] K'}
    (hO : Desingularization.LogRegularModels.IsAffineChart O) (hR : R ∈ Desingularization.LogRegularModels.spec O) (hRξ : R ≤ ξ) (hξ : ξ ∈ Desingularization.LogRegularModels.spec O) (hρ : IsResidueMap ξ ρ) {r c : ℕ}
    {x : Fin r → K} {p : K} (hcut : CutWithBoundaryIdeals (fun _ => ({p} : Set K)) ξ R (fun i R => Desingularization.LogRegularModels.spanIn R {x i}) c) :
    IsNormal (residueImage ρ R) ∧ (∃ y : Fin c → K, closureIdeal ξ R = Desingularization.LogRegularModels.spanIn R (Set.range x ∪ Set.range y) ∧
      IsMinimalGeneratingSystem ξ (Fin.append x y)) ∧ (∏ i, x i) ∈ Desingularization.LogRegularModels.radical R {p} ∧
      Algebra.trdeg k K = (r + c : ℕ) + Algebra.trdeg k K' ∧ ∀ i, x i ≠ 0 := by
  obtain ⟨C, b, h, hsnc, hcl, hE⟩ := hcut
  have hEss : IsEssentiallyFiniteType R := ⟨O, hO.1, hO.2.1, hR⟩
  have hξR : ξ ∈ Desingularization.LogRegularModels.spec R := hB.mid hξ (le_of_mem_spec hR) hRξ
  have hξl := (hB.spec_iff.1 hξ).1
  subst h
  simp only [Fin.cast_eq_self] at hE
  obtain ⟨htr, _, hnorm, _, _, hMG⟩ := hCB (fun _ => {p}) ξ R ρ C.r c hEss hξR hρ ⟨C, b, hsnc, rfl, hcl⟩
  have hxe : ∀ i, ∃ a ∈ R, x i = a * C.e i := fun i =>
    mem_spanIn_singleton.1 (by rw [← hE i]; exact Submodule.subset_span rfl)
  have hex : ∀ i, ∃ a ∈ R, (C.e i : K) = a * x i := fun i =>
    mem_spanIn_singleton.1 (by rw [hE i]; exact Submodule.subset_span rfl)
  have hspan : Desingularization.LogRegularModels.spanIn R (Set.range (fun i => (C.e i : K)) ∪ Set.range (fun l => C.y (b l))) =
      Desingularization.LogRegularModels.spanIn R (Set.range x ∪ Set.range (fun l => C.y (b l))) := by
    unfold Desingularization.LogRegularModels.spanIn; congr 1
    apply le_antisymm
    · refine Submodule.span_le.2 (Set.union_subset ?_ (fun z hz => Submodule.subset_span (Or.inr hz)))
      rintro _ ⟨i, rfl⟩
      obtain ⟨a, ha, e1⟩ := hex i
      dsimp only
      rw [e1]
      have hm := (Submodule.span R (Set.range x ∪ Set.range (fun l => C.y (b l)))).smul_mem (⟨a, ha⟩ : R)
        (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
      rwa [Subalgebra.smul_def, smul_eq_mul] at hm
    · refine Submodule.span_le.2 (Set.union_subset ?_ (fun z hz => Submodule.subset_span (Or.inr hz)))
      rintro _ ⟨i, rfl⟩
      obtain ⟨a, ha, e1⟩ := hxe i
      rw [e1]
      have hm := (Submodule.span R (Set.range (fun i => (C.e i : K)) ∪ Set.range (fun l => C.y (b l)))).smul_mem
        (⟨a, ha⟩ : R) (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
      rwa [Subalgebra.smul_def, smul_eq_mul] at hm
  rw [hspan] at hcl
  have hmax : Desingularization.LogRegularModels.nonUnits ξ = Desingularization.LogRegularModels.spanIn ξ (Set.range x ∪ Set.range (fun l => C.y (b l))) := by
    rw [nonUnits_eq_spanIn_closureIdeal hB hξl hξR hRξ, hcl]
    exact congrArg (fun M : Submodule ξ K => (M : Set K)) (span_spanIn_of_le hRξ)
  refine ⟨hnorm, ⟨_, hcl, hMG x _ hmax⟩, ?_, htr, fun i h0 => ?_⟩
  · have hrad := (hSncLogCoordProperties.mem C hEss hsnc).2.2.2.2
    choose a ha hae using hxe
    have hxR : ∀ i, x i ∈ R := fun i => by
      rw [hae i]; exact R.mul_mem (ha i) ((hSncLogCoordProperties.mem C hEss hsnc).1 i).1
    rw [hrad]
    refine mem_radical_singleton.2 ⟨Subalgebra.prod_mem _ fun i _ => hxR i, 1, ∏ i, a i,
      Subalgebra.prod_mem _ fun i _ => ha i, ?_⟩
    rw [pow_one, Finset.prod_congr rfl (fun i _ => hae i), Finset.prod_mul_distrib]
  · obtain ⟨a, _, e1⟩ := hex i
    rw [h0, mul_zero] at e1
    exact (C.e i).ne_zero e1

end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartBlowupSnc
