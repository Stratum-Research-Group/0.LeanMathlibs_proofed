import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DescendedNorm
open Pointwise
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
universe u

theorem isCoherentIdeal_boundedIdeal_of_locally_sup {k : Type u} [CommRing k] (hB : ChartAxioms k) (hVar : VarietyProperties k) (hId : IdealSheafProperties k) (hI : IntegralClosureProperties k)
    (hV : ValuativeCriterion k) (hP : ValuativePointProperties k) {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {jj : ℕ}
    (F : EquivariantBoundaryVariety k K jj) (O : PointSpace k K) (G : LocalSeminorm k K → ℝ) (hO : IsOpenSubspace O F.X)
    (hloc : ∀ R ∈ O, (1 : K) ∉ pullback F.X F.π R → ∃ Ach : Subalgebra k K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart Ach ∧ R ∈ spec Ach ∧ spec Ach ⊆ O ∧
      ∃ T : Finset K, (∀ f ∈ T, f ∈ Ach) ∧
        IsCosupportedIn (spec Ach) (fun R' => spanIn R' (T : Set K)) (pullback F.X F.π) ∧
        ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F (spec Ach), 0 < G w ∧ G w = ⨆ f ∈ T, w.v f) :
    IsCoherentIdeal O (boundedIdeal F O G 1) ∧ IsCosupportedIn O (boundedIdeal F O G 1) (pullback F.X F.π) ∧
      ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F O, G w = idealNorm O (boundedIdeal F O G 1) w := by
  have hOX : O ⊆ F.X := hO.1
  have hOO : IsOpenSubspace O O := ⟨subset_rfl, hO.2⟩
  have hXX : IsOpenSubspace F.X F.X := ⟨subset_rfl, fun R hR => hVar.pt F.var hR⟩
  have hG : ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F O, 0 < G w := by
    rintro w ⟨hwX, hwπ, R0, ⟨hR0O, hR0z⟩, hc0⟩
    obtain ⟨A, -, hRA, -, T, -, -, hv⟩ := hloc R0 hR0O hR0z
    exact (hv w ⟨hwX, hwπ, R0, ⟨hRA, hR0z⟩, hc0⟩).1
  have hc : ∀ R : Subalgebra k K, ∃ (A : Subalgebra k K) (T : Finset K),
      ((R ∈ O ∧ (1 : K) ∉ pullback F.X F.π R) → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ O ∧ (∀ f ∈ T, f ∈ A) ∧
        IsCosupportedIn (spec A) (fun R' => spanIn R' (T : Set K)) (pullback F.X F.π) ∧
        ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F (spec A), G w ^ 1 = ⨆ f ∈ T, w.v f) := by
    intro R
    by_cases h : R ∈ O ∧ (1 : K) ∉ pullback F.X F.π R
    · obtain ⟨A, hA, hRA, hAO, T, hTA, hcos, hv⟩ := hloc R h.1 h.2
      exact ⟨A, T, fun _ => ⟨hA, hRA, hAO, hTA, hcos, fun w hw => by rw [pow_one]; exact (hv w hw).2⟩⟩
    · exact ⟨⊥, ∅, fun h' => absurd h' h⟩
  choose Ach TT hprop using hc
  have hcov : ∀ R ∈ O, (1 : K) ∉ pullback F.X F.π R →
      ∃ i, (i ∈ O ∧ (1 : K) ∉ pullback F.X F.π i) ∧ R ∈ spec (Ach i) := by
    intro R hRO hRz
    exact ⟨R, ⟨hRO, hRz⟩, (hprop R ⟨hRO, hRz⟩).2.1⟩
  have hJ : ∀ i, (i ∈ O ∧ (1 : K) ∉ pullback F.X F.π i) →
      ∀ R' ∈ spec (Ach i), boundedIdeal F O G 1 R' = idealIntegralClosure R' ((TT i : Set K) ^ 1) := by
    intro i hci
    obtain ⟨hA, -, hAO, hTA, hcos, hv⟩ := hprop i hci
    have := boundedIdeal_eq_idealIntegralClosure_pow hB hVar hId hI hV hP F O G hOX hG hA hAO hTA hcos hv (e := 1)
    simpa using this
  have hIdl : IsCoherentIdeal O (boundedIdeal F O G 1) := by
    apply hId.loc
    intro R hRO
    by_cases hRz : (1 : K) ∈ pullback F.X F.π R
    · rw [hId.pull_self F.var F.idl (hOX hRO)] at hRz
      obtain ⟨A, hA, hRA, hAU⟩ := (hId.unit_open hXX F.idl).1.2 R ⟨hOX hRO, hRz⟩
      refine ⟨A, {1}, hA, hRA, ⟨Set.singleton_subset_iff.2 A.one_mem, fun R' hR' => ?_⟩,
        ⟨1, rfl, one_ne_zero⟩⟩
      rw [boundedIdeal_eq_of_one_mem_boundaryIdeal hP hId F O G 1 hOX (hAU hR').1 (hAU hR').2, spanIn_one]
    · obtain ⟨i, hci, hRi⟩ := hcov R hRO hRz
      have hJe := hJ i hci
      obtain ⟨hA, -, hAO, hTA, -, hv⟩ := hprop i hci
      have hT'A : (TT i : Set K) ^ 1 ⊆ Ach i := pow_subset (Ach i) _ hTA 1
      obtain ⟨g, hg, hg0⟩ := exists_ne_zero_of_one_not_mem_pullback hVar hV F O G hG hA hAO hv hRi hRz
      refine ⟨Ach i, idealIntegralClosure (Ach i) ((TT i : Set K) ^ 1), hA, hRi,
        ⟨fun x hx => (hI.sub hA.2.2 hT'A hx).1, fun R' hR' => ?_⟩, ⟨g ^ 1, ?_, pow_ne_zero 1 hg0⟩⟩
      · rw [hJe R' hR']
        exact hI.loc ((hB.spec_iff (A := Ach i) (R := R')).1 hR').2
      · apply (hI.span (R := Ach i) (I := (TT i : Set K) ^ 1)).2.2.1
        exact Submodule.subset_span (Set.pow_mem_pow (by exact_mod_cast hg))
  refine ⟨hIdl, ?_, ?_⟩
  · intro R hRO f hf
    by_cases hRz : (1 : K) ∈ pullback F.X F.π R
    · rw [hId.pull_self F.var F.idl (hOX hRO)] at hRz hf
      rw [boundedIdeal_eq_of_one_mem_boundaryIdeal hP hId F O G 1 hOX (hOX hRO) hRz]
      have hfR : f ∈ R := (hId.at_pt hXX F.idl (hOX hRO)).1 hf
      exact ⟨hfR, 1, by rw [pow_one]; exact Submodule.subset_span hfR⟩
    · obtain ⟨i, hci, hRi⟩ := hcov R hRO hRz
      have hJe := hJ i hci
      obtain ⟨-, -, -, -, hcos, -⟩ := hprop i hci
      rw [hJe R hRi]
      obtain ⟨hfR, n, hn⟩ := hcos R hRi hf
      rw [spanIn_spanIn] at hn
      refine ⟨hfR, n * 1, ?_⟩
      rw [(hI.span (R := R) (I := (TT i : Set K) ^ 1)).1]
      apply (hI.span (R := R) (I := (TT i : Set K) ^ 1)).2.2.1
      have := Submodule.pow_mem_pow _ hn 1
      rw [Submodule.span_pow, ← pow_mul] at this
      exact this
  · intro w hw
    obtain ⟨hwX, hwπ, R0, ⟨hR0O, hR0z⟩, hc0⟩ := hw
    have hw' : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F O := ⟨hwX, hwπ, R0, ⟨hR0O, hR0z⟩, hc0⟩
    obtain ⟨i, hci, hRi⟩ := hcov R0 hR0O hR0z
    have hJe := hJ i hci
    obtain ⟨-, -, -, hTA, -, hv⟩ := hprop i hci
    have hwA : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F (spec (Ach i)) := ⟨hwX, hwπ, R0, ⟨hRi, hR0z⟩, hc0⟩
    rw [hP.norm_res F.var hOX ⟨R0, hR0O, hc0⟩]
    obtain ⟨hJR, -, T, hTfin, ⟨t, htT, -⟩, hJT⟩ := hId.at_pt hOO hIdl hR0O
    have hTR : T ⊆ R0 := fun x hx => hJR (by rw [hJT]; exact Submodule.subset_span hx)
    obtain ⟨⟨g', hg'T, hg'v⟩, hle⟩ := hP.norm F.var (hOX hR0O) hc0 hTfin ⟨t, htT⟩ hTR hJT
    apply le_antisymm
    · have hpos : 0 < ⨆ f ∈ TT i, w.v f := by rw [← hv w hwA, pow_one]; exact hG w hw'
      obtain ⟨g, hg, h1, -⟩ := exists_iSup_eq_of_pos (TT i) w.v w.nonneg hpos
      have hmem : g ^ 1 ∈ boundedIdeal F O G 1 R0 := by
        rw [hJe R0 hRi]
        apply (hI.span (R := R0) (I := (TT i : Set K) ^ 1)).2.2.1
        exact Submodule.subset_span (Set.pow_mem_pow (by exact_mod_cast hg))
      have := hle _ hmem
      rw [pow_one, ← h1, ← hv w hwA, pow_one] at this
      exact this
    · rw [hg'v]
      have hmem : g' ∈ boundedIdeal F O G 1 R0 := by rw [hJT]; exact Submodule.subset_span hg'T
      have := hmem.2 w hw' hc0
      rw [pow_one] at this
      exact this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
