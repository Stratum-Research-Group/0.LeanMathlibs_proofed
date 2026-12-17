import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundedIdeals
open Pointwise
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm
universe u

theorem existsIdealOfLocalRootsOfMaxNorm (k : Type u) [CommRing k] (hB : ChartAxioms k) (hVar : VarietyProperties k) (hId : IdealSheafProperties k) (hI : IntegralClosureProperties k)
    (hV : ValuativeCriterion k) (hP : ValuativePointProperties k) : ExistsIdealOfLocalRootsOfMaxNorm k := by
  intro K _ _ _ jj F O G hO hG hloc
  have hOX : O ⊆ F.X := hO.1
  have hOO : IsOpenSubspace O O := ⟨subset_rfl, hO.2⟩
  have hXX : IsOpenSubspace F.X F.X := ⟨subset_rfl, fun R hR => hVar.pt F.var hR⟩
  have hc : ∀ R : Subalgebra k K, ∃ (A : Subalgebra k K) (d : ℕ) (T : Finset K), 0 < d ∧
      ((R ∈ O ∧ (1 : K) ∉ pullback F.X F.π R) → IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ O ∧ (∀ f ∈ T, f ∈ A) ∧
        IsCosupportedIn (spec A) (fun R' => spanIn R' (T : Set K)) (pullback F.X F.π) ∧
        ∀ w ∈ boundaryTube F (spec A), G w ^ d = ⨆ f ∈ T, w.v f) := by
    intro R
    by_cases h : R ∈ O ∧ (1 : K) ∉ pullback F.X F.π R
    · obtain ⟨A, hA, hRA, hAO, d, T, hd, hTA, hcos, hv⟩ := hloc R h.1 h.2
      exact ⟨A, d, T, hd, fun _ => ⟨hA, hRA, hAO, hTA, hcos, hv⟩⟩
    · exact ⟨⊥, 1, ∅, one_pos, fun h' => absurd h' h⟩
  choose Ach dd TT hdd hprop using hc
  let U : Subalgebra k K → PointSpace k K := fun R =>
    {R' | (R ∈ O ∧ (1 : K) ∉ pullback F.X F.π R) ∧ R' ∈ spec (Ach R)}
  have hU : ∀ R, IsOpenSubspace (U R) F.X := by
    intro R
    refine ⟨fun R' hR' => hOX ((hprop R hR'.1).2.2.1 hR'.2), fun R' hR' => ?_⟩
    exact ⟨Ach R, (hprop R hR'.1).1, hR'.2, fun R'' h'' => ⟨hR'.1, h''⟩⟩
  obtain ⟨s, hs, hsU⟩ := hVar.subcover U F.var hU
  have hcov : ∀ R ∈ O, (1 : K) ∉ pullback F.X F.π R →
      ∃ i ∈ s, (i ∈ O ∧ (1 : K) ∉ pullback F.X F.π i) ∧ R ∈ spec (Ach i) := by
    intro R hRO hRz
    have hm : R ∈ ⋃ i, U i := Set.mem_iUnion.2 ⟨R, ⟨hRO, hRz⟩, (hprop R ⟨hRO, hRz⟩).2.1⟩
    rw [hsU] at hm
    simp only [Set.mem_iUnion] at hm
    obtain ⟨i, hi, hRi⟩ := hm
    exact ⟨i, hi, hRi.1, hRi.2⟩
  obtain ⟨D, hD, hdvd⟩ : ∃ D : ℕ, 0 < D ∧ ∀ i ∈ s, dd i ∣ D :=
    ⟨∏ i ∈ hs.toFinset, dd i, Finset.prod_pos (fun i _ => hdd i),
      fun i hi => Finset.dvd_prod_of_mem _ (hs.mem_toFinset.2 hi)⟩
  have hJ : ∀ i ∈ s, (i ∈ O ∧ (1 : K) ∉ pullback F.X F.π i) → ∃ e : ℕ, D = dd i * e ∧
      ∀ R' ∈ spec (Ach i), boundedIdeal F O G D R' = idealIntegralClosure R' ((TT i : Set K) ^ e) := by
    intro i hi hci
    obtain ⟨e, he⟩ := hdvd i hi
    obtain ⟨hA, -, hAO, hTA, hcos, hv⟩ := hprop i hci
    refine ⟨e, he, ?_⟩
    rw [he]
    exact boundedIdeal_eq_idealIntegralClosure_pow hB hVar hId hI hV hP F O G hOX hG hA hAO hTA hcos hv
  have hIdl : IsCoherentIdeal O (boundedIdeal F O G D) := by
    apply hId.loc
    intro R hRO
    by_cases hRz : (1 : K) ∈ pullback F.X F.π R
    · rw [hId.pull_self F.var F.idl (hOX hRO)] at hRz
      obtain ⟨A, hA, hRA, hAU⟩ := (hId.unit_open hXX F.idl).1.2 R ⟨hOX hRO, hRz⟩
      refine ⟨A, {1}, hA, hRA, ⟨Set.singleton_subset_iff.2 A.one_mem, fun R' hR' => ?_⟩,
        ⟨1, rfl, one_ne_zero⟩⟩
      rw [boundedIdeal_eq_of_one_mem_boundaryIdeal hP hId F O G D hOX (hAU hR').1 (hAU hR').2, spanIn_one]
    · obtain ⟨i, hi, hci, hRi⟩ := hcov R hRO hRz
      obtain ⟨e, -, hJe⟩ := hJ i hi hci
      obtain ⟨hA, -, hAO, hTA, -, hv⟩ := hprop i hci
      have hT'A : (TT i : Set K) ^ e ⊆ Ach i := pow_subset (Ach i) _ hTA e
      obtain ⟨g, hg, hg0⟩ := exists_ne_zero_of_one_not_mem_pullback hVar hV F O G hG hA hAO hv hRi hRz
      refine ⟨Ach i, idealIntegralClosure (Ach i) ((TT i : Set K) ^ e), hA, hRi,
        ⟨fun x hx => (hI.sub hA.2.2 hT'A hx).1, fun R' hR' => ?_⟩, ⟨g ^ e, ?_, pow_ne_zero e hg0⟩⟩
      · rw [hJe R' hR']
        exact hI.loc ((hB.spec_iff (A := Ach i) (R := R')).1 hR').2
      · apply (hI.span (R := Ach i) (I := (TT i : Set K) ^ e)).2.2.1
        exact Submodule.subset_span (Set.pow_mem_pow (by exact_mod_cast hg))
  refine ⟨D, boundedIdeal F O G D, hD, hIdl, ?_, ?_⟩
  · intro R hRO f hf
    by_cases hRz : (1 : K) ∈ pullback F.X F.π R
    · rw [hId.pull_self F.var F.idl (hOX hRO)] at hRz hf
      rw [boundedIdeal_eq_of_one_mem_boundaryIdeal hP hId F O G D hOX (hOX hRO) hRz]
      have hfR : f ∈ R := (hId.at_pt hXX F.idl (hOX hRO)).1 hf
      exact ⟨hfR, 1, by rw [pow_one]; exact Submodule.subset_span hfR⟩
    · obtain ⟨i, hi, hci, hRi⟩ := hcov R hRO hRz
      obtain ⟨e, -, hJe⟩ := hJ i hi hci
      obtain ⟨-, -, -, -, hcos, -⟩ := hprop i hci
      rw [hJe R hRi]
      obtain ⟨hfR, n, hn⟩ := hcos R hRi hf
      rw [spanIn_spanIn] at hn
      refine ⟨hfR, n * e, ?_⟩
      rw [(hI.span (R := R) (I := (TT i : Set K) ^ e)).1]
      apply (hI.span (R := R) (I := (TT i : Set K) ^ e)).2.2.1
      have := Submodule.pow_mem_pow _ hn e
      rw [Submodule.span_pow, ← pow_mul] at this
      exact this
  · intro w hw
    obtain ⟨hwX, hwπ, R0, ⟨hR0O, hR0z⟩, hc0⟩ := hw
    have hw' : w ∈ boundaryTube F O := ⟨hwX, hwπ, R0, ⟨hR0O, hR0z⟩, hc0⟩
    obtain ⟨i, hi, hci, hRi⟩ := hcov R0 hR0O hR0z
    obtain ⟨e, he, hJe⟩ := hJ i hi hci
    obtain ⟨-, -, -, hTA, -, hv⟩ := hprop i hci
    have hwA : w ∈ boundaryTube F (spec (Ach i)) := ⟨hwX, hwπ, R0, ⟨hRi, hR0z⟩, hc0⟩
    rw [hP.norm_res F.var hOX ⟨R0, hR0O, hc0⟩]
    obtain ⟨hJR, -, T, hTfin, ⟨t, htT, -⟩, hJT⟩ := hId.at_pt hOO hIdl hR0O
    have hTR : T ⊆ R0 := fun x hx => hJR (by rw [hJT]; exact Submodule.subset_span hx)
    obtain ⟨⟨g', hg'T, hg'v⟩, hle⟩ := hP.norm F.var (hOX hR0O) hc0 hTfin ⟨t, htT⟩ hTR hJT
    apply le_antisymm
    · have hpos : 0 < ⨆ f ∈ TT i, w.v f := by rw [← hv w hwA]; exact pow_pos (hG w hw') _
      obtain ⟨g, hg, h1, -⟩ := exists_iSup_eq_of_pos (TT i) w.v w.nonneg hpos
      have hAR : Ach i ≤ R0 := ((hB.spec_iff (A := Ach i) (R := R0)).1 hRi).2.1
      have hgR : g ∈ w.R := hc0.1 (hAR (hTA g hg))
      have hmem : g ^ e ∈ boundedIdeal F O G D R0 := by
        rw [hJe R0 hRi]
        apply (hI.span (R := R0) (I := (TT i : Set K) ^ e)).2.2.1
        exact Submodule.subset_span (Set.pow_mem_pow (by exact_mod_cast hg))
      have := hle _ hmem
      rw [toFun_pow w hgR, ← h1, ← hv w hwA, ← pow_mul, ← he] at this
      exact this
    · rw [hg'v]
      have hmem : g' ∈ boundedIdeal F O G D R0 := by rw [hJT]; exact Submodule.subset_span hg'T
      exact hmem.2 w hw' hc0

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
