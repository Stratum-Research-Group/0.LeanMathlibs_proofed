import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.HomogeneousGenerators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.HomogeneousGenerators end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.HomogeneousGenerators
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence

open Pointwise
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.AdmissibleIdealOfRootNorm
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.HomogeneousGenerators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm 
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.AdmissibleIdealOfRootNorm.exists_isAdmissibleIdeal_pow_eq_idealNorm {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hVar : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k)
    (hId : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties k) (hI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IntegralClosureProperties k) (hV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion k) (hP : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k) (hII : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IntegralClosureInvariant k) {jj : ℕ} (F : EquivariantBoundaryVariety k K jj)
    (G : LocalSeminorm k K → ℝ) (hG : ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F F.X, 0 < G w)
    (hloc : ∀ R ∈ F.X, (1 : K) ∉ pullback F.X F.π R → ∃ Ach, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart Ach ∧ F.G.IsHomogeneous Ach ∧ R ∈ spec Ach ∧ spec Ach ⊆ F.X ∧
      ∃ (d : ℕ) (T : Finset K), 0 < d ∧ (∀ f ∈ T, f ∈ Ach ∧ IsHomogeneous F.G f) ∧
        IsCosupportedIn (spec Ach) (fun R' => spanIn R' (T : Set K)) (pullback F.X F.π) ∧
        ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F (spec Ach), G w ^ d = ⨆ f ∈ T, w.v f) :
    ∃ (D : ℕ) (J : IdealSheaf k K), 0 < D ∧ F.IsAdmissibleIdeal F.X J ∧ ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F F.X, G w ^ D = idealNorm F.X J w := by
  have hOX : F.X ⊆ F.X := subset_rfl
  have hXX : IsOpenSubspace F.X F.X := ⟨subset_rfl, fun R hR => hVar.pt F.var hR⟩
  have hc : ∀ R : Subalgebra k K, ∃ (A : Subalgebra k K) (d : ℕ) (T : Finset K), 0 < d ∧
      ((R ∈ F.X ∧ (1 : K) ∉ pullback F.X F.π R) → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ F.G.IsHomogeneous A ∧ R ∈ spec A ∧ spec A ⊆ F.X ∧
        (∀ f ∈ T, f ∈ A ∧ IsHomogeneous F.G f) ∧
        IsCosupportedIn (spec A) (fun R' => spanIn R' (T : Set K)) (pullback F.X F.π) ∧
        ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F (spec A), G w ^ d = ⨆ f ∈ T, w.v f) := by
    intro R
    by_cases h : R ∈ F.X ∧ (1 : K) ∉ pullback F.X F.π R
    · obtain ⟨A, hA, hAi, hRA, hAO, d, T, hd, hTA, hcos, hv⟩ := hloc R h.1 h.2
      exact ⟨A, d, T, hd, fun _ => ⟨hA, hAi, hRA, hAO, hTA, hcos, hv⟩⟩
    · exact ⟨⊥, 1, ∅, one_pos, fun h' => absurd h' h⟩
  choose Ach dd TT hdd hprop using hc
  let U : Subalgebra k K → PointSpace k K := fun R =>
    {R' | (R ∈ F.X ∧ (1 : K) ∉ pullback F.X F.π R) ∧ R' ∈ spec (Ach R)}
  have hU : ∀ R, IsOpenSubspace (U R) F.X := by
    intro R
    refine ⟨fun R' hR' => (hprop R hR'.1).2.2.2.1 hR'.2, fun R' hR' => ?_⟩
    exact ⟨Ach R, (hprop R hR'.1).1, hR'.2, fun R'' h'' => ⟨hR'.1, h''⟩⟩
  obtain ⟨s, hs, hsU⟩ := hVar.subcover U F.var hU
  have hcov : ∀ R ∈ F.X, (1 : K) ∉ pullback F.X F.π R →
      ∃ i ∈ s, (i ∈ F.X ∧ (1 : K) ∉ pullback F.X F.π i) ∧ R ∈ spec (Ach i) := by
    intro R hRO hRz
    have hm : R ∈ ⋃ i, U i := Set.mem_iUnion.2 ⟨R, ⟨hRO, hRz⟩, (hprop R ⟨hRO, hRz⟩).2.2.1⟩
    rw [hsU] at hm
    simp only [Set.mem_iUnion] at hm
    obtain ⟨i, hi, hRi⟩ := hm
    exact ⟨i, hi, hRi.1, hRi.2⟩
  obtain ⟨D, hD, hdvd⟩ : ∃ D : ℕ, 0 < D ∧ ∀ i ∈ s, dd i ∣ D :=
    ⟨∏ i ∈ hs.toFinset, dd i, Finset.prod_pos (fun i _ => hdd i),
      fun i hi => Finset.dvd_prod_of_mem _ (hs.mem_toFinset.2 hi)⟩
  have hJ : ∀ i ∈ s, (i ∈ F.X ∧ (1 : K) ∉ pullback F.X F.π i) → ∃ e : ℕ, D = dd i * e ∧
      ∀ R' ∈ spec (Ach i), boundedIdeal F F.X G D R' = idealIntegralClosure R' ((TT i : Set K) ^ e) := by
    intro i hi hci
    obtain ⟨e, he⟩ := hdvd i hi
    obtain ⟨hA, -, -, hAO, hTA, hcos, hv⟩ := hprop i hci
    refine ⟨e, he, ?_⟩
    rw [he]
    exact boundedIdeal_eq_idealIntegralClosure_pow hB hVar hId hI hV hP F F.X G hOX hG hA hAO (fun f hf => (hTA f hf).1) hcos hv
  have hIdl : IsCoherentIdeal F.X (boundedIdeal F F.X G D) := by
    apply hId.loc
    intro R hRO
    by_cases hRz : (1 : K) ∈ pullback F.X F.π R
    · rw [hId.pull_self F.var F.idl hRO] at hRz
      obtain ⟨A, hA, hRA, hAU⟩ := (hId.unit_open hXX F.idl).1.2 R ⟨hRO, hRz⟩
      refine ⟨A, {1}, hA, hRA, ⟨Set.singleton_subset_iff.2 A.one_mem, fun R' hR' => ?_⟩,
        ⟨1, rfl, one_ne_zero⟩⟩
      rw [boundedIdeal_eq_of_one_mem_boundaryIdeal hP hId F F.X G D hOX (hAU hR').1 (hAU hR').2, spanIn_one]
    · obtain ⟨i, hi, hci, hRi⟩ := hcov R hRO hRz
      obtain ⟨e, -, hJe⟩ := hJ i hi hci
      obtain ⟨hA, -, -, hAO, hTA, -, hv⟩ := hprop i hci
      have hT'A : (TT i : Set K) ^ e ⊆ Ach i := pow_subset (Ach i) _ (fun f hf => (hTA f hf).1) e
      obtain ⟨g, hg, hg0⟩ := exists_ne_zero_of_one_not_mem_pullback hVar hV F F.X G hG hA hAO hv hRi hRz
      refine ⟨Ach i, idealIntegralClosure (Ach i) ((TT i : Set K) ^ e), hA, hRi,
        ⟨fun x hx => (hI.sub hA.2.2 hT'A hx).1, fun R' hR' => ?_⟩, ⟨g ^ e, ?_, pow_ne_zero e hg0⟩⟩
      · rw [hJe R' hR']
        exact hI.loc ((hB.spec_iff (A := Ach i) (R := R')).1 hR').2
      · apply (hI.span (R := Ach i) (I := (TT i : Set K) ^ e)).2.2.1
        exact Submodule.subset_span (Set.pow_mem_pow (by exact_mod_cast hg))
  have hInv : F.G.IsHomogeneousIdeal F.X (boundedIdeal F F.X G D) := by
    apply hId.inv_loc
    intro R hRO
    by_cases hRz : (1 : K) ∈ pullback F.X F.π R
    · rw [hId.pull_self F.var F.idl hRO] at hRz
      obtain ⟨A, hA, hAi, hRA, hAU⟩ := (hId.unit_open hXX F.idl).2.2 F.G F.inv F.πinv R ⟨hRO, hRz⟩
      refine ⟨A, {1}, hA, hAi, hRA, ⟨Set.singleton_subset_iff.2 A.one_mem, fun R' hR' => ?_⟩, ?_⟩
      · rw [boundedIdeal_eq_of_one_mem_boundaryIdeal hP hId F F.X G D hOX (hAU hR').1 (hAU hR').2, spanIn_one]
      · rintro f rfl; exact GradingProperties.isHomogeneous_one F.G
    · obtain ⟨i, hi, hci, hRi⟩ := hcov R hRO hRz
      obtain ⟨e, -, hJe⟩ := hJ i hi hci
      obtain ⟨hA, hAi, -, hAO, hTA, -, hv⟩ := hprop i hci
      have hT'A : (TT i : Set K) ^ e ⊆ Ach i := pow_subset (Ach i) _ (fun f hf => (hTA f hf).1) e
      have hT'h : ∀ f ∈ (TT i : Set K) ^ e, IsHomogeneous F.G f := isHomogeneous_of_mem_pow F.G _ (fun f hf => (hTA f hf).2) e
      obtain ⟨g, hg, hg0⟩ := exists_ne_zero_of_one_not_mem_pullback hVar hV F F.X G hG hA hAO hv hRi hRz
      have hge : g ^ e ∈ (TT i : Set K) ^ e := Set.pow_mem_pow (by exact_mod_cast hg)
      let J0 : IdealSheaf k K := fun R' => spanIn R' ((TT i : Set K) ^ e)
      have hJ0 : IsCoherentIdeal (spec (Ach i)) J0 := hId.loc fun R' hR' =>
        ⟨Ach i, (TT i : Set K) ^ e, hA, hR', ⟨hT'A, fun _ _ => rfl⟩, ⟨g ^ e, hge, pow_ne_zero e hg0⟩⟩
      have hJ0i : F.G.IsHomogeneousIdeal (spec (Ach i)) J0 := hId.inv_loc fun R' hR' =>
        ⟨Ach i, (TT i : Set K) ^ e, hA, hAi, hR', ⟨hT'A, fun _ _ => rfl⟩, hT'h⟩
      obtain ⟨S, hSA, hSh, hS⟩ := hII hJ0 hJ0i (Ach i) hA hAi subset_rfl
      refine ⟨Ach i, S, hA, hAi, hRi, ⟨hSA, fun R' hR' => ?_⟩, hSh⟩
      rw [hJe R' hR', ← hS R' hR']
      exact ((hI.span (R := R') (I := (TT i : Set K) ^ e)).2.1).symm
  refine ⟨D, boundedIdeal F F.X G D, hD, ⟨hIdl, hInv, ?_⟩, ?_⟩
  · intro R hRO f hf
    by_cases hRz : (1 : K) ∈ pullback F.X F.π R
    · rw [hId.pull_self F.var F.idl hRO] at hRz hf
      rw [boundedIdeal_eq_of_one_mem_boundaryIdeal hP hId F F.X G D hOX hRO hRz]
      have hfR : f ∈ R := (hId.at_pt hXX F.idl hRO).1 hf
      exact ⟨hfR, 1, by rw [pow_one]; exact Submodule.subset_span hfR⟩
    · obtain ⟨i, hi, hci, hRi⟩ := hcov R hRO hRz
      obtain ⟨e, -, hJe⟩ := hJ i hi hci
      obtain ⟨-, -, -, -, -, hcos, -⟩ := hprop i hci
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
    have hw' : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F F.X := ⟨hwX, hwπ, R0, ⟨hR0O, hR0z⟩, hc0⟩
    obtain ⟨i, hi, hci, hRi⟩ := hcov R0 hR0O hR0z
    obtain ⟨e, he, hJe⟩ := hJ i hi hci
    obtain ⟨-, -, -, -, hTA, -, hv⟩ := hprop i hci
    have hwA : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F (spec (Ach i)) := ⟨hwX, hwπ, R0, ⟨hRi, hR0z⟩, hc0⟩
    obtain ⟨hJR, -, T, hTfin, ⟨t, htT, -⟩, hJT⟩ := hId.at_pt hXX hIdl hR0O
    have hTR : T ⊆ R0 := fun x hx => hJR (by rw [hJT]; exact Submodule.subset_span hx)
    obtain ⟨⟨g', hg'T, hg'v⟩, hle⟩ := hP.norm F.var hR0O hc0 hTfin ⟨t, htT⟩ hTR hJT
    apply le_antisymm
    · have hpos : 0 < ⨆ f ∈ TT i, w.v f := by rw [← hv w hwA]; exact pow_pos (hG w hw') _
      obtain ⟨g, hg, h1, -⟩ := exists_iSup_eq_of_pos (TT i) w.v w.nonneg hpos
      have hAR : Ach i ≤ R0 := ((hB.spec_iff (A := Ach i) (R := R0)).1 hRi).2.1
      have hgR : g ∈ w.R := hc0.1 (hAR (hTA g hg).1)
      have hmem : g ^ e ∈ boundedIdeal F F.X G D R0 := by
        rw [hJe R0 hRi]
        apply (hI.span (R := R0) (I := (TT i : Set K) ^ e)).2.2.1
        exact Submodule.subset_span (Set.pow_mem_pow (by exact_mod_cast hg))
      have := hle _ hmem
      rw [toFun_pow w hgR, ← h1, ← hv w hwA, ← pow_mul, ← he] at this
      exact this
    · rw [hg'v]
      have hmem : g' ∈ boundedIdeal F F.X G D R0 := by rw [hJT]; exact Submodule.subset_span hg'T
      exact hmem.2 w hw' hc0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.AdmissibleIdealOfRootNorm.existsAdmissibleIdealOfLocalRootNorm_of_chartAxioms (k : Type u) [CommRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hVar : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) (hId : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties k) (hI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IntegralClosureProperties k)
    (hV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion k) (hP : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k) (hII : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IntegralClosureInvariant k) : TorsorDescent.TubeSupremum.ExistsAdmissibleIdealOfLocalRootNorm k := by
  intro K _ _ _ jj F G J d hd hJ hc hGpos hGJ hloc
  have hXX : IsOpenSubspace F.X F.X := ⟨subset_rfl, fun R hR => hVar.pt F.var hR⟩
  apply exists_isAdmissibleIdeal_pow_eq_idealNorm hB hVar hId hI hV hP hII F G hGpos
  intro R hR hRz
  obtain ⟨Ach, hA, hAi, hRA, hAX, d', T, hd', hT, hv⟩ := hloc R hR hRz
  obtain ⟨d'', T'', hd'', hT'', hcos, hv''⟩ := exists_homogeneous_generators_isCosupportedIn hB hId hP F G J hd hJ hc hXX hGpos hGJ hA hAi hAX hd' hT hv
  exact ⟨Ach, hA, hAi, hRA, hAX, d'', T'', hd'', hT'', hcos, hv''⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.AdmissibleIdealOfRootNorm
