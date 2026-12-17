import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealNormOnCharts
open scoped BigOperators
open Filter Topology
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IdealNormsSeparateTube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem ne_top_of_idealNorm_lt_one (hp : ValuativePointProperties k) {V : BirationalSpace k K} {P : IdealSheaf k K} {w : SeminormPoint k K} {x}
    (hVv : IsNormalSeparatedVariety V) (hP : IsCoherentIdeal V P) (hx : x ∈ V) (cx : w.HasCenterOn x) (h1 : (1 : K) ∈ P w.R)
    (hlt : idealNorm V P w < 1) : x ≠ ⊤ := by
  rintro rfl
  have e : w.R = ⊤ := top_le_iff.1 cx.1
  rw [e] at h1
  have := ((hp.norm_ops hVv hP hP ⟨⊤, hx, cx⟩).2.2.2.2.2.2 ⊤ hx cx).2 h1
  linarith

theorem le_of_idealNorm_eq_of_isCosupportedIn (hi : IdealSheafProperties k) (hp : ValuativePointProperties k) {V : BirationalSpace k K} {P : IdealSheaf k K} {w w' : SeminormPoint k K} {x x'}
    (hV : IsOpenIn V V) (hVv : IsNormalSeparatedVariety V) (hP : IsCoherentIdeal V P) (hx : x ∈ V) (cx : w.HasCenterOn x)
    (hx' : x' ∈ V) (cx' : w'.HasCenterOn x') (hxt : x ≠ ⊤) (hlt : idealNorm V P w < 1)
    (hEq : ∀ J, IsCoherentIdeal V J → IsCosupportedIn V J P → idealNorm V J w = idealNorm V J w') : x' ≤ x := by
  by_contra hn
  obtain ⟨hI, -⟩ := hi.closure hVv hx hxt
  have hJ := (hi.ops hI hP).2.1
  have hc := (hi.ops_cos hV hP hI (isCosupportedIn_self hi hV hP)).2.2.1
  have e := hEq _ hJ hc
  rw [(hp.norm_ops hVv hI hP ⟨x, hx, cx⟩).2.1, (hp.norm_ops hVv hI hP ⟨x', hx', cx'⟩).2.1] at e
  have a1 := idealNorm_lt_one_of_subset_nonUnitsIn hi hp hV hVv hI hx cx (fun f hf => hf.2 le_rfl)
  have a2 := ((hp.norm_ops hVv hI hP ⟨x', hx', cx'⟩).2.2.2.2.2.2 x' hx' cx').2
    ⟨one_mem _, fun h => (hn h).elim⟩
  rw [a2] at e
  have b1 := max_lt a1 hlt
  have b2 := le_max_left (1 : ℝ) (idealNorm V P w')
  linarith

theorem isCoherentIdeal_spanIn_powIdeal_addIdeal (hi : IdealSheafProperties k) {V : BirationalSpace k K} {P : IdealSheaf k K} {A : Subalgebra k K} {f : K}
    (hP : IsCoherentIdeal V P) (hA : IsAffineChart A) (hAV : spec A ⊆ V) (hfA : f ∈ A) (hf0 : f ≠ 0) (M : ℕ) :
    IsCoherentIdeal (spec A) (fun R => spanIn R {f}) ∧ IsCoherentIdeal (spec A) (powIdeal P M) ∧
      IsCoherentIdeal (spec A) (addIdeal (fun R => spanIn R {f}) (powIdeal P M)) := by
  have hPA : IsCoherentIdeal (spec A) P := isCoherentIdeal_of_subset hP hAV
  have hF : IsCoherentIdeal (spec A) (fun R => spanIn R {f}) :=
    hi.loc fun R hR => ⟨A, {f}, hA, hR, ⟨Set.singleton_subset_iff.2 hfA, fun _ _ => rfl⟩, f, rfl, hf0⟩
  have hPM : IsCoherentIdeal (spec A) (powIdeal P M) := (hi.ops hPA hPA).2.2.1 M
  exact ⟨hF, hPM, (hi.ops hF hPM).2.1⟩

theorem isCosupportedIn_addIdeal_spanIn_powIdeal (hi : IdealSheafProperties k) {V : BirationalSpace k K} {P : IdealSheaf k K} {A : Subalgebra k K} {f : K}
    (hVv : IsNormalSeparatedVariety V) (hP : IsCoherentIdeal V P) (hA : IsAffineChart A) (hAV : spec A ⊆ V) (hfA : f ∈ A) (hf0 : f ≠ 0)
    (M : ℕ) : IsCosupportedIn (spec A) (addIdeal (fun R => spanIn R {f}) (powIdeal P M)) (pullback V P) := by
  obtain ⟨hF, hPM, -⟩ := isCoherentIdeal_spanIn_powIdeal_addIdeal hi hP hA hAV hfA hf0 M
  have hPA : IsCoherentIdeal (spec A) P := isCoherentIdeal_of_subset hP hAV
  have h1 := (hi.ops_cos (isOpenIn_spec_of_isAffineChart hA) hPA hPA (isCosupportedIn_self hi (isOpenIn_spec_of_isAffineChart hA) hPA)).2.2.2.1 M
  have h2 := (hi.ops_cos (isOpenIn_spec_of_isAffineChart hA) hPM hF h1).2.2.1
  intro R hR
  have := h2 R hR
  rwa [hi.pull_self hVv hP (hAV hR)]

theorem idealNorm_extendFromOpen_addIdeal_eq_max (hv : VarietyProperties k) (hi : IdealSheafProperties k) (hp : ValuativePointProperties k) (hc : ClosureExtensionOfIdeal k) {V : BirationalSpace k K} {P : IdealSheaf k K}
    {A : Subalgebra k K} {f : K} {w : SeminormPoint k K} {x} (hVv : IsNormalSeparatedVariety V) (hP : IsCoherentIdeal V P) (hA : IsAffineChart A)
    (hAV : spec A ⊆ V) (hfA : f ∈ A) (hf0 : f ≠ 0) (hxA : x ∈ spec A) (cx : w.HasCenterOn x) (M : ℕ) :
    idealNorm V (extendFromOpen (spec A) (addIdeal (fun R => spanIn R {f}) (powIdeal P M))) w = max (w.v f) (idealNorm V P w ^ M) := by
  have hAv : IsNormalSeparatedVariety (spec A) := hv.spec_var hA
  have hPA : IsCoherentIdeal (spec A) P := isCoherentIdeal_of_subset hP hAV
  obtain ⟨hF, hPM, hJ0⟩ := isCoherentIdeal_spanIn_powIdeal_addIdeal hi hP hA hAV hfA hf0 M
  have hcu := hc hVv hAv hJ0
  have e1 := hp.norm_res (J := extendFromOpen (spec A) (addIdeal (fun R => spanIn R {f}) (powIdeal P M))) hVv hAV ⟨x, hxA, cx⟩
  have e2 := hp.norm_res (J := P) hVv hAV ⟨x, hxA, cx⟩
  rw [← e1, idealNorm_congr hcu.2.1 w, (hp.norm_ops hAv hF hPM ⟨x, hxA, cx⟩).2.1,
    (hp.norm_ops hAv hPA hPA ⟨x, hxA, cx⟩).2.2.1 M, e2]
  congr 1
  obtain ⟨⟨g, hg, e⟩, -⟩ := hp.norm (J := fun R => spanIn R {f}) hAv hxA cx (Set.finite_singleton f) (Set.singleton_nonempty f)
    (Set.singleton_subset_iff.2 (le_of_mem_spec hxA hfA)) rfl
  rw [e, Set.mem_singleton_iff.1 hg]

theorem toFun_eq_of_idealNorm_eq (hv : VarietyProperties k) (hi : IdealSheafProperties k) (hp : ValuativePointProperties k) (hc : ClosureExtensionOfIdeal k) {V : BirationalSpace k K} {P : IdealSheaf k K}
    {A : Subalgebra k K} {f : K} {w w' : SeminormPoint k K} {x} (hVv : IsNormalSeparatedVariety V) (hP : IsCoherentIdeal V P) (hA : IsAffineChart A)
    (hAV : spec A ⊆ V) (hfA : f ∈ A) (hf0 : f ≠ 0) (hxA : x ∈ spec A) (cx : w.HasCenterOn x) (cx' : w'.HasCenterOn x)
    (hlt : idealNorm V P w < 1) (hPe : idealNorm V P w = idealNorm V P w')
    (hEq : ∀ J, IsCoherentIdeal V J → IsCosupportedIn V J P → idealNorm V J w = idealNorm V J w') : w.v f = w'.v f := by
  have key : ∀ M : ℕ, max (w.v f) (idealNorm V P w ^ M) = max (w'.v f) (idealNorm V P w ^ M) := by
    intro M
    obtain ⟨-, -, hJ0⟩ := isCoherentIdeal_spanIn_powIdeal_addIdeal hi hP hA hAV hfA hf0 M
    have hcu := hc hVv (hv.spec_var hA) hJ0
    have e := hEq _ hcu.1 (hcu.2.2.1 P hP (isCosupportedIn_addIdeal_spanIn_powIdeal hi hVv hP hA hAV hfA hf0 M))
    rwa [idealNorm_extendFromOpen_addIdeal_eq_max hv hi hp hc hVv hP hA hAV hfA hf0 hxA cx M,
      idealNorm_extendFromOpen_addIdeal_eq_max hv hi hp hc hVv hP hA hAV hfA hf0 hxA cx' M, ← hPe] at e
  have c0 : 0 ≤ idealNorm V P w := (hp.norm_ops hVv hP hP ⟨x, hAV hxA, cx⟩).2.2.2.2.1
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one c0 hlt
  have t1 := (tendsto_const_nhds (x := w.v f)).max t
  have t2 := (tendsto_const_nhds (x := w'.v f)).max t
  rw [max_eq_left (w.nonneg f)] at t1
  rw [max_eq_left (w'.nonneg f)] at t2
  rw [show (fun M : ℕ => max (w.v f) (idealNorm V P w ^ M)) = fun M => max (w'.v f) (idealNorm V P w ^ M) from
    funext key] at t1
  exact tendsto_nhds_unique t1 t2

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IdealNormsSeparateTube
