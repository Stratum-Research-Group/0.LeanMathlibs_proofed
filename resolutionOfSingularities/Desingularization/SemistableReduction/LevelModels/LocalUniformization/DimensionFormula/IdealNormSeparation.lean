import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IdealNormBounds
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open Filter Topology
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.TubePointsSeparated
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

theorem ne_top_of_idealNorm_lt_one (hp : ValuationPointProperties vk) {V : ModelSpace vk K} {P : IdealSheaf vk K} {w : SeminormPoint vk K} {x}
    (hVv : IsSeparatedVariety V) (hP : IsCoherentIdealSheaf V P) (hx : x ∈ V) (cx : w.HasCenter x) (h1 : (1 : K) ∈ P w.R)
    (hlt : idealNorm V P w < 1) : x ≠ ⊤ := by
  rintro rfl
  have e : w.R = ⊤ := top_le_iff.1 cx.1
  rw [e] at h1
  have := ((hp.norm_ops hVv hP hP ⟨⊤, hx, cx⟩).2.2.2.2.2.2 ⊤ hx cx).2 h1
  linarith

theorem le_of_idealNorm_eq_of_isCosupportedIn (hi : IdealSheafProperties vk) (hp : ValuationPointProperties vk) {V : ModelSpace vk K} {P : IdealSheaf vk K} {w w' : SeminormPoint vk K} {x x'}
    (hV : IsOpenSubspace V V) (hVv : IsSeparatedVariety V) (hP : IsCoherentIdealSheaf V P) (hx : x ∈ V) (cx : w.HasCenter x)
    (hx' : x' ∈ V) (cx' : w'.HasCenter x') (hxt : x ≠ ⊤) (hlt : idealNorm V P w < 1)
    (hEq : ∀ J, IsCoherentIdealSheaf V J → IsCosupportedIn V J P → idealNorm V J w = idealNorm V J w') : x' ≤ x := by
  by_contra hn
  obtain ⟨⟨I, hI, hIrad⟩, -⟩ := hi.closure hVv hx hxt
  have hJ := (hi.ops hI hP).2.1
  have hc := (hi.ops_cos hV hP hI (isCosupportedIn_self hi hV hP)).2.2.1
  have e := hEq _ hJ hc
  rw [(hp.norm_ops hVv hI hP ⟨x, hx, cx⟩).2.1, (hp.norm_ops hVv hI hP ⟨x', hx', cx'⟩).2.1] at e
  have a1 := idealNorm_lt_one_of_subset_nonunitsIn hi hp hV hVv hI hx cx (fun f hf => by
    have hfx : f ∈ x := (hi.at_pt hV hI hx).1 hf
    have hrf : f ∈ radical x (I x) := ⟨hfx, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
    rw [hIrad x hx] at hrf
    exact hrf.2 le_rfl)
  have h1 : (1 : K) ∈ I x' := by
    have hr1 : (1 : K) ∈ radical x' (I x') := by
      rw [hIrad x' hx']; exact ⟨one_mem _, fun h => (hn h).elim⟩
    obtain ⟨-, N, hN⟩ := hr1
    rw [one_pow, (hi.at_pt hV hI hx').2.1] at hN
    exact hN
  have a2 := ((hp.norm_ops hVv hI hP ⟨x', hx', cx'⟩).2.2.2.2.2.2 x' hx' cx').2 h1
  rw [a2] at e
  have b1 := max_lt a1 hlt
  have b2 := le_max_left (1 : ℝ) (idealNorm V P w')
  linarith

theorem isCoherentIdealSheaf_idealAdd_span_idealPow (hi : IdealSheafProperties vk) {V : ModelSpace vk K} {P : IdealSheaf vk K} {A : Subalgebra vk.integer K} {f : K}
    (hP : IsCoherentIdealSheaf V P) (hA : IsAffineChart A) (hAV : spec A ⊆ V) (hfA : f ∈ A) (hf0 : f ≠ 0) (M : ℕ) :
    IsCoherentIdealSheaf (spec A) (fun R => span R {f}) ∧ IsCoherentIdealSheaf (spec A) (idealPow P M) ∧
      IsCoherentIdealSheaf (spec A) (idealAdd (fun R => span R {f}) (idealPow P M)) := by
  have hPA : IsCoherentIdealSheaf (spec A) P := isCoherentIdealSheaf_of_subset hP hAV
  have hF : IsCoherentIdealSheaf (spec A) (fun R => span R {f}) :=
    hi.loc fun R hR => ⟨A, {f}, hA, hR, Set.finite_singleton f, ⟨Set.singleton_subset_iff.2 hfA, fun _ _ => rfl⟩, f, rfl, hf0⟩
  have hPM : IsCoherentIdealSheaf (spec A) (idealPow P M) := (hi.ops hPA hPA).2.2.1 M
  exact ⟨hF, hPM, (hi.ops hF hPM).2.1⟩

theorem isCosupportedIn_idealAdd_span_idealPow (hi : IdealSheafProperties vk) {V : ModelSpace vk K} {P : IdealSheaf vk K} {A : Subalgebra vk.integer K} {f : K}
    (hVv : IsSeparatedVariety V) (hP : IsCoherentIdealSheaf V P) (hA : IsAffineChart A) (hAV : spec A ⊆ V) (hfA : f ∈ A) (hf0 : f ≠ 0)
    (M : ℕ) : IsCosupportedIn (spec A) (idealAdd (fun R => span R {f}) (idealPow P M)) (pullback V P) := by
  obtain ⟨hF, hPM, -⟩ := isCoherentIdealSheaf_idealAdd_span_idealPow hi hP hA hAV hfA hf0 M
  have hPA : IsCoherentIdealSheaf (spec A) P := isCoherentIdealSheaf_of_subset hP hAV
  have h1 := (hi.ops_cos (isOpenSubspace_spec hA) hPA hPA (isCosupportedIn_self hi (isOpenSubspace_spec hA) hPA)).2.2.2.1 M
  have h2 := (hi.ops_cos (isOpenSubspace_spec hA) hPM hF h1).2.2.1
  intro R hR
  have := h2 R hR
  rwa [hi.pull_self hVv hP (hAV hR)]

theorem idealNorm_extendFrom_idealAdd_span_idealPow (hv : VarietyProperties vk) (hi : IdealSheafProperties vk) (hp : ValuationPointProperties vk) (hc : ExtendByClosureProperties vk) {V : ModelSpace vk K} {P : IdealSheaf vk K}
    {A : Subalgebra vk.integer K} {f : K} {w : SeminormPoint vk K} {x} (hVv : IsSeparatedVariety V) (hP : IsCoherentIdealSheaf V P) (hA : IsAffineChart A)
    (hAV : spec A ⊆ V) (hfA : f ∈ A) (hf0 : f ≠ 0) (hxA : x ∈ spec A) (cx : w.HasCenter x) (M : ℕ) :
    idealNorm V (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom (spec A) (idealAdd (fun R => span R {f}) (idealPow P M))) w = max (w.v f) (idealNorm V P w ^ M) := by
  have hAv : IsSeparatedVariety (spec A) := hv.spec_var hA
  have hPA : IsCoherentIdealSheaf (spec A) P := isCoherentIdealSheaf_of_subset hP hAV
  obtain ⟨hF, hPM, hJ0⟩ := isCoherentIdealSheaf_idealAdd_span_idealPow hi hP hA hAV hfA hf0 M
  have hcu := hc hVv hAv hJ0
  have e1 := hp.norm_res (J := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom (spec A) (idealAdd (fun R => span R {f}) (idealPow P M))) hVv hAV ⟨x, hxA, cx⟩
  have e2 := hp.norm_res (J := P) hVv hAV ⟨x, hxA, cx⟩
  rw [← e1, idealNorm_congr hcu.2.1 w, (hp.norm_ops hAv hF hPM ⟨x, hxA, cx⟩).2.1,
    (hp.norm_ops hAv hPA hPA ⟨x, hxA, cx⟩).2.2.1 M, e2]
  congr 1
  obtain ⟨⟨g, hg, e⟩, -⟩ := hp.norm (J := fun R => span R {f}) hAv hxA cx (Set.finite_singleton f) (Set.singleton_nonempty f)
    (Set.singleton_subset_iff.2 (le_of_mem_spec hxA hfA)) rfl
  rw [e, Set.mem_singleton_iff.1 hg]

theorem toFun_eq_of_idealNorm_eq (hv : VarietyProperties vk) (hi : IdealSheafProperties vk) (hp : ValuationPointProperties vk) (hc : ExtendByClosureProperties vk) {V : ModelSpace vk K} {P : IdealSheaf vk K}
    {A : Subalgebra vk.integer K} {f : K} {w w' : SeminormPoint vk K} {x} (hVv : IsSeparatedVariety V) (hP : IsCoherentIdealSheaf V P) (hA : IsAffineChart A)
    (hAV : spec A ⊆ V) (hfA : f ∈ A) (hf0 : f ≠ 0) (hxA : x ∈ spec A) (cx : w.HasCenter x) (cx' : w'.HasCenter x)
    (hlt : idealNorm V P w < 1) (hPe : idealNorm V P w = idealNorm V P w')
    (hEq : ∀ J, IsCoherentIdealSheaf V J → IsCosupportedIn V J P → idealNorm V J w = idealNorm V J w') : w.v f = w'.v f := by
  have key : ∀ M : ℕ, max (w.v f) (idealNorm V P w ^ M) = max (w'.v f) (idealNorm V P w ^ M) := by
    intro M
    obtain ⟨-, -, hJ0⟩ := isCoherentIdealSheaf_idealAdd_span_idealPow hi hP hA hAV hfA hf0 M
    have hcu := hc hVv (hv.spec_var hA) hJ0
    have e := hEq _ hcu.1 (hcu.2.2.1 P hP (isCosupportedIn_idealAdd_span_idealPow hi hVv hP hA hAV hfA hf0 M))
    rwa [idealNorm_extendFrom_idealAdd_span_idealPow hv hi hp hc hVv hP hA hAV hfA hf0 hxA cx M,
      idealNorm_extendFrom_idealAdd_span_idealPow hv hi hp hc hVv hP hA hAV hfA hf0 hxA cx' M, ← hPe] at e
  have c0 : 0 ≤ idealNorm V P w := (hp.norm_ops hVv hP hP ⟨x, hAV hxA, cx⟩).2.2.2.2.1
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one c0 hlt
  have t1 := (tendsto_const_nhds (x := w.v f)).max t
  have t2 := (tendsto_const_nhds (x := w'.v f)).max t
  rw [max_eq_left (w.nonneg f)] at t1
  rw [max_eq_left (w'.nonneg f)] at t2
  rw [show (fun M : ℕ => max (w.v f) (idealNorm V P w ^ M)) = fun M => max (w'.v f) (idealNorm V P w ^ M) from
    funext key] at t1
  exact tendsto_nhds_unique t1 t2

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.TubePointsSeparated

end
