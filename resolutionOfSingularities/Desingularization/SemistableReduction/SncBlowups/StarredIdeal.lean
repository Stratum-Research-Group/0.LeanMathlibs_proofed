import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.CutOutByBoundary
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.SingularLocusIdeals
universe u

theorem isStable_oneIdeal {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hStrictlyStable : StrictlyStableProperties k) (A : LocalizedFrame k) :
    A.IsStable oneIdeal := by
  refine (hStrictlyStable A).1 oneIdeal (hI.ops A.F.idl A.F.idl).2.2.2.2 ?_ (hStrictlyStable A).2.2.2.1
  intro R hR f hf
  exact mem_radical_of_mem (subset_of_isCoherentIdeal hV hI A.F.var A.F.idl hR hf) (subset_of_isCoherentIdeal hV hI A.F.var A.F.idl hR hf)

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_isMinimalGeneratingSystem_of_isCutOutByBoundary [Desingularization.PerfectBaseField k] (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hCB : ConsequencesOfCut k) {X : Desingularization.LogRegularModels.Model k K}
    (hX : Desingularization.LogRegularModels.IsNormalVariety X) {π : Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} (hξ : ξ ∈ X) {K' : Type u} [Field K'] [Algebra k K']
    {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) {c : ℕ} (h : IsCutOutByBoundary π ξ ξ 0 c) : ∃ y : Fin c → K, IsMinimalGeneratingSystem ξ y := by
  obtain ⟨affineChart, hA0, hξA0, -⟩ := hV.pt hX hξ
  have hloc : IsLocalSubalgebra ξ := (hB.spec_iff.1 hξA0).1
  have hess : IsEssentiallyFiniteType ξ := ⟨affineChart, hA0.1, hA0.2.1, hξA0⟩
  obtain ⟨C, b, hsnc, hr, hcl⟩ := h
  set y : Fin c → K := fun l => C.y (b l) with hy
  have h1 : closureIdeal ξ ξ = Desingularization.LogRegularModels.nonUnits ξ := by
    ext f
    simp only [closureIdeal, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨-, h⟩; exact h le_rfl
    · intro h; exact ⟨h.1, fun _ => h⟩
  have h2 : Set.range (fun i => (C.e i : K)) = ∅ := by
    rw [Set.range_eq_empty_iff, hr]; infer_instance
  have hN : Desingularization.LogRegularModels.nonUnits ξ = Desingularization.LogRegularModels.spanIn ξ (Set.range (Fin.elim0 : Fin 0 → K) ∪ Set.range y) := by
    rw [← h1, hcl, h2, Set.empty_union, Set.range_eq_empty (Fin.elim0 : Fin 0 → K), Set.empty_union]
  have hm := (hCB π ξ ξ ρ 0 c hess (hB.self hloc) hρ ⟨C, b, hsnc, hr, hcl⟩).2.2.2.2.2 Fin.elim0 y hN
  rw [Fin.elim0_append] at hm
  exact ⟨y, isMinimalGeneratingSystem_of_comp_equiv y (finCongr (Nat.zero_add c)) hm⟩

theorem isCoherentIdeal_add_sum (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {r : ℕ}
    (E : Fin r → Desingularization.LogRegularModels.IdealSheaf k K) (hE : ∀ i, Desingularization.LogRegularModels.IsCoherentIdeal X (E i)) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal X J) :
    Desingularization.LogRegularModels.IsCoherentIdeal X (addIdeal (sumIdeal E) J) := by
  apply hI.loc
  intro R hR
  obtain ⟨affineChart, hA0, hRA0, hsub⟩ := hV.pt hX hR
  obtain ⟨T, -, hTA, hT0, hT⟩ := hJ affineChart hA0 hsub
  choose S _ hSA _ hS using fun i => hE i affineChart hA0 hsub
  refine ⟨affineChart, (⋃ i, S i) ∪ T, hA0, hRA0, ⟨Set.union_subset (Set.iUnion_subset hSA) hTA, fun R' hR' => ?_⟩, ?_⟩
  · have hS' : ∀ i, E i R' = Desingularization.LogRegularModels.spanIn R' (S i) := fun i => hS i R' hR'
    simp only [addIdeal, sumIdeal, hS', hT R' hR', Desingularization.LogRegularModels.spanIn, Submodule.span_union, Submodule.span_iUnion,
      Submodule.span_eq]
  · obtain ⟨f, hf, hf0⟩ := hT0
    exact ⟨f, Or.inr hf, hf0⟩

theorem one_mem_weightedBlowupIdeal {J E I : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (e b : ℕ) (h : (1 : K) ∈ J R) :
    (1 : K) ∈ weightedBlowupIdeal J E I e b R := by
  have hp : (1 : K) ∈ powIdeal J (e + b) R := by
    have := Submodule.pow_mem_pow (Submodule.span R (J R)) (Submodule.subset_span h) (e + b)
    rw [one_pow] at this
    exact this
  have h2 : (1 : K) ∈ addIdeal E (addIdeal (mulIdeal (powIdeal J e) I) (powIdeal J (e + b))) R :=
    Submodule.subset_span (Or.inr (Submodule.subset_span (Or.inr hp)))
  exact Submodule.subset_span ⟨1, h, 1, h2, (mul_one 1).symm⟩

theorem isCosupportedIn_weightedBlowupIdeal (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {J E I π : Desingularization.LogRegularModels.IdealSheaf k K}
    (e b : ℕ) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal X J) (hcos : Desingularization.LogRegularModels.IsCosupportedIn X J π) (hIi : Desingularization.LogRegularModels.IsCoherentIdeal X I)
    (hXi : Desingularization.LogRegularModels.IsCoherentIdeal X (addIdeal E (addIdeal (mulIdeal (powIdeal J e) I) (powIdeal J (e + b))))) :
    Desingularization.LogRegularModels.IsCosupportedIn X (weightedBlowupIdeal J E I e b) π := by
  have hO := isOpenSubspace_self hV hX
  have hP : Desingularization.LogRegularModels.IsCoherentIdeal X (powIdeal J (e + b)) := (hI.ops hJ hJ).2.2.1 (e + b)
  have hPc : Desingularization.LogRegularModels.IsCosupportedIn X (powIdeal J (e + b)) π := (hI.ops_cos hO hJ hJ hcos).2.2.2.1 (e + b)
  have hM : Desingularization.LogRegularModels.IsCoherentIdeal X (mulIdeal (powIdeal J e) I) := (hI.ops ((hI.ops hJ hJ).2.2.1 e) hIi).1
  have hMP : Desingularization.LogRegularModels.IsCosupportedIn X (addIdeal (mulIdeal (powIdeal J e) I) (powIdeal J (e + b))) π :=
    (hI.ops_cos hO hP hM hPc).2.2.1
  have hX1 : Desingularization.LogRegularModels.IsCosupportedIn X (addIdeal E (addIdeal (mulIdeal (powIdeal J e) I) (powIdeal J (e + b)))) π :=
    fun R hR f hf => radical_mono (fun x hx => Submodule.subset_span (Or.inr hx)) (hMP R hR hf)
  exact (hI.ops_cos hO hJ hXi hcos).1 hX1

end
end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure
