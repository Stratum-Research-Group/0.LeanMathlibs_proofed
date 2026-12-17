import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.CutOutByBoundary
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolutionNearStratumClosure
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

theorem isStable_unitIdeal {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hStrictlyStableIdealProperties : StrictlyStableIdealProperties k) (A : LocalizedFrame k) :
    A.IsStable unitIdeal := by
  refine (hStrictlyStableIdealProperties A).1 unitIdeal (hI.ops A.F.idl A.F.idl).2.2.2.2 ?_ (hStrictlyStableIdealProperties A).2.2.2.1
  intro R hR f hf
  exact mem_radicalIn_of_mem (subset_of_isCoherentIdeal hV hI A.F.var A.F.idl hR hf) (subset_of_isCoherentIdeal hV hI A.F.var A.F.idl hR hf)

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isCoherentIdeal_addIdeal_sumIdeal (hV : VarietyProperties k) (hI : IdealSheafProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {r : ℕ}
    (E : Fin r → IdealSheaf k K) (hE : ∀ i, IsCoherentIdeal X (E i)) {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J) :
    IsCoherentIdeal X (addIdeal (sumIdeal E) J) := by
  apply hI.loc
  intro R hR
  obtain ⟨affineChart, hA0, hRA0, hsub⟩ := hV.pt hX hR
  obtain ⟨T, -, hTA, hT0, hT⟩ := hJ affineChart hA0 hsub
  choose S _ hSA _ hS using fun i => hE i affineChart hA0 hsub
  refine ⟨affineChart, (⋃ i, S i) ∪ T, hA0, hRA0, ⟨Set.union_subset (Set.iUnion_subset hSA) hTA, fun R' hR' => ?_⟩, ?_⟩
  · have hS' : ∀ i, E i R' = spanIn R' (S i) := fun i => hS i R' hR'
    simp only [addIdeal, sumIdeal, hS', hT R' hR', spanIn, Submodule.span_union, Submodule.span_iUnion,
      Submodule.span_eq]
  · obtain ⟨f, hf, hf0⟩ := hT0
    exact ⟨f, Or.inr hf, hf0⟩

theorem one_mem_mulSumPowIdeal {J E I : IdealSheaf k K} {R : Subalgebra k K} (e b : ℕ) (h : (1 : K) ∈ J R) :
    (1 : K) ∈ mulSumPowIdeal J E I e b R := by
  have hp : (1 : K) ∈ powIdeal J (e + b) R := by
    have := Submodule.pow_mem_pow (Submodule.span R (J R)) (Submodule.subset_span h) (e + b)
    rw [one_pow] at this
    exact this
  have h2 : (1 : K) ∈ addIdeal E (addIdeal (mulIdeal (powIdeal J e) I) (powIdeal J (e + b))) R :=
    Submodule.subset_span (Or.inr (Submodule.subset_span (Or.inr hp)))
  exact Submodule.subset_span ⟨1, h, 1, h2, (mul_one 1).symm⟩

theorem isCosupportedIn_mulSumPowIdeal (hV : VarietyProperties k) (hI : IdealSheafProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {J E I π : IdealSheaf k K}
    (e b : ℕ) (hJ : IsCoherentIdeal X J) (hcos : IsCosupportedIn X J π) (hIi : IsCoherentIdeal X I)
    (hXi : IsCoherentIdeal X (addIdeal E (addIdeal (mulIdeal (powIdeal J e) I) (powIdeal J (e + b))))) :
    IsCosupportedIn X (mulSumPowIdeal J E I e b) π := by
  have hO := isOpenIn_self hV hX
  have hP : IsCoherentIdeal X (powIdeal J (e + b)) := (hI.ops hJ hJ).2.2.1 (e + b)
  have hPc : IsCosupportedIn X (powIdeal J (e + b)) π := (hI.ops_cos hO hJ hJ hcos).2.2.2.1 (e + b)
  have hM : IsCoherentIdeal X (mulIdeal (powIdeal J e) I) := (hI.ops ((hI.ops hJ hJ).2.2.1 e) hIi).1
  have hMP : IsCosupportedIn X (addIdeal (mulIdeal (powIdeal J e) I) (powIdeal J (e + b))) π :=
    (hI.ops_cos hO hP hM hPc).2.2.1
  have hX1 : IsCosupportedIn X (addIdeal E (addIdeal (mulIdeal (powIdeal J e) I) (powIdeal J (e + b)))) π :=
    fun R hR f hf => radicalIn_mono (fun x hx => Submodule.subset_span (Or.inr hx)) (hMP R hR hf)
  exact (hI.ops_cos hO hJ hXi hcos).1 hX1

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolutionNearStratumClosure
