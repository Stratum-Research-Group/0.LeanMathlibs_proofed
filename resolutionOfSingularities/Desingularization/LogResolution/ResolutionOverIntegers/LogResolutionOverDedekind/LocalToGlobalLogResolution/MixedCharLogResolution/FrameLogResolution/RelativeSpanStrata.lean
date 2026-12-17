import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LogRegularBoundaryIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BoundaryIdealCoherence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isUnitIn_of_le {R ξ : Subalgebra k K} (h : R ≤ ξ) {a : K} (ha : IsUnitIn R a) : IsUnitIn ξ a :=
  ⟨h ha.1, ha.2.1, h ha.2.2⟩

theorem mem_spanIn_of_mem {R : Subalgebra k K} {S : Set K} {x : K} (hx : x ∈ S) : x ∈ spanIn R S :=
  Submodule.subset_span hx

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {x z : K} (hx : x ∈ R) (hz : z ∈ spanIn R S) :
    x * z ∈ spanIn R S := by
  have h3 := Submodule.smul_mem (Submodule.span R S) (⟨x, hx⟩ : R) hz
  rwa [Subalgebra.smul_def] at h3

theorem mem_ideal_span_of_coe_mem_spanIn {A : Subalgebra k K} {S : Set A} {z : A}
    (h : (z : K) ∈ spanIn A ((↑) '' S)) : z ∈ Ideal.span S := by
  have e1 : Submodule.span A ((↑) '' S : Set K) = (Submodule.span A S).map (Algebra.linearMap A K) := by
    rw [Submodule.map_span]; congr 1
  have h' : (z : K) ∈ (Submodule.span A S).map (Algebra.linearMap A K) := by rw [← e1]; exact h
  obtain ⟨w, hw, hwz⟩ := Submodule.mem_map.mp h'
  have : w = z := Subtype.val_injective (by simpa using hwz)
  rw [← this]; exact hw

theorem setOf_isStratum_mem_spec_finite (hB : ChartAxioms k) (hVr : VarietyProperties k) (hI : IdealSheafProperties k) (hK : KrullDomainProperty k) {V : PointSpace k K} {bd : IdealSheaf k K}
    (hV : IsNormalVariety V) (hπ : IsCoherentIdeal V bd) {A : Subalgebra k K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAV : spec A ⊆ V) :
    {η | η ∈ spec A ∧ IsStratum bd η}.Finite := by
  classical
  obtain ⟨S, _, hSA, ⟨f, hfS, hf0⟩, hgen⟩ := hπ A hA hAV
  haveI : IsNoetherianRing A := (hB.chart hA).1
  set Ξ : Set (Subalgebra k K) := {ξ | ξ ∈ spec A ∧ IsDiscreteValuationRing ξ ∧ ¬ IsUnitIn ξ f} with hΞdef
  have hΞ : Ξ.Finite := hK.fin (hB.chart hA).1 (hSA hfS) hf0
  let I : Set (Subalgebra k K) → Ideal A := fun T => Ideal.span {a : A | ∃ ξ ∈ T, (a : K) ∈ nonUnitsIn ξ}
  have hsub : {η | η ∈ spec A ∧ IsStratum bd η} ⊆
      ⋃ T ∈ {T | T ⊆ Ξ}, (localizationAt A) '' (I T).minimalPrimes := by
    rintro η ⟨hη, hst⟩
    obtain ⟨-, hLoc⟩ := hB.spec_iff.mp hη
    have hAη : A ≤ η := hLoc.1
    have hηV : η ∈ V := hAV hη
    obtain ⟨P, hP, hPU, hPη, -⟩ := hB.atPrime hAη hη
    let T : Set (Subalgebra k K) := {ξ | ξ ∈ Ξ ∧ η ≤ ξ}
    let Mset : Set K := (↑) '' {a : A | ∃ ξ ∈ T, (a : K) ∈ nonUnitsIn ξ}
    have step1 : ∀ m ∈ nonUnitsIn η ∩ boundaryMonoid bd η, m ∈ spanIn η Mset := by
      rintro m ⟨hmN, hmM⟩
      obtain ⟨ξ, hξη, hdvr, hmξ⟩ := hK.ex ⟨A, hA, hη⟩ hmN hmM.2.1
      obtain ⟨hξV, hηξ⟩ := (hVr.gen hV hηV).1 hξη
      have hξA : ξ ∈ spec A := hVr.chart_mem hV hAV hξV (hAη.trans hηξ)
      have hmup := mem_boundaryMonoid_of_le hI hV hπ hηV hξV hηξ hmM
      have hfξ : f ∈ bd ξ := by rw [hgen ξ hξA]; exact mem_spanIn_of_mem hfS
      have hfU : ¬ IsUnitIn ξ f := fun hu => hmξ (LocalToricChart.isUnitIn_of_mem_radicalIn hmup.1 (hmup.2.2 hfξ) hu)
      have hξT : ξ ∈ T := ⟨⟨hξA, hdvr, hfU⟩, hηξ⟩
      have hm1 : m ∈ spanIn η {1} := by
        rw [show m = m * 1 by ring]; exact mul_mem_spanIn hmN.1 (mem_spanIn_of_mem rfl)
      obtain ⟨s, hsA, hsU, hsm⟩ := (hB.span_loc hLoc).mp hm1
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hsm
      have hcK : ((c : A) : K) = s * m := by rw [← hc]; exact (mul_one _).symm
      have hcN : ((c : A) : K) ∈ nonUnitsIn ξ := by
        refine ⟨hcK ▸ ξ.mul_mem (hηξ (hAη hsA)) (hηξ hmN.1), fun hu => hmξ ?_⟩
        have h1 := isUnitIn_mul hu (isUnitIn_inv (isUnitIn_of_le hηξ hsU))
        have h2 : ((c : A) : K) * s⁻¹ = m := by rw [hcK]; field_simp [hsU.2.1]
        rwa [h2] at h1
      have hmeq : m = s⁻¹ * ((c : A) : K) := by rw [hcK]; field_simp [hsU.2.1]
      rw [hmeq]
      exact mul_mem_spanIn hsU.2.2 (mem_spanIn_of_mem ⟨c, ⟨ξ, hξT, hcN⟩, rfl⟩)
    simp only [Set.mem_iUnion, Set.mem_image]
    refine ⟨T, fun ξ hξ => hξ.1, P, ?_, hPη.symm⟩
    refine ⟨⟨hP, ?_⟩, fun q hq hqp => ?_⟩
    · rw [Ideal.span_le]
      rintro a ⟨ξ, hξT, haξ⟩
      rw [SetLike.mem_coe, hPU]
      exact fun hu => haξ.2 (isUnitIn_of_le hξT.2 hu)
    · intro x hx
      have hxN : (x : K) ∈ nonUnitsIn η := ⟨hAη x.2, (hPU x).mp hx⟩
      obtain ⟨-, n, hn⟩ := hst.2 hxN
      have hn' : (x : K) ^ n ∈ spanIn η Mset :=
        (Submodule.span_le.mpr (fun m hm => step1 m hm)) hn
      obtain ⟨b, hbA, hbU, hb⟩ := (hB.span_loc hLoc).mp hn'
      have hbI : (⟨b, hbA⟩ : A) * x ^ n ∈ I T := by
        apply mem_ideal_span_of_coe_mem_spanIn
        rw [Subalgebra.coe_mul, Subalgebra.coe_pow]
        exact hb
      have hbq : (⟨b, hbA⟩ : A) ∉ q := fun h => ((hPU _).mp (hqp h)) hbU
      exact hq.1.mem_of_pow_mem n ((hq.1.mem_or_mem (hq.2 hbI)).resolve_left hbq)
  exact (Set.Finite.biUnion hΞ.finite_subsets fun T _ =>
    (Ideal.finite_minimalPrimes_of_isNoetherianRing A (I T)).image _).subset hsub

end
end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BoundaryIdealCoherence
