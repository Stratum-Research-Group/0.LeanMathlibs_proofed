import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.SupOverOneUnits
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalVarieties
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ValuationSubalgebraOfSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ValuationSubalgebraOfIdealNorm end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ValuationSubalgebraOfIdealNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ValuationSubalgebraOfIdealNorm
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.homogeneousClosureOfNormBounds_of_valuativeCriterion (k : Type u) [CommRing k] (hB : ChartAxioms k) (hV : VarietyProperties k) (hG : GradingProperties k) (hI : IdealSheafProperties k)
    (hC : IntegralClosureProperties k) (hII : IntegralClosureInvariant k) (hT : ValuativeCriterion k) : HomogeneousClosureOfNormBounds k := by
  intro K _ _ _ jj F O' J hO' _hinvO hJ hcos hyp A hA hAinv hAO
  obtain ⟨SJ, hSJf, hSJA, ⟨g0, hg0S, hg0⟩, hgen⟩ := hJ A hA hAO
  have hdec : ∀ g ∈ SJ, ∃ (s : Finset (Fin jj → ℤ)) (c : (Fin jj → ℤ) → K),
      (∀ l, c l ∈ F.G.pc l ∧ c l ∈ A) ∧ g = ∑ l ∈ s, c l := fun g hg => hG.decomp hAinv (hSJA hg)
  choose! s c hc hsum using hdec
  let S1 : Set K := {x | ∃ g ∈ SJ, ∃ l ∈ s g, x = c g l}
  have hS1A : S1 ⊆ A := by rintro x ⟨g, hg, l, -, rfl⟩; exact (hc g hg l).2
  have hS1hom : ∀ f ∈ S1, IsHomogeneous F.G f := by rintro x ⟨g, hg, l, -, rfl⟩; exact ⟨l, (hc g hg l).1⟩
  have hS1nz : ∃ f ∈ S1, f ≠ 0 := by
    have h0 : ∑ l ∈ s g0, c g0 l ≠ 0 := by rw [← hsum g0 hg0S]; exact hg0
    obtain ⟨l, hl, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    exact ⟨c g0 l, ⟨g0, hg0S, l, hl, rfl⟩, hne⟩
  have hJsub : ∀ R ∈ spec A, J R ⊆ spanIn R S1 := by
    intro R hR
    rw [hgen R hR]
    refine SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_)
    intro g hg
    rw [SetLike.mem_coe, hsum g hg]
    exact Submodule.sum_mem _ (fun l hl => Submodule.subset_span ⟨g, hg, l, hl, rfl⟩)
  have hAX : spec A ⊆ F.X := fun R hR => hO'.1 (hAO hR)
  have hpi : (1 : K) ∈ F.π ⊤ := by
    obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hgenπ⟩ := F.idl A hA hAX
    rw [hgenπ ⊤ (hB.top hA.2.1)]
    have h := Submodule.smul_mem (Submodule.span (⊤ : Subalgebra k K) S)
      (⟨f⁻¹, Algebra.mem_top⟩ : (⊤ : Subalgebra k K)) (Submodule.subset_span hfS)
    simpa [spanIn, Subalgebra.smul_def, hf0] using h
  have hcomp : ∀ R ∈ spec A, S1 ⊆ idealIntegralClosure R (J R) := by
    intro R hR
    rintro x ⟨g, hg, l, hl, rfl⟩
    have hxR : c g l ∈ R := VarietyProperties.le_of_mem_spec hR (hc g hg l).2
    by_cases hZ : (1 : K) ∈ pullback F.X F.π R
    · obtain ⟨-, n, hn⟩ := hcos R (hAO hR) hZ
      rw [one_pow] at hn
      apply hC.span.2.2.1
      have h := Submodule.smul_mem (Submodule.span R (J R)) (⟨c g l, hxR⟩ : R) hn
      simpa [spanIn, Subalgebra.smul_def] using h
    · rw [hgen R hR, hC.span.2.1]
      refine (hT.test ⟨A, hA, hR⟩ hSJf ⟨g0, hg0S, hg0⟩).2 ?_
      intro w hw hcw
      have htube : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F (spec A) := by
        simp only [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube, EquivariantBoundaryVariety.tube, Set.mem_ofPred_eq]
        refine ⟨by rw [hw]; exact hV.top F.var, by rw [hw]; exact hpi, R, ⟨hR, hZ⟩, hcw⟩
      have h1 := hyp A (s g) (c g) w hA hAinv hAO (fun l _ => ⟨(hc g hg l).2, (hc g hg l).1⟩)
        (fun R' hR' => by rw [← hsum g hg, hgen R' hR']; exact Submodule.subset_span hg) htube l hl
      have hne : hSJf.toFinset.Nonempty := ⟨g0, hSJf.mem_toFinset.2 hg0S⟩
      obtain ⟨g', hg'mem, hg'eq⟩ := Finset.exists_mem_eq_sup' hne w.v
      refine ⟨g', hSJf.mem_toFinset.1 hg'mem, h1.trans ?_⟩
      rw [← hg'eq]
      exact idealNorm_le_of_spanIn hB hV F.var (fun R hR => hO'.1 hR) hw (hAO hR) hcw (hgen R hR)
        ((w.nonneg g0).trans (Finset.le_sup' w.v (hSJf.mem_toFinset.2 hg0S)))
        (fun g2 hg2 => Finset.le_sup' w.v (hSJf.mem_toFinset.2 hg2))
  let J1 : IdealSheaf k K := fun R => spanIn R S1
  have hJ1 : IsCoherentIdeal (spec A) J1 :=
    hI.loc (fun R hR => ⟨A, S1, hA, hR, ⟨hS1A, fun _ _ => rfl⟩, hS1nz⟩)
  have hJ1inv : F.G.IsHomogeneousIdeal (spec A) J1 :=
    hI.inv_loc (fun R hR => ⟨A, S1, hA, hAinv, hR, ⟨hS1A, fun _ _ => rfl⟩, hS1hom⟩)
  obtain ⟨S, hSA, hShom, hSgen⟩ := hII hJ1 hJ1inv A hA hAinv subset_rfl
  refine ⟨S, hSA, hShom, fun R hR => ?_⟩
  rw [← hSgen R hR]
  show idealIntegralClosure R (J R) = idealIntegralClosure R (spanIn R S1)
  rw [hC.span.2.1]
  apply Set.Subset.antisymm
  · exact hC.mono le_rfl ((hJsub R hR).trans hC.span.2.2.1)
  · exact hC.mono le_rfl (hcomp R hR)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
