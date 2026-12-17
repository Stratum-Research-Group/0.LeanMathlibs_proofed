import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.BlowupCharts
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.NormalizedBlowupCharts.NormalizedBlowupPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.BlowupChartPoints
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem memNormalizedBlowupIff_of_idealSheafProperties (hId : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties Λ) (hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties Λ) : MemNormalizedBlowupIff Λ p κ red s t φ := by
  intro hB KY _ _ _ FY nn N y b hs hop hI hgen hchart R hR
  have : IsDomain Λ := hB.isDomain
  have : IsNoetherianRing Λ := hB.noeth
  have : CharZero Λ := hB.charZero
  have hBs := chartAxioms_of_isNoetherianRing Λ
  obtain ⟨R₀, hR₀, j, _hj, _hj0, A, _hA, hRA, hdom⟩ := id hR
  have hRl : IsLocalSubalgebra R := (hBs.spec_iff.1 hRA).1
  have hR₀s := hop.1 hR₀
  simp only [projectiveClosure, Set.mem_iUnion] at hR₀s
  obtain ⟨a, ha⟩ := hR₀s
  have hnn := hgen a R₀ hR₀ ha
  have hpull : pullback FY.X nn R = spanIn R (nn R₀) := hId.pull_at FY.var hR₀ hRl hdom
  have hCR₀ : projectiveChart (k := Λ) y a ≤ R₀ := le_of_mem_spec ha
  have hGR₀ : ∀ T ∈ projectiveChart (k := Λ) y a, chartIdealGenerators p t T ⊆ R₀ := by
    intro T hT z hz
    simp only [chartIdealGenerators, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range] at hz
    rcases hz with (rfl | rfl) | ⟨l, rfl⟩
    · exact Subalgebra.natCast_mem _ p
    · exact hCR₀ hT
    · exact Subalgebra.algebraMap_mem _ _
  have hTA : y b / y a ∈ projectiveChart (k := Λ) y a := Algebra.subset_adjoin ⟨b, rfl⟩
  by_cases hba : b = a
  · subst hba
    have hT : y b / y b = 1 := div_self (hs b)
    have h1G : (1 : KY) ∈ chartIdealGenerators p t (y b / y b) := by rw [hT]; exact Or.inl (Or.inr rfl)
    have h1 : (1 : KY) ∈ nn R₀ := by rw [hnn]; exact Submodule.subset_span h1G
    left
    refine ⟨?_, ?_⟩
    · rw [hpull]
      exact Submodule.subset_span h1
    · have hpr : IsPrincipalAt nn R₀ := by
        refine ⟨1, ?_⟩
        rw [hnn]
        unfold spanIn
        congr 1
        refine le_antisymm (Submodule.span_le.2 fun z hz => ?_)
          (Submodule.span_mono (Set.singleton_subset_iff.2 h1G))
        exact mem_span_singleton_of_eq_mul (hGR₀ _ hTA hz) (mul_one z).symm
      have hR₀n : R₀ ∈ normalizedBlowup FY.X nn := (hN.of_princ FY.var hI hR₀).2 hpr
      obtain ⟨O, hO, hOR⟩ := hBs.val_ex hRl
      have hv := (hN.var FY.var hI).1
      have e : R = R₀ := hv.2 R hR R₀ hR₀n O hO hOR (dominates_trans hOR hdom)
      rw [e]
      exact hR₀
  · right
    have hfrac : IsFractionField (projectiveChart (k := Λ) y a) :=
      isFractionField_of_mem_spec hBs ha (hBs.pt (isChartPoint_of_mem FY.var hR₀)).2.2.1
    refine ⟨a, hba, hfrac, ?_⟩
    obtain ⟨g, hg, hg0, hRg⟩ := (hN.at_pt FY.var hI hR₀ hnn).1 ⟨hR, hdom.1⟩
    have hCR : projectiveChart (k := Λ) y a ≤ R := hCR₀.trans hdom.1
    have hblR := le_of_mem_spec hRg
    have hgen_mem : ∀ f ∈ chartIdealGenerators p t (y b / y a), f / g ∈ R := fun f hf =>
      hblR (le_normalization hBs _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))
    refine ⟨g, hg, ?_, ?_⟩
    · refine mem_spec_of_mem_spec_normalizedBlowupChart hBs (hchart a hba hfrac g hg) ha (fun x hx => Algebra.subset_adjoin (Or.inl hx)) ?_
        hdom.1 (fun f hf => Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)) hRg
      refine Algebra.adjoin_le ?_
      rintro x (hx | ⟨f, hf, rfl⟩)
      · exact hCR hx
      · exact hgen_mem f hf
    · rw [hpull, hnn, spanIn_spanIn_of_le hdom.1]
      unfold spanIn
      congr 1
      refine le_antisymm (Submodule.span_le.2 fun z hz => ?_)
        (Submodule.span_mono (Set.singleton_subset_iff.2 hg))
      exact mem_span_singleton_of_eq_mul (hgen_mem z hz) (div_mul_cancel₀ _ hg0).symm
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
