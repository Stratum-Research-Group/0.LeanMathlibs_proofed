import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ExtendOffBoundary
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormGeneratedOnChart
universe u

theorem idealNormGeneratedOnChart (k : Type u) [CommRing k] (hB : ChartAxioms k) (hVar : VarietyProperties k) (hId : IdealSheafProperties k) (hV : ValuativeCriterion k)
    (hP : ValuativePointProperties k) : IdealNormGeneratedOnChart k := by
  intro K _ _ _ jj F O' Ach J hO hAch hAX hJ hcos htube
  have hOX : O' ⊆ F.X := hO.1
  have hXX : IsOpenSubspace F.X F.X := ⟨subset_rfl, fun R hR => hVar.pt F.var hR⟩
  have hpull : ∀ R ∈ F.X, pullback F.X F.π R = F.π R := fun R hR => hId.pull_self F.var F.idl hR
  have hle : ∀ {A R : Subalgebra k K}, R ∈ spec A → A ≤ R := fun h => (hB.spec_iff.1 h).2.1
  have htop : (⊤ : Subalgebra k K) ∈ spec Ach := hB.top hAch.2.1
  have hπtop : (1 : K) ∈ F.π ⊤ := by
    obtain ⟨S0, -, -, ⟨f0, hf0S, hf0⟩, hS0⟩ := F.idl Ach hAch hAX
    rw [hS0 ⊤ htop]
    have h := Submodule.smul_mem (Submodule.span (⊤ : Subalgebra k K) S0) (⟨f0⁻¹, trivial⟩ : (⊤ : Subalgebra k K))
      (Submodule.subset_span hf0S)
    rw [Subalgebra.smul_def, smul_eq_mul] at h
    simp only [inv_mul_cancel₀ hf0] at h
    exact h
  have hZO : ∀ R ∈ spec Ach, (1 : K) ∉ F.π R → R ∈ O' := by
    intro R hR hRZ
    obtain ⟨w, hwt, hwc⟩ := hV.ex ⟨Ach, hAch, hR⟩
    have hw : w ∈ boundaryTube F (spec Ach) :=
      ⟨hwt ▸ hAX htop, hwt ▸ hπtop, R, ⟨hR, by rw [hpull R (hAX hR)]; exact hRZ⟩, hwc⟩
    obtain ⟨-, -, R', ⟨hR'O, -⟩, hwc'⟩ := htube hw
    rw [hP.cen_uniq F.var (hAX hR) (hOX hR'O) hwc hwc']
    exact hR'O
  have hJ' : IsCoherentIdeal (spec Ach) (extendOffBoundary F.π J) := by
    refine hId.loc (fun R hR => ?_)
    by_cases hRZ : (1 : K) ∈ F.π R
    · obtain ⟨A, hA, hRA, hAU⟩ := (hId.unit_open hXX F.idl).1.2 R ⟨hAX hR, hRZ⟩
      refine ⟨A, {1}, hA, hRA, ⟨by simp [A.one_mem], fun R'' h'' => ?_⟩, 1, rfl, one_ne_zero⟩
      rw [extendOffBoundary_of_one_mem (hAU h'').2, ExistsIdealOfLocalRootsOfMaxNorm.spanIn_one]
    · obtain ⟨A, hA, hRA, hAO⟩ := hO.2 R (hZO R hR hRZ)
      obtain ⟨S, -, hSA, hSne, hS⟩ := hJ A hA hAO
      refine ⟨A, S, hA, hRA, ⟨hSA, fun R'' h'' => ?_⟩, hSne⟩
      by_cases h1 : (1 : K) ∈ F.π R''
      · rw [extendOffBoundary_of_one_mem h1]
        have hc := hcos R'' (hAO h'') (by rw [hpull R'' (hOX (hAO h''))]; exact h1)
        obtain ⟨-, n, hn⟩ := hc
        rw [one_pow, hS R'' h''] at hn
        have hn' : (1 : K) ∈ spanIn R'' S := by
          simpa only [spanIn, Submodule.span_coe_eq_restrictScalars, Submodule.restrictScalars_self,
            Submodule.span_eq] using hn
        exact (spanIn_eq_of_one_mem (fun s hs => hle h'' (hSA hs)) hn').symm
      · rw [extendOffBoundary_of_one_not_mem h1, hS R'' h'']
  obtain ⟨S, hSfin, hSA, ⟨f0, hf0S, hf0⟩, hS⟩ := hJ' Ach hAch subset_rfl
  refine ⟨hSfin.toFinset, fun f hf => hSA (hSfin.mem_toFinset.1 hf), fun w hw => ?_⟩
  obtain ⟨-, -, R', ⟨hR'O, -⟩, hwc'⟩ := htube hw
  obtain ⟨-, -, R, ⟨hRA, hRZ⟩, hwc⟩ := hw
  have hRR' : R = R' := hP.cen_uniq F.var (hAX hRA) (hOX hR'O) hwc hwc'
  subst hRR'
  have hRZ' : (1 : K) ∉ F.π R := by rw [← hpull R (hAX hRA)]; exact hRZ
  have hJR : J R = spanIn R S := by rw [← extendOffBoundary_of_one_not_mem (J := J) hRZ']; exact hS R hRA
  rw [hP.norm_res F.var hOX ⟨R, hR'O, hwc⟩]
  obtain ⟨⟨g, hgS, hg⟩, hmax⟩ := hP.norm (W := F.X) (J := J) F.var (hAX hRA) hwc hSfin ⟨f0, hf0S⟩
    (fun s hs => hle hRA (hSA hs)) hJR
  rw [hg, iSup_eq_of_forall_le _ _ w.nonneg (hSfin.mem_toFinset.2 hgS)]
  intro f hf
  rw [← hg]
  exact hmax f (by rw [hJR]; exact Submodule.subset_span (hSfin.mem_toFinset.1 hf))

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
