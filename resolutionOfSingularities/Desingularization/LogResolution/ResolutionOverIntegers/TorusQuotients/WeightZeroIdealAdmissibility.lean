import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightZeroIdealGeneration
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealNormOfGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CoherenceOfIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorUnit
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable (k : Type u) [CommRing k]

theorem weightZeroIdealNormEqPow_of_idealGeneratedByRootsOfWeightZero (hM : ModelProperties k) (hTr : RadiusTorsorRestrictMemSpecOfMemChart k) (hG : IdealGeneratedByRootsOfWeightZero k) : WeightZeroIdealNormEqPow k := by
  intro K K' _ _ _ _ _ _ _ _ j F W V' Nn Dd r T F' Jp H w' hw' w hres
  have hGen := hG K K' j F W V' Nn Dd r T F' Jp H
  obtain ⟨hW, hV', hne, hinv, hr, ht, htors, hJ⟩ := H
  have hWv : IsNormalVariety W := (hM.var hW).1
  have trace : ∀ R'' ∈ F'.X, comapBase (K := K) R'' ∈ V' := by
    intro R'' h
    obtain ⟨hTt, hTa, hX, -⟩ := htors
    rw [hX] at h
    have h' := h
    obtain ⟨A, m₁, m₂, hD, hRB⟩ := h
    exact hD.2.2.1 (hTr K j F W V' Nn Dd r ⟨hW, hV', hne, hinv, hr, ht⟩ K' T hTt hTa R'' h' A m₁ m₂ hD hRB)
  obtain ⟨-, -, R', hR'X, c'⟩ := hw'
  have hRV := trace R' hR'X
  have cw : w.IsCentredAt (comapBase (K := K) R') := by
    refine ⟨by rw [hres.1]; exact RadiusTorsor.comapBase_mono c'.1, fun f hf => ?_⟩
    rw [hres.2 f, RadiusTorsor.isUnitIn_comapBase_iff]
    exact c'.2 _ hf
  obtain ⟨S, hSf, hSne, hSR, hJS, hS⟩ := hGen R' hR'X
  obtain ⟨⟨s, hs, hn⟩, hle⟩ := ValuativePointProperties.exists_idealNorm_eq_toFun_and_le F'.var hR'X c' hSf hSne hSR hJS
  have ht0 : 0 ≤ idealNorm F'.X Jp w' := hn ▸ w'.nonneg s
  have hJR : Jp R' ⊆ w'.R := fun x hx => c'.1 (mem_of_mem_span_of_subset hSR x (by rw [hJS] at hx; exact hx))
  apply le_antisymm
  · apply Real.sSup_le _ (pow_nonneg ht0 r)
    rintro t ⟨R0, hR0, c0, f, hf, rfl⟩
    obtain rfl := ValuativePointProperties.eq_of_isCentredAt hWv (hV'.1 hR0) (hV'.1 hRV) c0 cw
    have h2 := hf.2 R' hR'X le_rfl
    rw [hres.2 f]
    exact (IntegralClosureProperties.le_pow_of_mem_span_pow c' hJR ht0 hle r _ h2).2
  · obtain ⟨f, hf, e, he, hfe⟩ := hS s hs
    have hsR : s ∈ w'.R := c'.1 (hSR hs)
    have hv : w.v f = idealNorm F'.X Jp w' ^ r := by
      rw [hres.2 f, hfe, w'.mul _ (pow_mem hsR r) _ (c'.1 he.1), StratumLocalization.toFun_pow w' hsR r,
        StratumLocalization.toFun_eq_one_of_isUnitIn c' he, mul_one, hn]
    rw [← hv]
    refine le_csSup ⟨1, ?_⟩ ⟨comapBase R', hRV, cw, f, hf, rfl⟩
    rintro t ⟨R0, -, c0, f0, hf0, rfl⟩
    exact (c0.2 f0 hf0.1).1

theorem weightZeroIdealIsAdmissible_of_locallyHomogeneouslyGenerated (hM : ModelProperties k) (hI : IdealSheafProperties k) (hTr : RadiusTorsorRestrictMemSpecOfMemChart k) (hL : WeightZeroIdealLocallyHomogeneouslyGenerated k) : WeightZeroIdealIsAdmissible k := by
  intro K K' _ _ _ _ _ _ _ _ j F W V' Nn Dd r T F' Jp H
  have hloc := hL K K' j F W V' Nn Dd r T F' Jp H
  obtain ⟨hW, hV', hne, hinv, hr, ht, htors, hJ⟩ := H
  have trace : ∀ R'' ∈ F'.X, comapBase (K := K) R'' ∈ V' := by
    intro R'' h
    obtain ⟨hTt, hTa, hX, -⟩ := htors
    rw [hX] at h
    have h' := h
    obtain ⟨A, m₁, m₂, hD, hRB⟩ := h
    exact hD.2.2.1 (hTr K j F W V' Nn Dd r ⟨hW, hV', hne, hinv, hr, ht⟩ K' T hTt hTa R'' h' A m₁ m₂ hD hRB)
  refine ⟨hI.loc ?_, hI.inv_loc ?_, ?_⟩
  · intro R hR
    obtain ⟨A, S, hA, -, hRA, -, -, hgen, -, hnz⟩ := hloc R hR
    exact ⟨A, S, hA, hRA, hgen, hnz⟩
  · intro R hR
    obtain ⟨A, S, hA, hAi, hRA, -, -, hgen, hhom, -⟩ := hloc R hR
    exact ⟨A, S, hA, hAi, hRA, hgen, hhom⟩
  · intro R hR f hf
    obtain ⟨hWv, -, -, hQ, -⟩ := hM.var hW
    have hfR : f ∈ R := by
      obtain ⟨S, -, hSR, -, hJS⟩ := ValuativePointProperties.exists_finite_generators hWv hQ.1 (hV'.1 hR)
      rw [hJS] at hf
      exact mem_of_mem_span_of_subset hSR f hf
    obtain ⟨M, hM'⟩ := hM.piPow K' (j + 1) F' Jp hJ
    refine ⟨hfR, M * r, Submodule.subset_span ⟨pow_mem hfR _, fun R'' hR'' hle => ?_⟩⟩
    have hRV'' := trace R'' hR''
    have hf'' : f ∈ pullback F.X F.π (comapBase (K := K) R'') := by
      rw [hI.gen hWv hQ.1 (hV'.1 hR) (hV'.1 hRV'') hle]
      exact Submodule.subset_span hf
    have hπ : algebraMap K K' f ∈ F'.π R'' := by
      rw [htors.2.2.2.1 R'' hR'']
      exact Submodule.subset_span ⟨f, ⟨comapBase R'', hRV'', ⟨le_rfl, subset_rfl⟩, hf''⟩, rfl⟩
    have h1 : (algebraMap K K' f) ^ M ∈ Jp R'' :=
      hM' M le_rfl R'' hR'' (Submodule.pow_mem_pow _ (Submodule.subset_span hπ) M)
    show _ ∈ (Submodule.span R'' (Jp R'') ^ r : Submodule R'' K')
    rw [map_pow, pow_mul]
    exact Submodule.pow_mem_pow _ (Submodule.subset_span h1) r

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
