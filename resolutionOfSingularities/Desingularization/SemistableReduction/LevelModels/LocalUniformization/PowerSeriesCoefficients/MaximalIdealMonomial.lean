import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ResidueLiftsRankBound
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.RelativeSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GenericTranslate
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

set_option synthInstance.maxHeartbeats 400000

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem maximalIdealMonomialOfCodimZero (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hVar : CommutativeAlgebra.VarietyProperties vk) (hIdl : CommutativeAlgebra.IdealSheafProperties vk) (hMod : CommutativeAlgebra.ModelProperties vk)
    (hSA : CoeffSpanProperties vk) (hCh : ChainProperties vk) (hGa : GaussPointProperties vk) (hKp : CoeffPreservationProperties vk) (hGD : GoodnessDescendsFromGenericTranslate vk)
    (hMonomialEqUnitMulTerm : CommutativeAlgebra.LogCharts.MonomialEqUnitMulTerm vk) (hTermMemMonomialsAndNonUnitIff : CommutativeAlgebra.LogCharts.TermMemMonomialsAndNonUnitIff vk) : MaximalIdealMonomialOfCodimZero vk := by
  intro K _ _ j F W V c hModel hOpen hInvV w hw η hGauss z hz ξ hξ hwz hηξ hGood hCod
  classical
  obtain ⟨l, hl, ρ, n, u, n', u', htr, hdat, hR⟩ := hCod
  have hgen := (hGa.gen0 c hModel hOpen hInvV w hw η hGauss z hz ξ hξ hwz hηξ l hl).2
  obtain ⟨τ, hτeq, hτmove⟩ := hSA.word_hom l
  have hτfun : (expansionOfList l).τ = fun f => τ f := funext fun f => (hτeq f).symm
  rw [hτfun] at hgen hR hdat
  have : Finite (expansionOfList l).σ := (expansionOfList l).fin
  set π := pullback F.X F.π with hπ
  have hMv := hMod.var hModel
  have hWvar : IsSeparatedVariety W := hMv.1
  have hVW : V ⊆ W := hOpen.1
  have hVvar : IsSeparatedVariety V := hVar.openVar K V W hWvar hOpen ⟨z, hz⟩
  have hWo : IsOpenSubspace W W := ⟨subset_rfl, fun R hR => hVar.pt hWvar hR⟩
  have hPt : ∀ R ∈ V, IsPoint R := fun R hR => by
    obtain ⟨A, hA, hRA, -⟩ := hVar.pt hWvar (hVW hR)
    exact ⟨A, hA, hRA⟩
  have hPz := hPt z hz
  have hPξ := hPt ξ hξ
  have : IsLocalRing z := hB.loc_iff.1 (hB.pt hPz).1
  have hξloc : IsLocalSubalgebra ξ := (hB.pt hPξ).1
  have hle : z ≤ ξ := (hB.spec_iff.1 hgen.1).2.1
  have hπI : IsCoherentIdealSheaf W π := hMv.2.2.2.1.1
  obtain ⟨hπz, -, T, -, ⟨f0, hf0T, hf0⟩, hTspan⟩ := hIdl.at_pt hWo hπI (hVW hz)
  have hπξz : π ξ = span ξ (π z) := hIdl.gen hWvar hπI (hVW hz) (hVW hξ) hle
  have hπξ : π ξ ⊆ ξ := (hIdl.at_pt hWo hπI (hVW hξ)).1
  have hπne : ∃ f ∈ π z, f ≠ 0 := ⟨f0, by rw [hTspan]; exact Submodule.subset_span hf0T, hf0⟩
  have hmem := (hCh.word_ok c hz hl).1
  have hpi := (hCh.pi c hModel hOpen hInvV).2 z hz
  have hpk : ∀ p ∈ l, MapsCoeffsInto p.τ (z : Set K) := fun p hp => (hCh.mapsCoeffsInto_of_isMember c hVvar hInvV hz (hmem p hp)).1
  have hτk : MapsCoeffsInto τ (z : Set K) := by
    have := hSA.word_keeps l (S := (z : Set K)) (zero_mem z) hpk
    rwa [hτfun] at this
  have hS : ∀ m ∈ monomials π z, ScalesByUnit (z : Set K) τ m := by
    intro m hm
    have := hSA.word_scales l (R := z) hpk (fun p hp => (hpi p (hmem p hp)).2 m hm)
    rwa [hτfun] at this
  have hrad : ∀ f ∈ π z, HasCoeffsIn (radical z (π z)) (τ f) := by
    have hk : ∀ p ∈ l, MapsCoeffsInto p.τ (radical z (π z)) := fun p hp =>
      hKp.krad p.τ (hpk p hp) hπz (hpi p (hmem p hp)).1
    have := hSA.word_keeps l (S := radical z (π z)) ⟨zero_mem z, 1, by simp [span]⟩ hk
    rw [hτfun] at this
    intro f hf
    exact this f ⟨hπz hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  obtain ⟨C'⟩ := hGood
  have hτl : MapsFieldOfDefinitionToPowerSeries vk ⇑τ := by
    have := GaussPointDescent.mapsFieldOfDefinitionToPowerSeries_of_isPresentationWordAt c hl
    rwa [hτfun] at this
  obtain ⟨R₀, hR₀, hd₀⟩ := hMv.2.2.1.1 z (hVW hz)
  have hϖ0 : F.ϖ ≠ 0 := by
    intro h; have := F.nrm; rw [h, map_zero, NNReal.coe_zero] at this; exact (Real.exp_pos _).ne this
  have hϖ1 : vk F.ϖ < 1 := by
    have : ((vk F.ϖ : NNReal) : ℝ) < 1 := by
      rw [F.nrm]; have h := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num); rwa [Real.exp_zero] at h
    exact_mod_cast this
  have hπzϖ : π z = span z {algebraMap k K F.ϖ} := by
    rw [hπ, hIdl.pull_at F.var hR₀ (hB.pt hPz).1 hd₀, F.const R₀ hR₀, HomogenizationCoeffs.spanIn_spanIn_of_le hd₀.1]
  have hπξϖ : π ξ = span ξ {algebraMap k K F.ϖ} := by rw [hπξz, hπzϖ, HomogenizationCoeffs.spanIn_spanIn_of_le hle]
  have hϖpos : (0 : NNReal) < vk F.ϖ := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff vk).2 hϖ0)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hϖpos (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk))
  have huo : vk ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N / F.ϖ) ≤ 1 := by
    rw [map_div₀, map_pow]; exact div_le_one_of_le₀ hN.le zero_le
  have heq : algebraMap k K ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N) =
      algebraMap k K ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N / F.ϖ) * algebraMap k K F.ϖ := by
    rw [← map_mul, div_mul_cancel₀ _ hϖ0]
  have hρ : ρ ≤ C'.d + C'.r := by
    by_cases hvert : algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ∈ nonunitsIn z
    · have hprin : IsPrincipalAt π z := ⟨_, hπzϖ⟩
      have hpk : MapsCoeffsInto τ (π z) := by
        rw [hπzϖ]
        refine fun f hf => hKp.kspan τ hτk (S := {algebraMap k K F.ϖ}) (T := {algebraMap k K F.ϖ}) ?_ f hf
        rintro g rfl d
        rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, coeff_C]
        split_ifs
        · exact Submodule.subset_span rfl
        · exact Submodule.zero_mem _
      have hrξ : algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ∈ radical ξ (π ξ) := by
        refine ⟨ξ.algebraMap_mem (⟨(Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk), (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk)).le⟩ : vk.integer), N, ?_⟩
        rw [hπξϖ, HomogenizationCoeffs.spanIn_spanIn_of_le le_rfl, ← map_pow, heq]
        have hq : algebraMap k K ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N / F.ϖ) ∈ ξ :=
          show algebraMap vk.integer K ⟨_, huo⟩ ∈ ξ from ξ.algebraMap_mem _
        have h1 : algebraMap k K F.ϖ ∈ Submodule.span ξ {algebraMap k K F.ϖ} :=
          Submodule.subset_span (Set.mem_singleton _)
        have h2 := Submodule.smul_mem (Submodule.span ξ {algebraMap k K F.ϖ}) (⟨_, hq⟩ : ξ) h1
        rw [Subalgebra.smul_def, smul_eq_mul] at h2
        exact h2
      have hGDz := hGD τ z ξ π hτmove hτl hPz hτk hgen hπz hπne hπξz hrad hvert hprin hpk hrξ
      obtain ⟨c', hr, -⟩ := hGDz.2.2.2 C'
      exact NormalizedReduction.le_numResidueLifts_add_monomialRank hB τ π hτk hgen hle C' c' hr hS (fun q hq hq0 => (hTermMemMonomialsAndNonUnitIff K π z hPz hπz c' q hq hq0).1)
        (hMonomialEqUnitMulTerm K π z hPz c') n u n' u' (fun i => ⟨(hdat i).1, (hdat i).2.1, (hdat i).2.2.1, (hdat i).2.2.2.1⟩) hR
    · have hP0z : algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ∈ z :=
        z.algebraMap_mem (⟨(Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk), (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk)).le⟩ : vk.integer)
      have hU₀ : IsUnitIn z (algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)) := by
        by_contra h; exact hvert ⟨hP0z, h⟩
      have hϖU : IsUnitIn z (algebraMap k K F.ϖ) := by
        have h1 : IsUnitIn z (algebraMap k K ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N)) := by
          rw [map_pow]; exact HomogenizationCoeffs.isUnitIn_pow hU₀ N
        have hq : algebraMap k K ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N / F.ϖ) ∈ z :=
          z.algebraMap_mem (⟨_, huo⟩ : vk.integer)
        refine ⟨z.algebraMap_mem (⟨F.ϖ, hϖ1.le⟩ : vk.integer), (map_ne_zero _).2 hϖ0, ?_⟩
        have : (algebraMap k K F.ϖ)⁻¹ =
            algebraMap k K ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N / F.ϖ) * (algebraMap k K ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N))⁻¹ := by
          rw [heq, mul_inv, ← mul_assoc,
            mul_inv_cancel₀ ((map_ne_zero _).2 (div_ne_zero (pow_ne_zero _ Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne) hϖ0)), one_mul]
        rw [this]; exact mul_mem hq h1.2.2
      have hϖπ : algebraMap k K F.ϖ ∈ π z := by rw [hπzϖ]; exact Submodule.subset_span rfl
      have hMonomialsUnit : ∀ m ∈ monomials π z, IsUnitIn z m := by
        intro m hm
        obtain ⟨-, k', hk'⟩ := hm.2.2 hϖπ
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hk'
        have ha' : (a : K) * m = algebraMap k K F.ϖ ^ k' := ha
        refine ⟨hm.1, hm.2.1, ?_⟩
        have hpow : IsUnitIn z (algebraMap k K F.ϖ ^ k') := HomogenizationCoeffs.isUnitIn_pow hϖU k'
        have ha0 : (a : K) ≠ 0 := by intro h0; rw [h0, zero_mul] at ha'; exact hpow.2.1 ha'.symm
        have e : m⁻¹ = (a : K) * (algebraMap k K F.ϖ ^ k')⁻¹ := by
          rw [← ha', mul_inv, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
        rw [e]; exact mul_mem a.2 hpow.2.2
      have h1M : (1 : K) ∈ monomials π z := by
        refine ⟨z.one_mem, one_ne_zero, fun f hf => ⟨hπz hf, 1, ?_⟩⟩
        rw [pow_one]
        exact Submodule.mem_span_singleton.2 ⟨⟨f, hπz hf⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩
      have ht1 : ∀ q : k × (Fin 0 → ℤ), q.1 = 1 → monomialTerm (K := K) (fun i : Fin 0 => i.elim0) q = 1 := by
        intro q hq; simp [monomialTerm, hq]
      have := NormalizedReduction.le_numResidueLifts_add_card_of_terms hB τ π hτk hgen hle C' (fun i : Fin 0 => i.elim0) {q | q.1 = 1}
        (fun a => ⟨1, one_ne_zero, rfl⟩) hS (fun q hq _ => by rw [ht1 q hq]; exact h1M)
        (fun m hm => ⟨(1, 0), rfl, one_ne_zero, by rw [ht1 _ rfl, div_one]; exact hMonomialsUnit m hm⟩)
        n u n' u' (fun i => ⟨(hdat i).1, (hdat i).2.1, (hdat i).2.2.1, (hdat i).2.2.2.1⟩) hR
      omega
  have hdim := C'.dim
  rw [hdim] at htr
  have hle' : C'.r + C'.c + C'.d ≤ ρ + 0 := by exact_mod_cast htr
  have hc0 : C'.c = 0 := by omega
  have hy : Set.range C'.y = ∅ := by
    have : IsEmpty (Fin C'.c) := by rw [hc0]; infer_instance
    exact Set.range_eq_empty _
  have hmaxl := C'.maxl
  rw [hy, Set.union_empty] at hmaxl
  apply Set.Subset.antisymm
  · intro f hf
    rw [hmaxl] at hf
    refine Submodule.span_mono ?_ hf
    rintro g ⟨q, hq, hq0, hqn, rfl⟩
    have := hTermMemMonomialsAndNonUnitIff K π ξ hPξ hπξ C' q hq hq0
    exact ⟨this.1, this.2.2 hqn⟩
  · intro f hf
    rw [← hB.nonU_add hξloc]
    exact Submodule.span_mono (by intro g hg; exact hg.2) hf

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
