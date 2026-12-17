import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.RelativeSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GenericTranslate
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogenizationCoeffs
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem codimLEImpliesRankCondition_of_gaussNormProperties (hG : BallFamilies.GaussNormProperties vk) (hGam : BallFamilies.GaussPointProperties vk) (hCh : BallFamilies.ChainProperties vk) (hSA : BallFamilies.CoeffSpanProperties vk)
    (hGD : BallFamilies.GoodnessDescendsFromGenericTranslate vk) (hKp : BallFamilies.CoeffPreservationProperties vk) (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hV : CommutativeAlgebra.VarietyProperties vk) (hP : CommutativeAlgebra.ValuationPointProperties vk)
    (hI : CommutativeAlgebra.IdealSheafProperties vk) (hM : CommutativeAlgebra.ModelProperties vk) (hNb : CommutativeAlgebra.NormalizedBlowupProperties vk) (hCC : CommutativeAlgebra.CoeffVectorsFiniteSpanOfCommonLevel vk) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CodimLEImpliesRankCondition vk := by
  intro K _ _ j F W V c W' hW hVW hInv hW' w hw z hz hwz m hcod
  obtain ⟨R, hR, hwR, l, hl, η, hη, ξ, hξ, hηξ, ρ, n, d, a, b, htr, hcond, hind⟩ := hcod
  obtain ⟨hWvar, -, hMod, -, -, -⟩ := hM.var hW
  obtain ⟨R₀', hR₀'V, -⟩ := hw.2.2
  have hVvar : IsSeparatedVariety V := hV.openVar K V W hWvar hVW ⟨R₀', hR₀'V⟩
  have H : IsSeparatedVariety W' ∧ (∀ R' ∈ W', ∀ p, IsMember c R' p → MapsCoeffsInto p.τ R') ∧
      (∀ R' ∈ W', ∃ R₁ ∈ V, Dominates R' R₁) ∧
      (∀ z ∈ W', ∀ ξ ∈ W', w.HasCenter z → η.HasCenter ξ → ∀ l, c.IsPresentationWordAt z l →
        (∀ f ∈ z, η.v f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w ((expansionOfList l).τ f)) ∧ IsGenericTranslate (expansionOfList l).τ z ξ) := by
    rcases hW' with rfl | ⟨J, hJ, hJcos, rfl⟩
    · exact ⟨hVvar, fun R' hR' p hp => (hCh.mapsCoeffsInto_of_isMember c hVvar hInv hR' hp).1,
        fun R' hR' => ⟨R', hR', le_rfl, fun _ h => h⟩,
        fun z hz ξ hξ hwz hηξ l hl => hGam.gen0 c hW hVW hInv w hw η hη z hz ξ hξ hwz hηξ l hl⟩
    · refine ⟨(hNb.var hVvar hJ.1).1, (hCh.isEquivariant_and_isEquivariant_blowup c hVvar hInv hJ).2, fun R' hR' => ?_,
        fun z hz ξ hξ hwz hηξ l hl => hGam.gen c hW hVW hInv w hw η hη J hJ hJcos z hz ξ hξ hwz hηξ l hl⟩
      obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd⟩ := hR'
      exact ⟨R₁, hR₁, hd⟩
  obtain ⟨hW'var, hEqv, hdom, hgam⟩ := H
  obtain rfl : R = z := hP.cen_uniq hW'var hR hz hwR hwz
  obtain ⟨A, hA, hzA, -⟩ := hV.pt hW'var hR
  have hzpt : IsPoint R := ⟨A, hA, hzA⟩
  obtain ⟨hzloc, -⟩ := hB.pt hzpt
  obtain ⟨τ, hτeq, hτmove⟩ := hSA.word_hom l
  have := (expansionOfList l).fin
  have hτfun : (expansionOfList l).τ = ⇑τ := funext fun f => (hτeq f).symm
  have hτl : MapsFieldOfDefinitionToPowerSeries vk ⇑τ := by rw [← hτfun]; exact GaussPointDescent.mapsFieldOfDefinitionToPowerSeries_of_isPresentationWordAt c hl
  have hmem := mem_of_isPresentationWordAt c hl
  have hkeepP : ∀ p ∈ l, MapsCoeffsInto p.τ R := fun p hp => hEqv R hR p (hmem p hp)
  have hkeep : MapsCoeffsInto τ R := by
    have := hSA.word_keeps l (S := (R : Set K)) R.zero_mem hkeepP
    rwa [hτfun] at this
  have hME := fun p (hp : p ∈ l) =>
    hCh.mono_eqv c hW hVW hInv R hzpt (hdom R hR) p (hmem p hp) (hkeepP p hp)
  have hsc : ∀ m ∈ monomials (pullback F.X F.π) R, ScalesByUnit R τ m := fun m hm => by
    have := hSA.word_scales l (R := R) hkeepP (fun p hp => (hME p hp).2 m hm)
    rwa [hτfun] at this
  obtain ⟨hηv, hGen⟩ := hgam R hR ξ hξ hwR hηξ l hl
  rw [hτfun] at hηv hGen hind
  have hzξ : IsLocalizationOf R ξ := (hB.spec_iff.1 hGen.1).2
  obtain ⟨R₁, hR₁, hd₁⟩ := hdom R hR
  obtain ⟨R₀, hR₀, hd₀⟩ := hMod.1 R₁ (hVW.1 hR₁)
  have hdz := dominates_trans hd₁ hd₀
  have hXopen : IsOpenSubspace F.X F.X := ⟨subset_rfl, fun R hR => hV.pt F.var hR⟩
  obtain ⟨hπsub, -, T, -, ⟨f₀, hf₀T, hf₀⟩, hπT⟩ := hI.at_pt hXopen F.idl hR₀
  have hξloc := hP.cen_loc hηξ
  have hπz : pullback F.X F.π R = span R (F.π R₀) := hI.pull_at F.var hR₀ hzloc hdz
  obtain ⟨R'', ⟨hR''s, hdξ⟩, -⟩ := hB.centre hξloc (hdz.1.trans hzξ.1)
  obtain ⟨hR''X, hR₀R''⟩ := (hV.gen F.var hR₀).1 hR''s
  have hπξ : pullback F.X F.π ξ = span ξ (pullback F.X F.π R) := by
    rw [hI.pull_at F.var hR''X hξloc hdξ, hI.gen F.var F.idl hR₀ hR''X hR₀R'', spanIn_spanIn_of_le hdξ.1, hπz,
      spanIn_spanIn_of_le hzξ.1]
  have hπR : pullback F.X F.π R ⊆ R := by rw [hπz]; exact spanIn_subset (hπsub.trans hdz.1)
  have hne : ∃ f ∈ pullback F.X F.π R, f ≠ 0 := ⟨f₀, by
    rw [hπz]; apply Submodule.subset_span; rw [hπT]; exact Submodule.subset_span hf₀T, hf₀⟩
  have hrad0 : (0 : K) ∈ radical R (pullback F.X F.π R) :=
    ⟨R.zero_mem, 1, by rw [pow_one]; exact Submodule.zero_mem _⟩
  have hradK : MapsCoeffsInto τ (radical R (pullback F.X F.π R)) := by
    have := hSA.word_keeps l hrad0 fun p hp => hKp.krad p.τ (hkeepP p hp) hπR (hME p hp).1
    rwa [hτfun] at this
  have hradC : ∀ f ∈ pullback F.X F.π R, HasCoeffsIn (radical R (pullback F.X F.π R)) (τ f) := fun f hf =>
    hradK f ⟨hπR hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  have hϖ0 : F.ϖ ≠ 0 := by
    intro h; have := F.nrm; rw [h, map_zero, NNReal.coe_zero] at this; exact (Real.exp_pos _).ne this
  have hϖ1 : vk F.ϖ < 1 := by
    have : ((vk F.ϖ : NNReal) : ℝ) < 1 := by
      rw [F.nrm]; have h := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num); rwa [Real.exp_zero] at h
    exact_mod_cast this
  have hπRϖ : pullback F.X F.π R = span R {algebraMap k K F.ϖ} := by rw [hπz, F.const R₀ hR₀, spanIn_spanIn_of_le hdz.1]
  have hπξϖ : pullback F.X F.π ξ = span ξ {algebraMap k K F.ϖ} := by rw [hπξ, hπRϖ, spanIn_spanIn_of_le hzξ.1]
  have hϖpos : (0 : NNReal) < vk F.ϖ := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff vk).2 hϖ0)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hϖpos (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk))
  have huo : vk ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N / F.ϖ) ≤ 1 := by
    rw [map_div₀, map_pow]; exact div_le_one_of_le₀ hN.le zero_le
  have heq : algebraMap k K ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N) = algebraMap k K ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N / F.ϖ) * algebraMap k K F.ϖ := by
    rw [← map_mul, div_mul_cancel₀ _ hϖ0]
  have hmono : ∀ n ∈ monomials (pullback F.X F.π) ξ, ∃ m ∈ monomials (pullback F.X F.π) R, IsUnitIn ξ (n / m) := fun n hn => by
    by_cases hvert : algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ∈ nonunitsIn R
    · have hprin : IsPrincipalAt (pullback F.X F.π) R := ⟨_, hπRϖ⟩
      have hpk : MapsCoeffsInto τ (pullback F.X F.π R) := by
        rw [hπRϖ]
        refine fun f hf => hKp.kspan τ hkeep (S := {algebraMap k K F.ϖ}) (T := {algebraMap k K F.ϖ}) ?_ f hf
        rintro g rfl d
        classical
        rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, coeff_C]
        split_ifs
        · exact Submodule.subset_span rfl
        · exact Submodule.zero_mem _
      have hrξ : algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ∈ radical ξ (pullback F.X F.π ξ) := by
        refine ⟨ξ.algebraMap_mem (⟨(Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk), (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk)).le⟩ : vk.integer), N, ?_⟩
        rw [hπξϖ, spanIn_spanIn_of_le le_rfl, ← map_pow, heq]
        have hq : algebraMap k K ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N / F.ϖ) ∈ ξ :=
          show algebraMap vk.integer K ⟨_, huo⟩ ∈ ξ from ξ.algebraMap_mem _
        have h1 : algebraMap k K F.ϖ ∈ Submodule.span ξ {algebraMap k K F.ϖ} := Submodule.subset_span (Set.mem_singleton _)
        have h2 := Submodule.smul_mem (Submodule.span ξ {algebraMap k K F.ϖ}) (⟨_, hq⟩ : ξ) h1
        rw [Subalgebra.smul_def, smul_eq_mul] at h2
        exact h2
      obtain ⟨m, hm, hu, -⟩ := (hGD τ R ξ (pullback F.X F.π) hτmove hτl hzpt hkeep hGen hπR hne hπξ hradC hvert hprin hpk
        hrξ).1 n hn
      exact ⟨m, hm, hu⟩
    · have hP0R : algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ∈ R := R.algebraMap_mem (⟨(Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk), (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk)).le⟩ : vk.integer)
      have hU₀ : IsUnitIn R (algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)) := by
        by_contra h; exact hvert ⟨hP0R, h⟩
      have hϖU : IsUnitIn ξ (algebraMap k K F.ϖ) := by
        have h1 : IsUnitIn ξ (algebraMap k K ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N)) := by
          rw [map_pow]; have h := isUnitIn_pow hU₀ N; exact ⟨hzξ.1 h.1, h.2.1, hzξ.1 h.2.2⟩
        have hq : algebraMap k K ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N / F.ϖ) ∈ ξ := ξ.algebraMap_mem (⟨_, huo⟩ : vk.integer)
        refine ⟨ξ.algebraMap_mem (⟨F.ϖ, hϖ1.le⟩ : vk.integer), (map_ne_zero _).2 hϖ0, ?_⟩
        have : (algebraMap k K F.ϖ)⁻¹ = algebraMap k K ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N / F.ϖ) * (algebraMap k K ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N))⁻¹ := by
          rw [heq, mul_inv, ← mul_assoc, mul_inv_cancel₀ ((map_ne_zero _).2 (div_ne_zero (pow_ne_zero _ Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne) hϖ0)),
            one_mul]
        rw [this]; exact mul_mem hq h1.2.2
      have hϖπ : algebraMap k K F.ϖ ∈ pullback F.X F.π ξ := by rw [hπξϖ]; exact Submodule.subset_span rfl
      obtain ⟨-, k', hk'⟩ := hn.2.2 hϖπ
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hk'
      have ha' : (a : K) * n = algebraMap k K F.ϖ ^ k' := ha
      have hnU : IsUnitIn ξ n := by
        refine ⟨hn.1, hn.2.1, ?_⟩
        have hpow : IsUnitIn ξ (algebraMap k K F.ϖ ^ k') := isUnitIn_pow hϖU k'
        have ha0 : (a : K) ≠ 0 := by intro h0; rw [h0, zero_mul] at ha'; exact hpow.2.1 ha'.symm
        have e : n⁻¹ = (a : K) * (algebraMap k K F.ϖ ^ k')⁻¹ := by
          rw [← ha', mul_inv, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
        rw [e]; exact mul_mem a.2 hpow.2.2
      refine ⟨1, ⟨R.one_mem, one_ne_zero, fun f hf => ⟨hπR hf, 1, ?_⟩⟩, by rw [div_one]; exact hnU⟩
      rw [pow_one]; exact Submodule.mem_span_singleton.2 ⟨⟨f, hπR hf⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩
  obtain ⟨N, U, N', U', hc, hr⟩ := exists_monomials_units_rankIn_of_leadingCoeffsAlgIndependent hG hB hCC (Or.inl hzpt) hwR hηξ hzξ τ hτl hkeep hηv hmono hsc n d a b hcond hind
  refine ⟨l, hl, ρ, N, U, N', U', htr, ?_, ?_⟩ <;> rw [hτfun]
  · exact hc
  · exact hr

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
