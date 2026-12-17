import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CodimensionBlowupConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.RankConditionExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussPointChains
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SpanMembership
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.UnitSpan
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem coeff_expansionOfList_mem_subfield {K : Type u} [Field K] [Algebra k K] (K₀ : Subfield K) :
    ∀ l : List (GlobalPrincipalization.LocalPresentation vk K), (∀ p ∈ l, ∀ f ∈ K₀, ∀ d, coeff d (p.τ f) ∈ K₀) →
      ∀ f ∈ K₀, ∀ d, coeff d ((GlobalPrincipalization.expansionOfList l).τ f) ∈ K₀
  | [], _, f, hf, d => by
    classical
    change coeff d (C f) ∈ K₀
    rw [coeff_C]
    split_ifs
    · exact hf
    · exact K₀.zero_mem
  | p :: l, h, f, hf, d =>
    h p List.mem_cons_self _ (coeff_expansionOfList_mem_subfield K₀ l (fun q hq => h q (List.mem_cons_of_mem _ hq)) f hf _) _

theorem oneMemOfCodimZeroMonomialIdeal_of_codimLEImpliesRankCondition (hExistsUniqueGaussPoint : GlobalPrincipalization.ExistsUniqueGaussPoint vk) (hGO : GlobalPrincipalization.GoodLocusIsOpen vk) (hCR : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CodimLEImpliesRankCondition vk)
    (hR0 : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MaximalIdealMonomialOfCodimZero vk) (hGD : BallFamilies.GoodnessDescendsFromGenericTranslate vk) (hGam : BallFamilies.GaussPointProperties vk) (hChF : BallFamilies.ChainProperties vk)
    (hSer : BallFamilies.CoeffSpanProperties vk) (hKeep : BallFamilies.CoeffPreservationProperties vk) (hBall : BallFamilies.BallPresentationProperties vk) (hBase : CommutativeAlgebra.SpecLocalizationProperties vk)
    (hIdealSheafProperties : CommutativeAlgebra.IdealSheafProperties vk) (hModel : CommutativeAlgebra.ModelProperties vk) (hVar : CommutativeAlgebra.VarietyProperties vk) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.OneMemOfCodimZeroMonomialIdeal vk := by
  intro K _ _ j F W V c hW hV hIV w hw z hz hwz hgood hcod I MI hst hM h1
  classical
  obtain ⟨⟨η, hη, -⟩, hη2⟩ := hExistsUniqueGaussPoint K j F W V c hW hV hIV w hw
  obtain ⟨hηt, -, -⟩ := hη2 η hη
  obtain ⟨-, -, ξ, hξV, hηξ⟩ := hηt
  obtain ⟨hξz, -, -, -, -, -, hunit⟩ := hGam.gaussPointOfAdmissibleBlowup c hW hV hIV w hw η hη z hz ξ hξV hwz hηξ
  have hzξ : z ≤ ξ := ((hBase.spec_iff).1 hξz).2.1
  have hVW : V ⊆ W := hV.1
  obtain ⟨hWvar, -, hMd, hQW, -, -⟩ := hModel.var hW
  have hVvar : IsSeparatedVariety V := hVar.openVar K V W hWvar hV ⟨z, hz⟩
  have hVV : IsOpenSubspace V V := ⟨subset_rfl, fun R hR => hV.2 R hR⟩
  have hWW : IsOpenSubspace W W := ⟨subset_rfl, fun R hR => hVar.pt hWvar hR⟩
  have hzpt : IsPoint z := by
    obtain ⟨A, hA, hzA, -⟩ := hV.2 z hz
    exact ⟨A, hA, hzA⟩
  have hzloc : IsLocalSubalgebra z := (hBase.pt hzpt).1
  have hgξ : HasLogCoordinates (pullback F.X F.π) ξ := by
    obtain ⟨A, -, hzA, hAg⟩ := (hGO K j F W hW).1.2 z ⟨hVW hz, hgood⟩
    exact (hAg (hBase.trans hzA hξz)).2
  obtain ⟨hπz, -, T, -, ⟨f₀, hf₀T, hf₀⟩, hT⟩ := hIdealSheafProperties.at_pt hWW hQW.1 (hVW hz)
  have hnz : ∃ f ∈ pullback F.X F.π z, f ≠ 0 := ⟨f₀, by rw [hT]; exact subset_span hf₀T, hf₀⟩
  have hπξ : pullback F.X F.π ξ = span ξ (pullback F.X F.π z) :=
    hIdealSheafProperties.gen hWvar hQW.1 (hVW hz) (hVW hξV) hzξ
  have hca : CodimLEAt c z 0 := hCR K j F W V c V hW hV hIV (Or.inl rfl) w hw z hz hwz 0 hcod
  have hNU := hR0 K j F W V c hW hV hIV w hw η hη z hz ξ hξV hwz hηξ hgξ hca
  obtain ⟨l, hl, -⟩ := id hca
  have : Finite (expansionOfList l).σ := (expansionOfList l).fin
  obtain ⟨τ, hτ, hτm⟩ := hSer.word_hom l
  have hτeq : (⇑τ : K → MvPowerSeries (expansionOfList l).σ K) = (expansionOfList l).τ := funext hτ
  have hgen : IsGenericTranslate (⇑τ) z ξ := by
    rw [hτeq]; exact (hGam.gen0 c hW hV hIV w hw η hη z hz ξ hξV hwz hηξ l hl).2
  have hmem := (hChF.word_ok c hz hl).1
  have hkp : ∀ p ∈ l, MapsCoeffsInto p.τ (z : Set K) := fun p hp => (hChF.mapsCoeffsInto_of_isMember c hVvar hIV hz (hmem p hp)).1
  have hkτ : MapsCoeffsInto (⇑τ) (z : Set K) := by
    rw [hτeq]; exact hSer.word_keeps l (zero_mem z) hkp
  have hrad : ∀ f ∈ pullback F.X F.π z, HasCoeffsIn (radical z (pullback F.X F.π z)) (τ f) := by
    have hkr : ∀ p ∈ l, MapsCoeffsInto p.τ (radical z (pullback F.X F.π z)) := fun p hp =>
      hKeep.krad p.τ (hkp p hp) hπz (((hChF.pi c hW hV hIV).2 z hz p (hmem p hp)).1)
    have h0 : (0 : K) ∈ radical z (pullback F.X F.π z) := ⟨zero_mem z, 1, by rw [pow_one]; exact zero_mem_span⟩
    have hw' := hSer.word_keeps l h0 hkr
    intro f hf
    rw [hτ]
    exact hw' f ⟨hπz hf, 1, by rw [pow_one]; exact subset_span hf⟩
  have hτlev : MapsFieldOfDefinitionToPowerSeries vk ⇑τ := by
    obtain ⟨K₀, hK₀, htor, hfam, -⟩ := c.lev
    refine ⟨K₀, hK₀, ?_⟩
    rw [hτeq]
    refine coeff_expansionOfList_mem_subfield vk K₀ l fun p hp => ?_
    rcases hmem p hp with rfl | ⟨m, hm, i, rfl, -⟩
    · exact htor
    · exact (hfam m hm i).2
  have hP : span ξ (monomials (pullback F.X F.π) ξ ∩ nonunitsIn ξ) ∩ z = span z (monomials (pullback F.X F.π) z ∩ nonunitsIn z) := by
    by_cases h1z : (1 : K) ∈ pullback F.X F.π z
    · have hempty : ∀ R : Subalgebra vk.integer K, (1 : K) ∈ pullback F.X F.π R →
          monomials (pullback F.X F.π) R ∩ nonunitsIn R = ∅ := by
        intro R h1R
        ext m
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hm hmN
        obtain ⟨-, n, hn⟩ := hm.2.2 h1R
        rw [one_pow] at hn
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hn
        have ha' : (a : K) * m = 1 := ha
        exact hmN.2 ⟨hm.1, hm.2.1, by rw [← eq_inv_of_mul_eq_one_left ha']; exact a.2⟩
      have h1ξ : (1 : K) ∈ pullback F.X F.π ξ := by rw [hπξ]; exact Submodule.subset_span h1z
      rw [hempty ξ h1ξ, hempty z h1z]
      ext x
      simp only [span, Submodule.span_empty, Submodule.bot_coe, Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · exact fun h => h.1
      · intro h; exact ⟨h, by rw [h]; exact z.zero_mem⟩
    · obtain ⟨R₀, hR₀, hd₀⟩ := hMd.1 z (hVW hz)
      have hg0 : F.ϖ ≠ 0 := by
        intro h; have := F.nrm; rw [h, map_zero, NNReal.coe_zero] at this; exact (Real.exp_pos _).ne this
      have hspan_ext : ∀ {A B : Subalgebra vk.integer K}, A ≤ B →
          span B (span A {algebraMap k K F.ϖ}) = span B {algebraMap k K F.ϖ} := by
        intro A B hAB
        apply Set.Subset.antisymm
        · show (Submodule.span B (span A {algebraMap k K F.ϖ}) : Set K) ⊆ Submodule.span B {algebraMap k K F.ϖ}
          apply Submodule.span_le.2
          intro y hy
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
          exact Submodule.mem_span_singleton.2 ⟨⟨a, hAB a.2⟩, rfl⟩
        · exact Submodule.span_mono (fun y hy => Submodule.subset_span hy)
      have hπzϖ : pullback F.X F.π z = span z {algebraMap k K F.ϖ} := by
        rw [hIdealSheafProperties.pull_at F.var hR₀ (hBase.pt hzpt).1 hd₀, F.const R₀ hR₀, hspan_ext hd₀.1]
      have hπξϖ : pullback F.X F.π ξ = span ξ {algebraMap k K F.ϖ} := by rw [hπξ, hπzϖ, hspan_ext hzξ]
      have hϖpos : (0 : NNReal) < vk F.ϖ := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff vk).2 hg0)
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hϖpos (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk))
      have huo : vk ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N / F.ϖ) ≤ 1 := by
        rw [map_div₀, map_pow]; exact div_le_one_of_le₀ hN.le (by positivity)
      have heq : algebraMap k K ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N) =
          algebraMap k K ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N / F.ϖ) * algebraMap k K F.ϖ := by
        rw [← map_mul, div_mul_cancel₀ _ hg0]
      have hqz : algebraMap k K ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N / F.ϖ) ∈ z :=
        show algebraMap vk.integer K ⟨_, huo⟩ ∈ z from z.algebraMap_mem _
      have hϖ₀z : algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ∈ z :=
        show algebraMap vk.integer K ⟨_, (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk)).le⟩ ∈ z from z.algebraMap_mem _
      have hvert : algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ∈ nonunitsIn z := by
        refine ⟨hϖ₀z, fun hU => h1z ?_⟩
        have hNinv : (algebraMap k K ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N))⁻¹ ∈ z := by
          rw [map_pow, ← inv_pow]; exact pow_mem hU.2.2 N
        have hinv : (algebraMap k K F.ϖ)⁻¹ ∈ z := by
          have e : (algebraMap k K F.ϖ)⁻¹ = algebraMap k K ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N / F.ϖ) *
              (algebraMap k K ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N))⁻¹ := by
            rw [heq, mul_inv, ← mul_assoc, mul_inv_cancel₀ ((map_ne_zero _).2
              (div_ne_zero (pow_ne_zero _ Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne) hg0)), one_mul]
          rw [e]; exact mul_mem hqz hNinv
        rw [hπzϖ]
        have h2 : (algebraMap k K F.ϖ)⁻¹ * algebraMap k K F.ϖ ∈ span z {algebraMap k K F.ϖ} :=
          Submodule.smul_mem _ (⟨_, hinv⟩ : z) (Submodule.subset_span rfl)
        rwa [inv_mul_cancel₀ ((map_ne_zero _).2 hg0)] at h2
      have hpk : MapsCoeffsInto τ (pullback F.X F.π z) := by
        rw [hπzϖ]
        intro f hf d
        obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hf
        show coeff d (τ ((b : K) * algebraMap k K F.ϖ)) ∈ span z {algebraMap k K F.ϖ}
        rw [map_mul, AlgHom.commutes, MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_mul_C]
        exact Submodule.smul_mem _ (⟨_, hkτ b b.2 d⟩ : z) (Submodule.subset_span rfl)
      have hrξ : algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ∈ radical ξ (pullback F.X F.π ξ) := by
        refine ⟨hzξ hϖ₀z, N, ?_⟩
        rw [hπξϖ, hspan_ext le_rfl, ← map_pow, heq]
        exact Submodule.smul_mem _ (⟨_, hzξ hqz⟩ : ξ) (Submodule.subset_span rfl)
      exact (hGD τ z ξ (pullback F.X F.π) hτm hτlev hzpt hkτ hgen hπz hnz hπξ hrad hvert
        ⟨_, hπzϖ⟩ hpk hrξ).2.2.1
  obtain ⟨C0, θ, hθ0, hθT, hMI⟩ := hM
  have hLS := ((hBall.pt (pullback F.X F.π) z C0 hzpt hπz hnz).2 θ hθ0).1 hθT
  by_cases hex : ∃ f ∈ I z, IsUnitIn ξ f
  · obtain ⟨f, hfI, hfU⟩ := hex
    have hIξ : I ξ = span ξ (I z) := hIdealSheafProperties.gen hVvar hst.1.1 hz hξV hzξ
    have hone : (1 : K) ∈ I ξ := by
      rw [hIξ]
      have h := mul_mem_span hfU.2.2 (subset_span (R := ξ) hfI)
      rwa [inv_mul_cancel₀ hfU.2.1] at h
    exact hunit I ⟨hst.1.1, hst.1.2.1, hst.2⟩ hone
  · exfalso
    have hIz : I z ⊆ z := (hIdealSheafProperties.at_pt hVV hst.1.1 hz).1
    have hIP : I z ⊆ span z (monomials (pullback F.X F.π) z ∩ nonunitsIn z) := by
      intro f hf
      have hfξ : f ∈ nonunitsIn ξ := ⟨hzξ (hIz hf), fun hu => hex ⟨f, hf, hu⟩⟩
      rw [← hP]
      refine ⟨?_, hIz hf⟩
      rw [← hNU]; exact hfξ
    have hθP : ∀ f ∈ span z (monomials (pullback F.X F.π) z ∩ nonunitsIn z),
        HasCoeffsIn (span z (monomials (pullback F.X F.π) z ∩ nonunitsIn z)) (θ f) := by
      refine hKeep.kspan θ hLS.keeps ?_
      intro m hm
      obtain ⟨u, hu, -, hθm⟩ := hLS.scales m hm.1
      rw [hθm, mul_comm]
      refine hSer.coefIn_mul hu ?_
      intro d
      rw [coeff_C]
      split_ifs
      · exact subset_span hm
      · exact zero_mem_span
    have hMIP : MI z ⊆ span z (monomials (pullback F.X F.π) z ∩ nonunitsIn z) := by
      rw [hMI]
      refine span_subset_of_subset_span ?_
      rintro g ⟨f, hf, d, rfl⟩
      exact hθP f (hIP hf) d
    have hPN : span z (monomials (pullback F.X F.π) z ∩ nonunitsIn z) ⊆ nonunitsIn z := by
      have hsub : span z (monomials (pullback F.X F.π) z ∩ nonunitsIn z) ⊆ span z (nonunitsIn z) :=
        span_subset_of_subset_span (fun x hx => subset_span hx.2)
      rw [hBase.nonU_add hzloc] at hsub
      exact hsub
    exact (hPN (hMIP h1)).2 (isUnitIn_one z)

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
