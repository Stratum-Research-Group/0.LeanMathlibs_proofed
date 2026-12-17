import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GenericTranslate
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GenericTranslateNormalizedBlowup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.NonunitsSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNormExpansionList
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PowerMultipleCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.RelativeSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SemistableUnitIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussPointDescent
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K}

theorem exists_pow_eq_mul_of_isRankOneValuation {δ : Subalgebra vk.integer K} (hδ : IsRankOneValuation δ) {h x : K} (h0 : h ≠ 0) (hx : x ∈ nonunitsIn δ) :
    ∃ n : ℕ, ∃ a ∈ δ, x ^ n = a * h := by
  by_contra hcon
  push_neg at hcon
  have hx0 : x ≠ 0 := fun e => hcon 1 0 δ.zero_mem (by rw [e, pow_one, zero_mul])
  have hall : ∀ n : ℕ, h * x⁻¹ ^ n ∈ δ := by
    intro n
    rcases hδ.1 (x ^ n / h) with h1 | h1
    · exact absurd (div_mul_cancel₀ _ h0).symm (hcon n _ h1)
    · have e : (x ^ n / h)⁻¹ = h * x⁻¹ ^ n := by rw [inv_div, inv_pow, div_eq_mul_inv]
      rw [← e]; exact h1
  exact hx.2 ⟨hx.1, hx0, SeriesSubring.mem_of_forall_mul_pow_mem_of_isRankOneValuation hδ h0 hall⟩

theorem radical_span_eq_nonunitsIn (hB : SpecLocalizationProperties vk) {δ : Subalgebra vk.integer K} (hδ1 : IsRankOneValuation δ) (hδ : IsLocalSubalgebra δ)
    {πz πδ : Set K} (hπδ : πδ = span δ πz) (hsub : πz ⊆ nonunitsIn δ) {h : K} (hh : h ∈ πz) (h0 : h ≠ 0) :
    radical δ πδ = nonunitsIn δ := by
  ext x
  constructor
  · rintro ⟨hx, n, hn⟩
    rw [hπδ, span_span] at hn
    have h1 : span δ πz ⊆ nonunitsIn δ := by
      rw [← hB.nonU_add hδ]; exact span_mono hsub
    exact mem_nonunitsIn_of_not_isUnitIn_pow hx (h1 hn).2
  · intro hx
    obtain ⟨n, a, ha, e⟩ := exists_pow_eq_mul_of_isRankOneValuation hδ1 h0 hx
    refine ⟨hx.1, n, ?_⟩
    rw [e]
    exact mul_mem_span ha (subset_span _ _ (by rw [hπδ]; exact subset_span _ _ hh))

theorem properties_descend_of_isGaussPoint (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hA : CoeffSpanProperties vk) (hG : GaussNormProperties vk) (hC : ChainProperties vk) (hP : ValuationPointProperties vk)
    (hM : ModelProperties vk) (hId : IdealSheafProperties vk) (hIc : IntegralClosureOfIdealProperties vk) (hKp : CoeffPreservationProperties vk) (hKr : KrullDomainProperty vk) (hS : StabilityProperties vk)
    (hGD : GoodnessDescendsFromGenericTranslate vk) {W : ModelSpace vk K} (c : PresentationChain F V) (hW : F.IsAdmissibleBlowup W) (ho : IsOpenSubspace V W)
    (hI : F.G.IsCoveredByHomogeneousCharts V) {w η : SeminormPoint vk K} (hg : c.IsGaussPoint w η) {z ξ : Subalgebra vk.integer K} (hz : z ∈ V)
    (hξ : ξ ∈ V) (hw : w.HasCenter z) (hη : η.HasCenter ξ) :
    ξ ∈ spec z ∧
    (HasLogCoordinates (pullback F.X F.π) ξ → HasLogCoordinates (pullback F.X F.π) z) ∧ (IsSemistableAt (pullback F.X F.π) ξ → IsSemistableAt (pullback F.X F.π) z) ∧
    (∀ m ∈ monomials (pullback F.X F.π) ξ, ∃ m' ∈ monomials (pullback F.X F.π) z, IsUnitIn ξ (m / m')) ∧
    (∀ f ∈ ξ, ∀ g ∈ monomials (pullback F.X F.π) z, g * f ∈ z → f ∈ z) ∧
    (∀ J, IsStrictlyStable c V J → IsPrincipalAt J ξ → IsPrincipalAt J z) ∧
    ∀ J, IsStable c V J → (1 : K) ∈ J ξ → (1 : K) ∈ J z := by
  have hMv := hM.var hW
  have hWv := hMv.1
  have hVv : IsSeparatedVariety V := isSeparatedVariety_of_isOpenSubspace hV hWv ho hz
  obtain ⟨l, hl⟩ := hC.word_ex c hVv hz
  obtain ⟨-, hgen⟩ := eq_gaussNorm_and_isGenericTranslate hB hV hA hG hC hP c hVv hI hg hz hξ hw hη hl
  obtain ⟨τ, hτ, hmove⟩ := hA.word_hom l
  have hfun : (⇑τ : K → MvPowerSeries (expansionOfList l).σ K) = (expansionOfList l).τ := funext hτ
  have := (expansionOfList l).fin
  have hgenτ : IsGenericTranslate τ z ξ := by rw [hfun]; exact hgen
  have hzpt : IsPoint z := isPoint_of_mem hV hVv hz
  have hkz : MapsCoeffsInto τ z := by rw [hfun]; exact mapsCoeffsInto_of_isPresentationWordAt hA hC hVv hI hz hl
  have hzξ : z ≤ ξ := ((hV.gen hVv hz).1 hgen.1).2
  have hπW : IsCoherentIdealSheaf W (pullback F.X F.π) := hMv.2.2.2.1.1
  have hzW : z ∈ W := ho.1 hz
  have hξW : ξ ∈ W := ho.1 hξ
  obtain ⟨hπz, -, T, -, ⟨h0, hh0T, hh0ne⟩, hπT⟩ := hId.at_pt (isOpenSubspace_self hV hWv) hπW hzW
  have hh0 : h0 ∈ pullback F.X F.π z := by rw [hπT]; exact subset_span _ _ hh0T
  have hπξ : pullback F.X F.π ξ = span ξ (pullback F.X F.π z) := hId.gen hWv hπW hzW hξW hzξ
  have hpiC := hC.pi c hW ho hI
  have hkrad : ∀ p ∈ l, MapsCoeffsInto p.τ (radical z (pullback F.X F.π z)) := fun p hp =>
    hKp.krad p.τ (hC.mapsCoeffsInto_of_isMember c hVv hI hz (isMember_of_isPresentationWordAt hl p hp)).1 hπz
      ((hpiC.2 z hz p (isMember_of_isPresentationWordAt hl p hp)).1)
  have hrad0 : (0 : K) ∈ radical z (pullback F.X F.π z) :=
    ⟨z.zero_mem, 1, by rw [pow_one]; exact Submodule.zero_mem _⟩
  have hcoef : ∀ f ∈ pullback F.X F.π z, HasCoeffsIn (radical z (pullback F.X F.π z)) (τ f) := fun f hf => by
    rw [hτ]
    exact hA.word_keeps l hrad0 hkrad f ⟨hπz hf, 1, by rw [pow_one]; exact subset_span _ _ hf⟩
  have hτlev : MapsFieldOfDefinitionToPowerSeries vk ⇑τ := by rw [hfun]; exact GaussNorms.mapsFieldOfDefinitionToPowerSeries_expansionOfList hC c hz hl
  have hz1 : (z : Set K) = span z {1} := by
    apply Set.Subset.antisymm
    · intro x hx
      have := mul_mem_span hx (subset_span z {(1 : K)} rfl)
      rwa [mul_one] at this
    · exact span_subset_of_subset (fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact z.one_mem)
  obtain ⟨R₀, hR₀, hd₀⟩ := hMv.2.2.1.1 z hzW
  have hπzϖ : pullback F.X F.π z = span z {algebraMap k K F.ϖ} := by
    rw [hId.pull_at F.var hR₀ (hB.pt hzpt).1 hd₀, F.const R₀ hR₀, HomogenizationCoeffs.spanIn_spanIn_of_le hd₀.1]
  have hπξϖ : pullback F.X F.π ξ = span ξ {algebraMap k K F.ϖ} := by rw [hπξ, hπzϖ, HomogenizationCoeffs.spanIn_spanIn_of_le hzξ]
  have key : (HasLogCoordinates (pullback F.X F.π) ξ → HasLogCoordinates (pullback F.X F.π) z) ∧ (IsSemistableAt (pullback F.X F.π) ξ → IsSemistableAt (pullback F.X F.π) z) ∧
      (∀ m ∈ monomials (pullback F.X F.π) ξ, ∃ m' ∈ monomials (pullback F.X F.π) z, IsUnitIn ξ (m / m')) := by
    by_cases h1 : (1 : K) ∈ pullback F.X F.π z
    · have hgood : HasLogCoordinates (pullback F.X F.π) z := by
        obtain ⟨hRX, h1'⟩ := (hMv.2.2.2.2.2 z).mp ⟨hzW, h1⟩
        show Nonempty (LogCoordinates z (pullback F.X F.π z))
        rw [hId.pull_self F.var F.idl hRX]
        exact F.reg z hRX h1'
      refine ⟨fun _ => hgood, fun _ => ?_, fun m hm => ?_⟩
      · obtain ⟨C0⟩ := hgood; exact ⟨C0, ChainLiftsToBlowup.isSemistable_of_one_mem C0 h1⟩
      · have h1ξ : (1 : K) ∈ pullback F.X F.π ξ := by rw [hπξ]; exact subset_span _ _ h1
        obtain ⟨-, n, hn⟩ := hm.2.2 h1ξ
        obtain ⟨a, ha, e⟩ := exists_eq_mul_of_mem_span_singleton hn
        have ea : a = m⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← e, one_pow])
        refine ⟨1, ⟨z.one_mem, one_ne_zero, fun x hx => ⟨hπz hx, 1, ?_⟩⟩, ?_⟩
        · rw [pow_one, ← hz1]; exact hπz hx
        · rw [div_one]; exact ⟨hm.1, hm.2.1, ea ▸ ha⟩
    · have hϖ0 : F.ϖ ≠ 0 := by
        intro h; have := F.nrm; rw [h, map_zero, NNReal.coe_zero] at this; exact (Real.exp_pos _).ne this
      have hϖpos : (0 : NNReal) < vk F.ϖ := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff vk).2 hϖ0)
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hϖpos (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk))
      have huo : vk ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N / F.ϖ) ≤ 1 := by
        rw [map_div₀, map_pow]; exact div_le_one_of_le₀ hN.le zero_le
      have heq : algebraMap k K ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N) =
          algebraMap k K ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N / F.ϖ) * algebraMap k K F.ϖ := by
        rw [← map_mul, div_mul_cancel₀ _ hϖ0]
      have hqz : algebraMap k K ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N / F.ϖ) ∈ z :=
        show algebraMap vk.integer K ⟨_, huo⟩ ∈ z from z.algebraMap_mem _
      have hϖ₀z : algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ∈ z :=
        show algebraMap vk.integer K ⟨_, (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk)).le⟩ ∈ z from z.algebraMap_mem _
      have hvert : algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ∈ nonunitsIn z := by
        refine ⟨hϖ₀z, fun hU => h1 ?_⟩
        have hUN : IsUnitIn z (algebraMap k K ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N)) := by
          rw [map_pow]; exact isUnitIn_pow hU N
        have hinv : (algebraMap k K F.ϖ)⁻¹ ∈ z := by
          have e : (algebraMap k K F.ϖ)⁻¹ = algebraMap k K ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N / F.ϖ) *
              (algebraMap k K ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N))⁻¹ := by
            rw [heq, mul_inv, ← mul_assoc, mul_inv_cancel₀ ((map_ne_zero _).2
              (div_ne_zero (pow_ne_zero _ Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne) hϖ0)), one_mul]
          rw [e]; exact mul_mem hqz hUN.2.2
        rw [hπzϖ]
        have h2 := mul_mem_span hinv (subset_span z {algebraMap k K F.ϖ} rfl)
        rwa [inv_mul_cancel₀ ((map_ne_zero _).2 hϖ0)] at h2
      have hprin : IsPrincipalAt (pullback F.X F.π) z := ⟨_, hπzϖ⟩
      have hpk : MapsCoeffsInto τ (pullback F.X F.π z) := by
        rw [hπzϖ]
        intro g hg d
        obtain ⟨b, hb, rfl⟩ := exists_eq_mul_of_mem_span_singleton hg
        rw [map_mul, AlgHom.commutes, MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_mul_C]
        exact mul_mem_span (hkz b hb d) (subset_span z {algebraMap k K F.ϖ} rfl)
      have hrξ : algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ∈ radical ξ (pullback F.X F.π ξ) := by
        refine ⟨hzξ hϖ₀z, N, ?_⟩
        rw [hπξϖ, HomogenizationCoeffs.spanIn_spanIn_of_le le_rfl, ← map_pow, heq]
        exact mul_mem_span (hzξ hqz) (subset_span ξ {algebraMap k K F.ϖ} rfl)
      obtain ⟨D1, -, -, D4⟩ := hGD τ z ξ (pullback F.X F.π) hmove hτlev hzpt hkz hgenτ hπz ⟨h0, hh0, hh0ne⟩ hπξ hcoef
        hvert hprin hpk hrξ
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨C⟩
        obtain ⟨c', -⟩ := D4 C
        exact ⟨c'⟩
      · rintro ⟨C, hC⟩
        obtain ⟨C', h, hiff, -⟩ := D4 C
        have hm0 : C.m ≠ 0 := by
          classical
          intro hm0
          have hinv := (C.hor hm0).2 (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)⁻¹
          have hUξ : IsUnitIn ξ (algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)) :=
            ⟨hzξ hϖ₀z, (map_ne_zero _).2 Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne, by rw [← map_inv₀]; exact hinv⟩
          obtain ⟨d, hd⟩ := (hgenτ.2 _ hϖ₀z).1 hUξ
          rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C] at hd
          split_ifs at hd
          · exact hvert.2 hd
          · exact hd.2.1 rfl
        rcases hC with hC0 | ⟨ϖ, hϖ0', hϖ1', hQ⟩
        · exact absurd hC0 hm0
        · refine ⟨C', Or.inr ⟨ϖ, hϖ0', hϖ1', fun q => (hiff q).trans ((hQ _).trans ⟨fun H => ⟨H.1, fun i => ?_⟩,
            fun H => ⟨H.1, fun i => H.2 _⟩⟩)⟩⟩
          simpa using H.2 (Fin.cast h i)
      · intro m hm
        obtain ⟨m', hm', hu, -⟩ := D1 m hm
        exact ⟨m', hm', hu⟩
  refine ⟨hgen.1, key.1, key.2.1, key.2.2, ?_, ?_, ?_⟩
  · intro f hf g hg hgf
    have hfδ : ∀ δ ∈ spec z, IsRankOneValuation δ → f ∈ δ := by
      intro δ hδ hdvr
      have hzδ : z ≤ δ := (hB.spec_iff.mp hδ).2.1
      by_cases hu : IsUnitIn δ g
      · have e : f = g⁻¹ * (g * f) := by field_simp [hg.2.1]
        rw [e]
        exact δ.mul_mem hu.2.2 (hzδ hgf)
      · have hgN : g ∈ nonunitsIn δ := ⟨hzδ hg.1, hu⟩
        have hδV : δ ∈ V := ((hV.gen hVv hz).1 hδ).1
        have hδloc : IsLocalSubalgebra δ := (hB.spec_iff.mp hδ).1
        have hsub : pullback F.X F.π z ⊆ nonunitsIn δ := by
          intro x hx
          obtain ⟨-, n, hn⟩ := hg.2.2 hx
          obtain ⟨a, ha, e⟩ := exists_eq_mul_of_mem_span_singleton hn
          exact mem_nonunitsIn_of_not_isUnitIn_pow (hzδ (hπz hx)) (n := n) (by rw [e]; exact (mul_mem_nonunitsIn (hzδ ha) hgN).2)
        have hπδ : pullback F.X F.π δ = span δ (pullback F.X F.π z) := hId.gen hWv hπW hzW (ho.1 hδV) hzδ
        have hrad : radical δ (pullback F.X F.π δ) = nonunitsIn δ := radical_span_eq_nonunitsIn hB hdvr hδloc hπδ hsub hh0 hh0ne
        have hinv : IsInvariantPoint c δ := hS.minimal c hVv hI hpiC.1 hδV hrad
        have hkS : MapsCoeffsInto (expansionOfList l).τ (nonunitsIn δ ∩ (z : Set K)) :=
          hA.word_keeps l ⟨⟨δ.zero_mem, fun h => h.2.1 rfl⟩, z.zero_mem⟩ (fun p hp => by
            have hm := isMember_of_isPresentationWordAt hl p hp
            have hkz' := (hC.mapsCoeffsInto_of_isMember c hVv hI hz hm).1
            have hkd := hinv p (hS.mem_up c hVv hz hδloc hzδ hm)
            intro f hf d
            exact ⟨hkd f hf.1 d, hkz' f hf.2 d⟩)
        have hnot : ∀ b ∈ nonunitsIn δ ∩ (z : Set K), ¬ IsUnitIn ξ b := by
          intro b hb hbu
          obtain ⟨d, hd⟩ := (hgen.2 b hb.2).1 hbu
          exact (hkS b hb d).1.2 (isUnitIn_mono hzδ hd)
        have hξδ : ξ ≤ δ := by
          intro x hx
          obtain ⟨a, ha, b, hb, hbu, rfl⟩ := (hB.spec_iff.mp hgen.1).2.2 x hx
          have hbδ : IsUnitIn δ b := by
            by_contra hn
            exact hnot b ⟨⟨hzδ hb, hn⟩, hb⟩ hbu
          rw [div_eq_mul_inv]
          exact δ.mul_mem (hzδ ha) hbδ.2.2
        exact hξδ hf
    exact (hKr.mem hzpt).2 hfδ
  · intro J hJ hpr
    obtain ⟨g, hg⟩ := hpr
    obtain ⟨hJz, hJspan, TJ, hTJ, -, hJT⟩ := hId.at_pt (isOpenSubspace_self hV hVv) hJ.1 hz
    have hkJ : MapsCoeffsInto τ (J z) := by
      rw [hfun]
      exact hA.word_keeps l (by rw [← hJspan]; exact Submodule.zero_mem _)
        (fun p hp => hJ.2 z hz p (isMember_of_isPresentationWordAt hl p hp))
    have hJξ : span ξ (J z) = span ξ {g} := by rw [← hId.gen hVv hJ.1 hz hξ hzξ, hg]
    obtain ⟨g', -, hg'⟩ := hKp.exists_eq_span_singleton_of_isGenericTranslate τ hmove hzpt hkz hgenτ hτlev ⟨TJ, hTJ, hJT⟩ hJz hJspan hkJ hJξ
    exact ⟨g', hg'⟩
  · intro J hJ h1
    have hEqv : IsEquivariant c V := (hC.isEquivariant_and_isEquivariant_blowup c hVv hI hJ).1
    have hsi := (hS.icl_rad c hVv hI hEqv hJ).1
    obtain ⟨hIz, hIspan, -⟩ := hId.at_pt (isOpenSubspace_self hV hVv) hsi.1 hz
    obtain ⟨hJz, hJspan, -⟩ := hId.at_pt (isOpenSubspace_self hV hVv) hJ.1 hz
    have hkI : MapsCoeffsInto τ (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal J z) := by
      rw [hfun]
      exact hA.word_keeps l (by rw [← hIspan]; exact Submodule.zero_mem _)
        (fun p hp => hsi.2 z hz p (isMember_of_isPresentationWordAt hl p hp))
    have hJI : J z ⊆ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal J z := fun x hx => (hIc.span (R := z) (I := J z)).2.2.1 (subset_span _ _ hx)
    have hsp : span ξ (z : Set K) ⊆ span ξ (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal J z) := by
      have h1' : (1 : K) ∈ span ξ (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal J z) := by
        rw [hId.gen hVv hJ.1 hz hξ hzξ] at h1
        exact span_mono hJI h1
      intro y hy
      have hyξ : y ∈ ξ := span_subset_of_subset (fun x hx => hzξ hx) hy
      have := mul_mem_span hyξ h1'
      rwa [mul_one] at this
    have hzI := hKp.ff τ hmove hzpt hkz hgenτ hτlev ⟨{1}, Set.finite_singleton _, hz1⟩ hIz subset_rfl hIspan (span_self z) hkI hkz hsp
    have h1I : (1 : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal z (J z) := hzI z.one_mem
    obtain ⟨-, n, hn⟩ := hIc.sub (R := z) (I := J z) (hB.pt hzpt).2.1 hJz h1I
    rw [one_pow, hJspan] at hn
    exact hn

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussPointDescent
