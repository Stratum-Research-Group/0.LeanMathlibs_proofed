import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ExpansionCoefficientMembership
import Desingularization.LogResolution.ThickLocalUniformization.PSpansWithinLocalization
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.GaussTuples
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace ExpansionCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} {r : Fin m → ℝ≥0}

theorem charP_ringExpChar [hq : Fact (ringExpChar Ω).Prime] : CharP Ω (ringExpChar Ω) := by
  have h : ExpChar Ω (ringExpChar Ω) := inferInstance
  generalize ringExpChar Ω = q at h hq
  cases h with
  | zero => exact absurd hq.out Nat.not_prime_one
  | prime => assumption

theorem fact_ringExpChar_prime (p : ℕ) [hp : Fact p.Prime] [CharP Ω p] : Fact (ringExpChar Ω).Prime := by
  rw [ringExpChar.eq Ω p]; exact hp

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness in
theorem pSpansWithin_axisRing_coords (A : PowerSeriesFlow L) : PSpansWithin (ringExpChar Ω) (A.Sg : Set Ω) (fun i => ((A.tt i : L) : Ω)) := fun f hf => by
  obtain ⟨c, hc, h⟩ := A.span ⟨f, mem_of_mem_axisRing A hf⟩ hf
  refine ⟨fun I => c I, hc, ?_⟩
  have := congrArg (fun x : L => (x : Ω)) h
  simpa [pMonomial] using this

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness in
theorem exists_eq_sum_pow_of_pSpansWithin {E : IntermediateField k Ω} {S : Subalgebra k Ω} (hS : (S : Set Ω) ⊆ E) {D : ℕ} (t : Fin D → E)
    (h : PSpansWithin (ringExpChar Ω) (S : Set Ω) (fun i => ((t i : E) : Ω))) (f : E) (hf : (f : Ω) ∈ S) :
    ∃ c : (Fin D → Fin (ringExpChar Ω)) → E, (∀ I, ((c I : E) : Ω) ∈ S) ∧
      f = ∑ I, (∏ i, t i ^ (I i : ℕ)) * c I ^ ringExpChar Ω := by
  obtain ⟨c, hc, e⟩ := h f hf
  refine ⟨fun I => ⟨c I, hS (hc I)⟩, hc, Subtype.ext ?_⟩
  simpa [pMonomial] using e

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness in
theorem pSpansWithin_centerSubalgebra [Fact (ringExpChar Ω).Prime] {Y : Subalgebra k Ω} {D : ℕ} {T : Fin D → Ω}
    (h : PSpansWithin (ringExpChar Ω) (Y : Set Ω) T) : PSpansWithin (ringExpChar Ω) ((centerSubalgebra (normValuation Ω) Y : Subalgebra k Ω) : Set Ω) T := by
  haveI := charP_ringExpChar (Ω := Ω)
  refine Desingularization.LogResolution.ThickLocalUniformization.CenterLocalizationPSpan.pSpansWithin_of_isRingOfFractionsIn (A := Y) ⟨le_centerSubalgebra Y, ?_⟩ fun a ha => ?_
  · rintro _ ⟨g, hg, h, hh, h1, rfl⟩
    have h0 : h ≠ 0 := by rintro rfl; simp at h1
    exact ⟨h, hh, h0, inv_mem_centerSubalgebra hh h1, by rwa [div_mul_cancel₀ _ h0]⟩
  · obtain ⟨c, hc, e⟩ := h a ha
    exact ⟨c, fun I => le_centerSubalgebra Y (hc I), e⟩

theorem centerSubalgebra_subset {E : IntermediateField k Ω} {Y : Subalgebra k Ω} (h : (Y : Set Ω) ⊆ E) :
    ((centerSubalgebra (normValuation Ω) Y : Subalgebra k Ω) : Set Ω) ⊆ E := by
  rintro _ ⟨g, hg, h', hh, -, rfl⟩; exact div_mem (h hg) (h hh)

theorem exists_isAffineModel_supAdjoinFamily (A : PowerSeriesFlow L) (hG : IsGaussPoint (normValuation Ω) L.val b r) (hr1 : ∀ i, r i ≤ 1) {κ : Subfield Ω} (hA : A.IsLocalRingOfFiniteType κ) :
    ∃ B : Subalgebra k Ω, IsAffineModel κ (normValuation Ω) (adjoinFamily L b) B ∧
      ((centerSubalgebra (normValuation Ω) (supAdjoinFamily A b) : Subalgebra k Ω) : Set Ω) = centerLocalization (normValuation Ω) B := by
  classical
  obtain ⟨B, hB, hS⟩ := hA
  have hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc => by
    have h1 : normValuation Ω (algebraMap k Ω c) ≤ 1 := hB.2.1 _ (B.algebraMap_mem c)
    have h2 : normValuation Ω (algebraMap k Ω c⁻¹) ≤ 1 := hB.2.1 _ (B.algebraMap_mem _)
    have h0 : 0 < normValuation Ω (algebraMap k Ω c) := by
      rw [pos_iff_ne_zero, Valuation.ne_zero_iff]; simpa using hc
    rw [map_inv₀, map_inv₀, inv_le_one₀ h0] at h2
    exact le_antisymm h1 h2
  have h := hB.sup_adjoin hw (Finset.univ.image b) (fun z hz => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz; exact (hG.1 i).le.trans (hr1 i))
  have e : ((Finset.univ.image b : Finset Ω) : Set Ω) = Set.range b := by simp
  rw [e] at h
  refine ⟨_, h, ?_⟩
  have hSg : A.Sg = centerSubalgebra (normValuation Ω) B := SetLike.coe_injective hS
  rw [supAdjoinFamily, hSg, Desingularization.LogResolution.LocalMonomialization.centerSubalgebra_sup_centerSubalgebra]; rfl

theorem extendedCoordinates_mem (A : PowerSeriesFlow L) (i : Fin (A.D + m)) : ((extendedCoordinates A b i : adjoinFamily L b) : Ω) ∈ supAdjoinFamily A b := by
  have : ((extendedCoordinates A b i : adjoinFamily L b) : Ω) ∈ Set.range (fun i => ((extendedCoordinates A b i : adjoinFamily L b) : Ω)) := ⟨i, rfl⟩
  rw [range_extendedCoordinates] at this
  rcases this with ⟨j, hj⟩ | hj
  · exact hj ▸ (le_sup_left : A.Sg ≤ supAdjoinFamily A b) (A.tt_mem j)
  · exact (le_sup_right : _ ≤ supAdjoinFamily A b) (Algebra.subset_adjoin hj)

variable [Fact (ringExpChar Ω).Prime]

theorem isPBasis_extendedCoordinates (A : PowerSeriesFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) :
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis (ringExpChar Ω) (extendedCoordinates A b) := by
  haveI := charP_ringExpChar (Ω := Ω)
  have hGT : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.IsGaussTuple (normValuation Ω) L b := by
    refine ⟨fun i h => ?_, fun P d => ?_⟩
    · have := hG.1 i; rw [h, map_zero] at this; exact (hr i).ne this
    · have := hG.2 P d
      simp only [← hG.1] at this
      exact this
  exact (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.isPBasis_append_and_isThick_iff_of_isGaussTuple (ringExpChar Ω) hGT rfl le_sup_left (apply_mem_adjoinFamily b) A.tt A.pb).1

theorem pSpansWithin_extendedCoordinates (A : PowerSeriesFlow L) : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PSpansWithin (ringExpChar Ω) ((centerSubalgebra (normValuation Ω) (supAdjoinFamily A b) : Subalgebra k Ω) : Set Ω)
    (fun i => ((extendedCoordinates A b i : adjoinFamily L b) : Ω)) := by
  haveI := charP_ringExpChar (Ω := Ω)
  refine pSpansWithin_centerSubalgebra (Desingularization.LogResolution.ThickLocalUniformization.CenterLocalizationPSpan.pSpansWithin_sup_adjoin (pSpansWithin_axisRing_coords A) (extendedCoordinates_mem A) (fun i => ?_) ?_)
  · rw [range_extendedCoordinates]; exact Or.inl ⟨i, rfl⟩
  · rw [range_extendedCoordinates]; exact Set.subset_union_right

noncomputable def extendedTranslation (A : PowerSeriesFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) (hr1 : ∀ i, r i ≤ 1) :
    PowerSeriesFlow (adjoinFamily L b) where
  τ := extendedTaylorAlgHom A.τ hr hG A.τ0
  τ0 := constantCoeff_extendedTaylorAlgHom A.τ hr hG A.τ0
  cap := A.cap
  cap_pos := A.cap_pos
  cap_lt := A.cap_lt
  Sg := centerSubalgebra (normValuation Ω) (supAdjoinFamily A b)
  Sg_aff := by
    obtain ⟨κ, h⟩ := A.Sg_aff
    exact ⟨κ, exists_isAffineModel_supAdjoinFamily A hG hr1 h⟩
  Sg_co := fun f e hf => expansionCoeff_mem_centerSubalgebra _ (constantCoeff_extendedTaylorAlgHom A.τ hr hG A.τ0) (supAdjoinFamily A b) (supAdjoinFamily_subset A)
    (fun y hy e => expansionCoeff_mem_centerSubalgebra_supAdjoinFamily A hr hG y hy e) f hf e
  D := A.D + m
  tt := extendedCoordinates A b
  tt_mem := fun i => le_centerSubalgebra _ (extendedCoordinates_mem A i)
  pb := isPBasis_extendedCoordinates A hr hG
  span := exists_eq_sum_pow_of_pSpansWithin (centerSubalgebra_subset (supAdjoinFamily_subset A)) _ (pSpansWithin_extendedCoordinates A)
  poly := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · obtain ⟨d, hd⟩ := A.poly i
      refine ⟨d, fun e he => ?_⟩
      have : extendedCoordinates A b (Fin.castAdd m i) = inclusion b (A.tt i) := by simp [extendedCoordinates]
      rw [this, expansionCoeff_extendedTaylorAlgHom_inclusion]; exact hd e he
    · refine ⟨0, fun e he => ?_⟩
      have : extendedCoordinates A b (Fin.natAdd A.D i) = familyElem b i := by simp [extendedCoordinates]
      rw [this, expansionCoeff_extendedTaylorAlgHom_familyElem, if_neg (Nat.pos_iff_ne_zero.1 he)]
  lawc := inclusion b A.lawc
  law_le := A.law_le
  map_lawConst_eq_C := by rw [extendedTaylorAlgHom_inclusion, A.map_lawConst_eq_C, PowerSeries.map_C]
  law := expansionCoeff_coeff_extendedTaylorAlgHom_eq_sum A hr hG

end ExpansionCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
