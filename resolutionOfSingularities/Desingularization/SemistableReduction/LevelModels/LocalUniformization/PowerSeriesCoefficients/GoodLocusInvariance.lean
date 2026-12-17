import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SemistableUnitIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.RelativeSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainLiftsToBlowup
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem exists_isStableIdeal_radical_eq_complementIdeal (hStabilityProperties : StabilityProperties vk) (hModel : ModelProperties vk) (hVar : VarietyProperties vk) (hIdealSheafProperties : IdealSheafProperties vk) (hIcl : IntegralClosureOfIdealProperties vk)
    {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {W V : ModelSpace vk K} (c : PresentationChain F V)
    (P : Subalgebra vk.integer K → Prop) (hW : F.IsAdmissibleBlowup W) (hVW : IsOpenSubspace V W) (hne : V.Nonempty) (hVi : F.G.IsCoveredByHomogeneousCharts V)
    (hopen : IsOpenSubspace {R ∈ W | P R} W) (hoff : ∀ R ∈ V, (1 : K) ∈ pullback F.X F.π R → P R)
    (hdesc : ∀ z ∈ V, ∀ p, IsMember c z p → ∀ ξ, IsGenericTranslate p.τ z ξ → ξ ∈ V → P ξ → P z) :
    (∃ J, c.IsStableIdeal V J ∧ IsStrictlyStable c V J ∧ ∀ R ∈ V, radical R (J R) = complementIdeal V {R ∈ V | P R} R) ∧ F.G.IsCoveredByHomogeneousCharts {R ∈ V | P R} := by
  have hWv := hModel.var hW
  have hVvar := hVar.openVar K V W hWv.1 hVW hne
  have hVV := isOpenSubspace_self hVar hVvar
  have hQV : F.IsAdmissibleIdeal V (pullback F.X F.π) := isAdmissibleIdeal_of_subset hWv.2.2.2.1 hVW.1
  have hset : {R ∈ V | P R} = V ∩ {R ∈ W | P R} := by
    ext R; exact ⟨fun h => ⟨h.1, hVW.1 h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have hUV : IsOpenSubspace {R ∈ V | P R} V := by
    refine isOpenSubspace_of_subset (W := W) ?_ (fun R hR => hR.1)
    rw [hset]; exact hVar.inter hVW hopen
  have htop := hVar.top hVvar
  have hUne : ({R ∈ V | P R} : ModelSpace vk K).Nonempty := by
    refine ⟨⊤, htop, hoff ⊤ htop ?_⟩
    obtain ⟨T, -, ⟨f, hfT, hf0⟩, hT⟩ := (hIdealSheafProperties.at_pt hVV hQV.1 htop).2.2
    rw [hT, ← inv_mul_cancel₀ hf0]
    exact mul_mem_span Algebra.mem_top (Submodule.subset_span hfT)
  have hcl := hStabilityProperties.compl c hVvar hVi hUV hUne
    (fun z hz p hp ξ hg hξ => ⟨hz, hdesc z hz p hp ξ hg hξ.1 hξ.2⟩)
  obtain ⟨⟨J, hJS, hJinv, hJrad⟩, hUi⟩ := hcl
  refine ⟨⟨J, ⟨⟨hJS.1, hJinv, ?_⟩, ?_⟩, hJS, hJrad⟩, hUi⟩
  · intro R hR f hf
    have hfR : f ∈ R := (hIdealSheafProperties.at_pt hVV hQV.1 hR).1 hf
    have hmem : f ∈ complementIdeal V {R ∈ V | P R} R := by
      refine ⟨hfR, fun R' hR' hle hnU => ⟨hle hfR, fun hU => hnU ⟨hR', hoff R' hR' ?_⟩⟩⟩
      rw [hIdealSheafProperties.gen hVvar hQV.1 hR hR' hle, ← inv_mul_cancel₀ hU.2.1]
      exact mul_mem_span hU.2.2 (Submodule.subset_span hf)
    rw [hJrad R hR]; exact hmem
  · intro m hm R hR p hp f hf d
    exact hIcl.span.2.2.1 (Submodule.subset_span (hJS.2 R hR p (Or.inr ⟨m, hm, hp⟩) f hf d))

theorem exists_logCoordinates_of_isGenericTranslate (hB : SpecLocalizationProperties vk) (hChF : ChainProperties vk) (hModel : ModelProperties vk) (hVar : VarietyProperties vk) (hIdealSheafProperties : IdealSheafProperties vk) (hGD : GoodnessDescendsFromGenericTranslate vk)
    {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {W V : ModelSpace vk K} (c : PresentationChain F V)
    (hW : F.IsAdmissibleBlowup W) (hVW : IsOpenSubspace V W) (hne : V.Nonempty) (hVi : F.G.IsCoveredByHomogeneousCharts V) :
    ∀ z ∈ V, (1 : K) ∉ pullback F.X F.π z → ∀ p, IsMember c z p → ∀ ξ, IsGenericTranslate p.τ z ξ → ξ ∈ V → ∀ C : LogCoordinates ξ (pullback F.X F.π ξ),
      (∃ C' : LogCoordinates z (pullback F.X F.π z), ∃ h : C'.r = C.r,
        ∀ q : k × (Fin C'.r → ℤ), q ∈ C'.monoid ↔ (q.1, fun i => q.2 (Fin.cast h.symm i)) ∈ C.monoid) ∧ C.m ≠ 0 := by
  intro z hz h1 p hp ξ hg hξ C
  have hWv := hModel.var hW
  have hVvar := hVar.openVar K V W hWv.1 hVW hne
  have hVV := isOpenSubspace_self hVar hVvar
  have hQV : F.IsAdmissibleIdeal V (pullback F.X F.π) := isAdmissibleIdeal_of_subset hWv.2.2.2.1 hVW.1
  have hPt : IsPoint z := by obtain ⟨A, hA, hzA, -⟩ := hVar.pt hVvar hz; exact ⟨A, hA, hzA⟩
  have hat := hIdealSheafProperties.at_pt hVV hQV.1 hz
  have hle : z ≤ ξ := ((hVar.gen hVvar hz).mp hg.1).2
  obtain ⟨T, -, ⟨f, hfT, hf0⟩, hT⟩ := hat.2.2
  have hkz : MapsCoeffsInto p.τ z := (hChF.mapsCoeffsInto_of_isMember c hVvar hVi hz hp).1
  obtain ⟨R₀, hR₀, hd₀⟩ := hWv.2.2.1.1 z (hVW.1 hz)
  have hzloc : IsLocalSubalgebra z := (hB.pt hPt).1
  have hπz : pullback F.X F.π z = span z {algebraMap k K F.ϖ} := by
    rw [hIdealSheafProperties.pull_at F.var hR₀ hzloc hd₀, F.const R₀ hR₀, HomogenizationCoeffs.spanIn_spanIn_of_le hd₀.1]
  have hext : pullback F.X F.π ξ = span ξ (pullback F.X F.π z) := hIdealSheafProperties.gen hVvar hQV.1 hz hξ hle
  have hπξ : pullback F.X F.π ξ = span ξ {algebraMap k K F.ϖ} := by rw [hext, hπz, HomogenizationCoeffs.spanIn_spanIn_of_le hle]
  have hϖ0 : F.ϖ ≠ 0 := by
    intro h; have := F.nrm; rw [h, map_zero, NNReal.coe_zero] at this; exact (Real.exp_pos _).ne this
  have hϖ1 : vk F.ϖ < 1 := by
    have : ((vk F.ϖ : NNReal) : ℝ) < 1 := by
      rw [F.nrm]; have h := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num); rwa [Real.exp_zero] at h
    exact_mod_cast this
  have hϖpos : (0 : NNReal) < vk F.ϖ := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff vk).2 hϖ0)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hϖpos (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk))
  have huo : vk ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N / F.ϖ) ≤ 1 := by
    rw [map_div₀, map_pow]; exact div_le_one_of_le₀ hN.le zero_le
  have heq : algebraMap k K ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N) =
      algebraMap k K ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N / F.ϖ) * algebraMap k K F.ϖ := by
    rw [← map_mul, div_mul_cancel₀ _ hϖ0]
  have hϖz : algebraMap k K F.ϖ ∈ z := show algebraMap vk.integer K ⟨F.ϖ, hϖ1.le⟩ ∈ z from z.algebraMap_mem _
  have hqz : algebraMap k K ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N / F.ϖ) ∈ z :=
    show algebraMap vk.integer K ⟨_, huo⟩ ∈ z from z.algebraMap_mem _
  have hϖ₀z : algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ∈ z :=
    show algebraMap vk.integer K ⟨_, (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk)).le⟩ ∈ z from z.algebraMap_mem _
  have hvert : algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ∈ nonunitsIn z := by
    refine ⟨hϖ₀z, fun hU => h1 ?_⟩
    have hUN : IsUnitIn z (algebraMap k K ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N)) := by
      rw [map_pow]; exact HomogenizationCoeffs.isUnitIn_pow hU N
    have hinv : (algebraMap k K F.ϖ)⁻¹ ∈ z := by
      have e : (algebraMap k K F.ϖ)⁻¹ = algebraMap k K ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N / F.ϖ) *
          (algebraMap k K ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N))⁻¹ := by
        rw [heq, mul_inv, ← mul_assoc, mul_inv_cancel₀ ((map_ne_zero _).2
          (div_ne_zero (pow_ne_zero _ Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne) hϖ0)), one_mul]
      rw [e]; exact mul_mem hqz hUN.2.2
    rw [hπz]
    have h2 := Submodule.smul_mem (Submodule.span z {algebraMap k K F.ϖ}) (⟨_, hinv⟩ : z)
      (Submodule.subset_span (Set.mem_singleton _))
    rw [Subalgebra.smul_def, smul_eq_mul, inv_mul_cancel₀ ((map_ne_zero _).2 hϖ0)] at h2
    exact h2
  have hprin : IsPrincipalAt (pullback F.X F.π) z := ⟨_, hπz⟩
  have hpk : MapsCoeffsInto p.τ (pullback F.X F.π z) := by
    rw [hπz]
    intro g hg d
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hg
    rw [← hb, Subalgebra.smul_def, smul_eq_mul, map_mul, AlgHom.commutes, MvPowerSeries.algebraMap_apply, coeff_mul_C]
    have h2 := Submodule.smul_mem (Submodule.span z {algebraMap k K F.ϖ}) (⟨_, hkz b b.2 d⟩ : z)
      (Submodule.subset_span (Set.mem_singleton _))
    rw [Subalgebra.smul_def, smul_eq_mul] at h2
    exact h2
  have hrξ : algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ∈ radical ξ (pullback F.X F.π ξ) := by
    refine ⟨hle hϖ₀z, N, ?_⟩
    rw [hπξ, HomogenizationCoeffs.spanIn_spanIn_of_le le_rfl, ← map_pow, heq]
    have h2 := Submodule.smul_mem (Submodule.span ξ {algebraMap k K F.ϖ}) (⟨_, hle hqz⟩ : ξ)
      (Submodule.subset_span (Set.mem_singleton _))
    rw [Subalgebra.smul_def, smul_eq_mul] at h2
    exact h2
  obtain ⟨C', h, hQ, -⟩ := (hGD p.τ z ξ (pullback F.X F.π) p.id0 p.lev hPt hkz hg hat.1
    ⟨f, hT ▸ Submodule.subset_span hfT, hf0⟩ hext ((hChF.pi c hW hVW hVi).2 z hz p hp).1 hvert hprin hpk hrξ).2.2.2 C
  have hm0 : C.m ≠ 0 := by
    classical
    intro hm0
    have hinv := (C.hor hm0).2 (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)⁻¹
    have hUξ : IsUnitIn ξ (algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)) :=
      ⟨hle hϖ₀z, (map_ne_zero _).2 Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne, by rw [← map_inv₀]; exact hinv⟩
    obtain ⟨d, hd⟩ := (hg.2 _ hϖ₀z).1 hUξ
    have hτ0 : p.τ (algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)) = MvPowerSeries.C (algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)) := by
      rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply]
    rw [hτ0, coeff_C] at hd
    split_ifs at hd
    · exact hvert.2 hd
    · exact hd.2.1 rfl
  exact ⟨⟨C', h, hQ⟩, hm0⟩

theorem goodLocusInvariant (hB : SpecLocalizationProperties vk) (hChF : ChainProperties vk) (hStabilityProperties : StabilityProperties vk) (hModel : ModelProperties vk) (hVar : VarietyProperties vk) (hIdealSheafProperties : IdealSheafProperties vk)
    (hIcl : IntegralClosureOfIdealProperties vk) (hGD : GoodnessDescendsFromGenericTranslate vk) (hGO : GoodLocusIsOpen vk) : GoodLocusInvariant vk := by
  intro K _ _ j F W V c hW hVW hne hVi
  have hWv := hModel.var hW
  have hGoodLocusW := hGO K j F W hW
  have hds := exists_logCoordinates_of_isGenericTranslate vk hB hChF hModel hVar hIdealSheafProperties hGD c hW hVW hne hVi
  have hgood : ∀ R ∈ V, (1 : K) ∈ pullback F.X F.π R → HasLogCoordinates (pullback F.X F.π) R := by
    intro R hR h1
    obtain ⟨hRX, h1'⟩ := (hWv.2.2.2.2.2 R).mp ⟨hVW.1 hR, h1⟩
    show Nonempty (LogCoordinates R (pullback F.X F.π R))
    rw [hIdealSheafProperties.pull_self F.var F.idl hRX]
    exact F.reg R hRX h1'
  have hG := exists_isStableIdeal_radical_eq_complementIdeal vk hStabilityProperties hModel hVar hIdealSheafProperties hIcl c (HasLogCoordinates (pullback F.X F.π)) hW hVW hne hVi hGoodLocusW.1 hgood
    (fun z hz p hp ξ hg hξ ⟨C⟩ => by
      by_cases h1 : (1 : K) ∈ pullback F.X F.π z
      · exact hgood z hz h1
      · obtain ⟨⟨C', -⟩, -⟩ := hds z hz h1 p hp ξ hg hξ C; exact ⟨C'⟩)
  have hS := exists_isStableIdeal_radical_eq_complementIdeal vk hStabilityProperties hModel hVar hIdealSheafProperties hIcl c (IsSemistableAt (pullback F.X F.π)) hW hVW hne hVi hGoodLocusW.2.2
    (fun R hR h1 => by obtain ⟨C⟩ := hgood R hR h1; exact ⟨C, isSemistable_of_one_mem C h1⟩)
    (fun z hz p hp ξ hg hξ ⟨C, hC⟩ => by
      by_cases h1 : (1 : K) ∈ pullback F.X F.π z
      · obtain ⟨C0⟩ := hgood z hz h1; exact ⟨C0, isSemistable_of_one_mem C0 h1⟩
      · obtain ⟨⟨C', h, hiff⟩, hm0⟩ := hds z hz h1 p hp ξ hg hξ C
        rcases hC with hC0 | ⟨ϖ, hϖ0, hϖ1, hQ⟩
        · exact absurd hC0 hm0
        · refine ⟨C', Or.inr ⟨ϖ, hϖ0, hϖ1, fun q => (hiff q).trans ((hQ _).trans ⟨fun H => ⟨H.1, fun i => ?_⟩,
            fun H => ⟨H.1, fun i => H.2 _⟩⟩)⟩⟩
          simpa using H.2 (Fin.cast h i))
  exact ⟨hG.1, hS.1, hS.2⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainLiftsToBlowup
