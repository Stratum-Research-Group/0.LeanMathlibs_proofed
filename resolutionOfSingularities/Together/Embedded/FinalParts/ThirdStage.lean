import Mathlib
import Desingularization.Statements
import Desingularization.Theorems.Principalization
import Desingularization.Theorems.QuasiExcellentBases
import Desingularization.KummerCovers.MultiplicityBounds.RegularSystemOfParameters
import Together.Embedded.ELeaves
import Together.Embedded.FinalParts.Defs
import Together.Embedded.PLeaves.FirstBlowup

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace Together.Embedded

open Desingularization

theorem thirdStage_rsop_ne_zero {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {k : ℕ}
    {v : Fin k → R} (hv : IsRegularSystemOfParameters R k v) (j : Fin k) : v j ≠ 0 := by
  intro hj
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := j.pos; omega⟩
  have hspan : Ideal.span (Set.range (v ∘ j.succAbove)) = IsLocalRing.maximalIdeal R := by
    rw [← hv.1]
    refine le_antisymm (Ideal.span_mono (Set.range_comp_subset_range _ _)) ?_
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rcases Fin.eq_self_or_eq_succAbove j i with h | ⟨i', rfl⟩
    · subst h
      rw [hj]
      exact Ideal.zero_mem _
    · exact Ideal.subset_span ⟨i', rfl⟩
  have h1 := ringKrullDim_le_spanFinrank_maximalIdeal R
  rw [← hv.2, ← hspan] at h1
  have h2 : (Ideal.span (Set.range (v ∘ j.succAbove))).spanFinrank ≤ n := by
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans ?_
    rw [← Set.image_univ]
    refine (Set.ncard_image_le Set.finite_univ).trans ?_
    simp [Set.ncard_univ]
  have h3 : n + 1 ≤ (Ideal.span (Set.range (v ∘ j.succAbove))).spanFinrank := by
    exact_mod_cast h1
  omega

theorem thirdStage_interior_eq_empty_of_snc {Y : Scheme.{u}} (E : Closeds Y)
    (hE : IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal E)) : interior (E : Set Y) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun y hy => ?_
  obtain ⟨hreg, U, hyU, n, f, J, hrsop, hEU⟩ := hE y
  obtain ⟨g, hgle, hyg⟩ := U.2.exists_basicOpen_le
    (V := ⟨interior (E : Set Y), isOpen_interior⟩) ⟨y, hy⟩ hyU
  have hmem : ∏ i ∈ J, f i ∈ (Scheme.IdealSheafData.vanishingIdeal E).ideal U := by
    rw [hEU]
    exact Ideal.mem_span_singleton_self _
  have hbot : Y.basicOpen (g * ∏ i ∈ J, f i) = ⊥ := by
    refine le_bot_iff.mp fun z hz => ?_
    rw [Scheme.basicOpen_mul] at hz
    have hzU : z ∈ U.1 := Y.basicOpen_le g hz.1
    have hzE : z ∈ (Scheme.IdealSheafData.vanishingIdeal E).support := by
      rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_vanishingIdeal]
      exact interior_subset (hgle hz.1)
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem hzU, Scheme.mem_zeroLocus_iff] at hzE
    exact hzE _ hmem hz.2
  obtain ⟨m, hm⟩ := (Scheme.isNilpotent_iff_basicOpen_eq_bot_of_isCompact U.2.isCompact _).mpr hbot
  have := hreg
  have : IsDomain (Y.presheaf.stalk y) :=
    Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.isDomain_of_isRegularLocalRing _
  have hg : IsUnit ((Y.presheaf.germ U.1 y hyU).hom g) := (Y.mem_basicOpen g y hyU).mp hyg
  have h0 : (Y.presheaf.germ U.1 y hyU).hom (g * ∏ i ∈ J, f i) = 0 := by
    have := congrArg (Y.presheaf.germ U.1 y hyU).hom hm
    rw [map_pow, map_zero] at this
    exact pow_eq_zero_iff'.mp this |>.1
  rw [map_mul, hg.mul_right_eq_zero, map_prod] at h0
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h0
  exact thirdStage_rsop_ne_zero hrsop i hi

theorem thirdStageCallHypotheses_of (hFT : FiniteTypeQuasiExcellentTheorem.{u})
    (hG : ResidueFieldFiniteGenerationTheorem.{u}) (hFF : FFiniteFiniteGenerationTheorem.{u}) :
    ThirdStageCallHypotheses.{u} := by
  intro _ _ hCh hP M E X Z hset M₁ M₂ M₃ a₁ p₁ a₂ p₂ a₃ p₃ hT
  obtain ⟨⟨hN, hQE, hFx⟩, hReg, hEsnc, -, -, -⟩ := hset
  obtain ⟨h₁, h₂, h₃, hs₁, hs₂, hs₃, hiso, hcart, -⟩ := hT

  have : IsProper p₁ := hP M M₁ p₁ a₁ h₁
  have : IsLocallyNoetherian M₁ := LocallyOfFiniteType.isLocallyNoetherian p₁
  have : CompactSpace M₁ := QuasiCompact.compactSpace_of_compactSpace p₁
  have : IsNoetherian M₁ := {}
  have : IsProper p₂ := hP M₁ M₂ p₂ a₂ h₂
  have : IsLocallyNoetherian M₂ := LocallyOfFiniteType.isLocallyNoetherian p₂
  have : CompactSpace M₂ := QuasiCompact.compactSpace_of_compactSpace p₂
  have : IsNoetherian M₂ := {}
  have : IsProper p₃ := hP M₂ M₃ p₃ a₃ h₃
  have : IsLocallyNoetherian M₃ := LocallyOfFiniteType.isLocallyNoetherian p₃
  have : CompactSpace M₃ := QuasiCompact.compactSpace_of_compactSpace p₃
  have hN₃ : IsNoetherian M₃ := {}

  have : ∀ x : M, _root_.IsReduced (M.presheaf.stalk x) := fun x => by
    have := hReg x
    have : IsDomain (M.presheaf.stalk x) :=
      Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.isDomain_of_isRegularLocalRing _
    infer_instance
  have : IsReduced M := isReduced_of_isReduced_stalk M
  have : IsReduced M₁ := isReduced_of_hasAffineBlowupCharts (hCh M M₁ p₁ a₁ h₁)
  have : IsReduced M₂ := isReduced_of_hasAffineBlowupCharts (hCh M₁ M₂ p₂ a₂ h₂)
  have hR₃ : IsReduced M₃ := isReduced_of_hasAffineBlowupCharts (hCh M₂ M₃ p₃ a₃ h₃)

  have hQE₃ : IsQuasiExcellent M₃ := by
    refine isQuasiExcellent_of_lft_of_ring (p₃ ≫ p₂ ≫ p₁) hQE fun U hU C _ _ _ => hFT _ C hU ?_
    have : IsOpenImmersion U.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec U.2
    have : LocallyOfFiniteType U.2.fromSpec := locallyOfFiniteType_of_isOpenImmersion U.2.fromSpec
    exact hasFFiniteResidueFields_of_spec _ fun x => hasFFiniteResidueFieldAt_of_lft hG hFF U.2.fromSpec hFx x

  have hregOff : ∀ x : M₃, (p₃ ≫ p₂ ≫ p₁).base x ∉ (Z : Set M) →
      IsRegularLocalRing (M₃.presheaf.stalk x) := by
    intro x hx
    have e : (p₃ ≫ p₂ ≫ p₁).base x = p₁.base (p₂.base (p₃.base x)) := by simp
    have hx₃ : p₃.base x ∉ (a₃.support : Set M₂) := fun h => hx (by
      have := hs₃ h
      simpa using this)
    have hx₂ : p₂.base (p₃.base x) ∉ (a₂.support : Set M₁) := fun h => hx (by
      rw [e]
      exact hs₂ h)
    have hx₁ : p₁.base (p₂.base (p₃.base x)) ∉ (a₁.support : Set M) := fun h => hx (by
      rw [e]
      exact hs₁ h)
    rw [isRegularLocalRing_stalk_iff_of_isBlowup_of_notMem h₃ x hx₃,
      isRegularLocalRing_stalk_iff_of_isBlowup_of_notMem h₂ _ hx₂,
      isRegularLocalRing_stalk_iff_of_isBlowup_of_notMem h₁ _ hx₁]
    exact hReg _

  have hZint : interior ((p₃ ≫ p₂ ≫ p₁).base ⁻¹' (Z : Set M)) = ∅ := by
    have := interior_support_eq_empty_of_isEffectiveCartier' hcart
    rwa [Scheme.IdealSheafData.support_comap, Closeds.coe_preimage,
      Scheme.IdealSheafData.coe_support_vanishingIdeal] at this
  have hEint : interior (E : Set M) = ∅ := thirdStage_interior_eq_empty_of_snc E hEsnc
  refine ⟨hN₃, hQE₃, hR₃, ?_, ?_, fun x _ => hasFFiniteResidueFieldAt_of_lft hG hFF (p₃ ≫ p₂ ≫ p₁) hFx x⟩
  · intro x hx
    by_contra hxB
    exact hx (hregOff x fun hz => hxB (Or.inl hz))
  ·
    set π := p₃ ≫ p₂ ≫ p₁ with hπ
    set V : M.Opens := complOpens Z
    have hopen : IsOpenMap ((π ⁻¹ᵁ V).ι ≫ π).base := by
      rw [← morphismRestrict_ι]
      exact ((π ∣_ V) ≫ V.ι).isOpenEmbedding.isOpenMap
    set B := interior (preimageCloseds π (Z ⊔ E) : Set M₃)
    have hBZ : B ⊆ π.base ⁻¹' (Z : Set M) := by
      intro z hz
      by_contra hzZ
      let O : Set (π ⁻¹ᵁ V) := (π ⁻¹ᵁ V).ι.base ⁻¹' B
      have hO : IsOpen O := isOpen_interior.preimage (π ⁻¹ᵁ V).ι.base.hom.continuous
      have himg : ((π ⁻¹ᵁ V).ι ≫ π).base '' O ⊆ (E : Set M) := by
        rintro _ ⟨w, hw, rfl⟩
        have hwB : π.base ((π ⁻¹ᵁ V).ι.base w) ∈ ((Z ⊔ E : Closeds M) : Set M) :=
          interior_subset (s := (preimageCloseds π (Z ⊔ E) : Set M₃)) hw
        have hwV : π.base ((π ⁻¹ᵁ V).ι.base w) ∉ (Z : Set M) := w.2
        rw [Closeds.coe_sup] at hwB
        simpa using hwB.resolve_left hwV
      have := interior_maximal himg (hopen O hO)
      rw [hEint] at this
      exact this ⟨⟨z, hzZ⟩, hz, rfl⟩
    exact Set.eq_empty_of_subset_empty (hZint ▸ interior_maximal hBZ isOpen_interior)

end Together.Embedded
