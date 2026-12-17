import Foliation.Curves.Local.Uniformization.DescentStandingDataExists
import Foliation.Curves.Local.Derivations.EmbeddingIntoCompletedAlgClosure
import Foliation.Curves.Local.Derivations.NegLogNormAddValuation

open scoped NNReal

universe u

namespace Foliation.Curves.Local.Uniformization

open Derivations Uniformization IsLocalRing

section B

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem chartGaloisRing_isDominatedBy {K₀ : Type u} [Field K₀] [Algebra k K₀] {ι : K₀ →ₐ[k] Ω}
    {D₀ : Derivation k K₀ K₀} {ν₀ : AddValuation K₀ (WithTop ℝ)} {c : TowerChart F T} {G : Finset Ω}
    {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)} {γ : ℝ} {Φ₀ : Finset K₀} (h5 : DescentStandingData ι D₀ ν₀ c G D γ Φ₀)
    (ν' : AddValuation (chartGaloisField c) (WithTop ℝ))
    (hν' : ∀ z : chartGaloisField c, z ≠ 0 → ν' z = ((addValReal (z : Ω) : ℝ) : WithTop ℝ)) :
    Statement.RankOne.IsDominatedBy ν' (chartGaloisRing c : Set (chartGaloisField c)) := by
  obtain ⟨-, hH, -⟩ := (h5.chartRingsRegularHenselisation T h5.descentConditions.isTower c h5.descentConditions.isChart).2 T.numBlocks le_rfl
  obtain ⟨hle1, hinv⟩ := hH.1
  intro x hx
  have hxR : (x : Ω) ∈ c.stageRing T.numBlocks := hx
  by_cases hx0 : x = 0
  · subst hx0
    rw [AddValuation.map_zero]
    exact ⟨le_top, iff_of_true (WithTop.coe_lt_top 0) (Or.inl rfl)⟩
  have hx0' : (x : Ω) ≠ 0 := fun h => hx0 (Subtype.ext h)
  have hn := hle1 _ hxR
  have hpos : 0 < ‖(x : Ω)‖ := norm_pos_iff.2 hx0'
  rw [hν' x hx0]
  refine ⟨by exact_mod_cast neg_nonneg.2 (Real.log_nonpos hpos.le hn), ?_⟩
  unfold Statement.RankOne.IsNonunitIn
  rcases hn.lt_or_eq with hlt | heq
  · refine iff_of_true (by exact_mod_cast neg_pos.2 (Real.log_neg hpos hlt)) (Or.inr fun hi => ?_)
    have hiR : ((x⁻¹ : chartGaloisField c) : Ω) ∈ c.stageRing T.numBlocks := hi
    have h1 := hle1 _ hiR
    rw [IntermediateField.coe_inv, norm_inv] at h1
    exact absurd (one_lt_inv₀ hpos |>.2 hlt) (not_lt.2 h1)
  · refine iff_of_false (by rw [addValReal, heq, Real.log_one, neg_zero]; exact lt_irrefl _) ?_
    rintro (h | h)
    · exact hx0 h
    · apply h
      show ((x⁻¹ : chartGaloisField c) : Ω) ∈ c.stageRing T.numBlocks
      rw [IntermediateField.coe_inv]
      exact hinv _ hxR heq

end B

section B2

variable {k Ω : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem localUniformizationAfterFiniteGaloisExtension_of_descentStandingData (h2 : ForallChartEssEtaleInterHypotheses.{u}) (h23 : ForallChartGaloisRingRegularFlat.{u})
    (h2p : ForallChartGaloisRingParamsGenerate.{u}) (hder : ForallDerivationMapsToChartGaloisField.{u}) (h5i : ForallGoodDerivationOnChartGaloisRing.{u})
    (h5v : ForallChartParamValuesIndependent.{u}) (h6 : ForallInertiaActsByRootsOfUnity.{u}) (h4 : ForallGaloisStableNormalModel.{u})
    {K₀ : Type u} [Field K₀] [Algebra k K₀] {ι : K₀ →ₐ[k] Ω}
    {D₀ : Derivation k K₀ K₀} {ν₀ : AddValuation K₀ (WithTop ℝ)} {c : TowerChart F T} {G : Finset Ω}
    {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)} {γ : ℝ} {Φ₀ : Finset K₀} (h5 : DescentStandingData ι D₀ ν₀ c G D γ Φ₀)
    {mX : ℕ} (yX : Fin (mX + 1) → K₀) (hX : Statement.RankOne.IsProjectiveModel k yX)
    (hXG : ∃ i, yX i ≠ 0 ∧ ∀ j, ι (yX j / yX i) ∈ G) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K₀ L) (_ : Algebra k L) (_ : IsScalarTower k K₀ L),
      FiniteDimensional K₀ L ∧ IsGalois K₀ L ∧
      ∃ (ν' : AddValuation L (WithTop ℝ)) (D' : Derivation k L L) (mW : ℕ)
        (yW : Fin (mW + 1) → L),
        (∀ a : K₀, ν' (algebraMap K₀ L a) = ν₀ a) ∧
        (∀ a : K₀, D' (algebraMap K₀ L a) = algebraMap K₀ L (D₀ a)) ∧
        Statement.RankOne.IsProjectiveModel k yW ∧ Statement.RankOne.IsNormalModel k yW ∧
        Statement.RankOne.IsGaloisStableModel k K₀ yW ∧ Statement.RankOne.ModelDominates k yW yX ∧
        (∃ S : Subalgebra k L, Statement.RankOne.IsLocalRingOfModel k yW S ∧
          Statement.RankOne.IsDominatedBy ν' (S : Set L)) ∧
        ∀ S : Subalgebra k L, Statement.RankOne.IsLocalRingOfModel k yW S →
          Statement.RankOne.IsDominatedBy ν' (S : Set L) →
          Statement.RankOne.IsUniformizingLocalRing k K₀ L ν₀ ν' D' Φ₀ S := by
  classical
  obtain ⟨hfin, hgal, -⟩ := finiteDimensional_isGalois_chartGaloisField h5.isStandardFramedSetup h5.valueGroupAndRankBounds h5.descentConditions
  have hc2 := h2 ι D₀ ν₀ c G D γ Φ₀ h5
  have hL := h23 ι D₀ ν₀ c G D γ Φ₀ h5 hc2
  obtain ⟨D', hD'⟩ := hder ι D₀ ν₀ c G D γ Φ₀ h5
  obtain ⟨uS, -, hmax, hdim⟩ := h2p ι D₀ ν₀ c G D γ Φ₀ h5 hL
  obtain ⟨⟨h, hh, V, hV, hΛ, hgood⟩, hΦ⟩ := h5i ι D₀ ν₀ c G D γ Φ₀ h5 hL D' hD'
  obtain ⟨a, ha, hlin, hspan⟩ := h5v ι D₀ ν₀ c G D γ Φ₀ h5
  obtain ⟨h6a, h6b⟩ := h6 ι D₀ ν₀ c G D γ Φ₀ h5 hL
  obtain ⟨mW, yW, hP, hN, hGS, hDom, hloc, huniq⟩ :=
    h4 ι D₀ ν₀ c G D γ Φ₀ h5 hc2 hL mX yX hX hXG
  obtain ⟨v, hv⟩ := negLogNormIsAddValuation.{u} Ω
  let alg := chartGaloisFieldAlgebra ι h5.embedding_mem c
  let ν' : AddValuation (chartGaloisField c) (WithTop ℝ) := v.comap ((chartGaloisField c).val : chartGaloisField c →+* Ω)
  have hν' : ∀ z : chartGaloisField c, z ≠ 0 → ν' z = ((addValReal (z : Ω) : ℝ) : WithTop ℝ) := fun z hz =>
    (hv (z : Ω)).2 (fun h => hz (Subtype.ext h))

  have hbij : Function.Bijective (ringHomOfMemBase ι h5.embedding_mem) := by
    refine ⟨fun a b hab => ι.toRingHom.injective (congrArg Subtype.val hab), fun z => ?_⟩
    obtain ⟨a, ha⟩ := h5.embedding_surj z z.2
    exact ⟨a, Subtype.ext ha⟩
  let e : K ≃+* K₀ := (RingEquiv.ofBijective (ringHomOfMemBase ι h5.embedding_mem) hbij).symm
  have he : (algebraMap K₀ (chartGaloisField c)).comp (e : K →+* K₀) =
      ((RingEquiv.refl (chartGaloisField c)) : chartGaloisField c →+* chartGaloisField c).comp (algebraMap K (chartGaloisField c)) := by
    ext x
    show ((algebraMap K (chartGaloisField c) (ringHomOfMemBase ι h5.embedding_mem (e x)) : chartGaloisField c) : Ω) = ((algebraMap K (chartGaloisField c) x : chartGaloisField c) : Ω)
    rw [show ringHomOfMemBase ι h5.embedding_mem (e x) = x from (RingEquiv.ofBijective (ringHomOfMemBase ι h5.embedding_mem) hbij).apply_symm_apply x]
  have htow : IsScalarTower k K₀ (chartGaloisField c) := IsScalarTower.of_algebraMap_eq fun x => by
    apply Subtype.ext
    show ((algebraMap k (chartGaloisField c) x : chartGaloisField c) : Ω) = ι (algebraMap k K₀ x)
    rw [ι.commutes]
    rfl
  refine ⟨chartGaloisField c, inferInstance, alg, inferInstance, htow,
    Module.Finite.of_equiv_equiv e (RingEquiv.refl _) he, IsGalois.of_equiv_equiv he,
    ν', D', mW, yW, fun a => ?_, fun a => ?_, hP, hN, hGS, hDom,
    ⟨chartGaloisRing c, hloc, chartGaloisRing_isDominatedBy h5 ν' hν'⟩, fun S hS hSd => ?_⟩
  · by_cases ha0 : a = 0
    · subst ha0; rw [map_zero, AddValuation.map_zero, AddValuation.map_zero]
    · have hne : algebraMap K₀ (chartGaloisField c) a ≠ 0 := (map_ne_zero _).2 ha0
      rw [hν' _ hne, h5.valuation_eq a ha0]
      rfl
  · apply Subtype.ext
    rw [hD']
    exact h5.derivation_comp_embedding a
  · obtain rfl := huniq ν' hν' S hS hSd
    refine ⟨hL.1, F.valueRank, Fintype.card T.Index, chartParamInRing c, uS ∘ (Fintype.equivFin T.Index).symm, ?_, hdim.symm,
      ⟨a, fun i => ?_, hlin, fun f hf => ?_⟩, h6a, h6b, ⟨h, hh, V, hV, hΛ, hgood⟩, hΦ⟩
    · rw [hmax, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
    · rw [hν' _ (fun h0 => (ha i).1 (congrArg Subtype.val h0))]
      exact congrArg _ (ha i).2
    · obtain ⟨q, hq⟩ := hspan f hf
      exact ⟨q, by rw [h5.valuation_eq f hf, hq]⟩

end B2

theorem localUniformizationAfterFiniteGaloisExtension_of_inputs (hC1 : ForallStandardSetupChartInputs.{u}) (hC4 : ForallScaledGoodChartExists.{u})
    (h2 : ForallChartEssEtaleInterHypotheses.{u}) (h23 : ForallChartGaloisRingRegularFlat.{u}) (h2p : ForallChartGaloisRingParamsGenerate.{u})
    (hder : ForallDerivationMapsToChartGaloisField.{u}) (h5 : ForallGoodDerivationOnChartGaloisRing.{u}) (h5v : ForallChartParamValuesIndependent.{u})
    (h6 : ForallInertiaActsByRootsOfUnity.{u}) (h4 : ForallGaloisStableNormalModel.{u}) :
    Statement.RankOne.LocalUniformizationAfterFiniteGaloisExtension.{u} := by
  intro k K₀ _ _ _ _ D₀ hD₀ ν₀ htriv hnt mX yX hX Φ₀ hΦ
  obtain ⟨Ω, _, _, _, ι, F, hstd, hν, D, hD⟩ :=
    existsUltrametricEmbeddingSetup k K₀ D₀ hD₀ ν₀ htriv hnt mX yX hX
  have hmem : ∀ a, ι a ∈ ι.fieldRange := fun a => ⟨a, rfl⟩
  have hsurj : ∀ z ∈ ι.fieldRange, ∃ a, ι a = z := fun z hz => hz
  have hν' : ∀ a, a ≠ 0 → ν₀ a = ((addValReal (ι a) : ℝ) : WithTop ℝ) := fun a ha => hν a ha
  obtain ⟨T, c, G, γ, h5s, hXG⟩ :=
    exists_descentStandingData hC1 hC4 hstd ι hmem hsurj D₀ hD₀ ν₀ hν' D hD yX hX Φ₀ hΦ
  exact localUniformizationAfterFiniteGaloisExtension_of_descentStandingData h2 h23 h2p hder h5 h5v h6 h4 h5s yX hX hXG

end Foliation.Curves.Local.Uniformization
