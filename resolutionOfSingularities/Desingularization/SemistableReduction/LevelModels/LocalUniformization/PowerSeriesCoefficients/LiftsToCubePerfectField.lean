import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeTorusVariables
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ChainCubeLifting
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeFieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNormExpansionList
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LogTranslationScaling
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.PolytopeMonoid
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveLiftsToCube
universe u

theorem liftsToCube_of_perfectBaseField (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hSubm : LogSubmersiveOfUnitLogJacobian vk) (hA : CoeffSpanProperties vk) (hK : CoeffPreservationProperties vk)
    (hTermMemMonomialsAndNonUnitIff : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TermMemMonomialsAndNonUnitIff vk) (hB : SpecLocalizationProperties vk) (hNF : NormalizationFinite vk)
    (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) : LogSubmersiveLiftsToCube vk := by
  classical
  intro K K' _ _ _ _ i ι _ v N j j' Gr Gr' σ R R' π π' g tor q tor' q' hQ hpc hT hT' hInd hlev0 hR hgR hg0 hπ
    hR'sp hdom hπ' hgood hKt hKq hrad hLS
  obtain ⟨c, a, hdet⟩ := hLS
  obtain ⟨h, -⟩ := hT.2.2
  obtain ⟨h', -⟩ := hT'.2.2
  obtain ⟨hq, -⟩ := hInd.1
  obtain ⟨τ', hτ', hmv'⟩ := hA.word_hom [tor', q']
  have hle : R.map (i.restrictScalars vk.integer) ≤ R' := hdom.1
  have hgR' : i g ∈ R' := hle ⟨g, hgR, rfl⟩
  have hsub' : π' R' ⊆ R' := by
    erw [hπ']; exact span_subset R' (by simpa using hgR')
  have hsub : π R ⊆ R := by
    erw [hπ]; exact span_subset R (by simpa using hgR)
  have hig0 : i g ≠ 0 := fun h0 => hg0 ((map_eq_zero_iff i i.toRingHom.injective).mp h0)
  have hnz : ∃ f ∈ π' R', f ≠ 0 := ⟨i g, by erw [hπ']; exact Submodule.subset_span rfl, hig0⟩
  have hCR' : cubeChartOfGenerator i R g v N ≤ R' := (hB.spec_iff.mp hR'sp).2.1
  have hvR : ∀ b, v b ∈ R' := fun b =>
    hCR' (le_normalization _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨b, rfl⟩))))
  have hwR : ∀ b, i g ^ N b / v b ∈ R' := fun b =>
    hCR' (le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩)))
  have hv0 : ∀ b, v b ≠ 0 := fun b => hQ.2.1.ne_zero b
  have hvM : ∀ b, v b ∈ monomials π' R' := fun b =>
    mem_monomials_of_pow_mem_span hπ' hgR' (hvR b) (hv0 b) (N b)
      (mem_span_singleton.mpr ⟨_, hwR b, (div_mul_cancel₀ _ (hv0 b)).symm⟩)
  have h1M : (1 : K') ∈ monomials π' R' :=
    mem_monomials_of_pow_mem_span hπ' hgR' R'.one_mem one_ne_zero 1 (mem_span_singleton.mpr ⟨i g, hgR', by ring⟩)
  have heM : ∀ l, ∃ m ∈ monomials π' R', ∃ m' ∈ monomials π' R', i (c.e l : K) = m / m' := by
    intro l
    obtain ⟨c₀, hc₀, hq₀⟩ := LogSubmersiveTaylorSubstitution.exists_ne_zero_mem_polytopeMonoid (vk := vk) c.t (Pi.single l 1)
    obtain ⟨c₁, hc₁0, hc₁1, hq₁⟩ : ∃ c₁ : k, c₁ ≠ 0 ∧ vk c₁ ≤ 1 ∧ (c₁, (Pi.single l 1 : Fin c.r → ℤ)) ∈ polytopeMonoid vk c.t := by
      rcases le_total (vk c₀) 1 with h | h
      · exact ⟨c₀, hc₀, h, hq₀⟩
      · refine ⟨1, one_ne_zero, by simp, ?_⟩
        have := PolytopeMonoids.integral_mul_mem_polytopeMonoid hq₀ (c' := c₀⁻¹) (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)
        rwa [inv_mul_cancel₀ hc₀] at this
    have hq₂ : (c₁, (0 : Fin c.r → ℤ)) ∈ polytopeMonoid vk c.t := PolytopeMonoids.const_mem_polytopeMonoid hc₁1
    have hm := (hTermMemMonomialsAndNonUnitIff K π R hR hsub c _ hq₁ hc₁0).1
    have hm' := (hTermMemMonomialsAndNonUnitIff K π R hR hsub c _ hq₂ hc₁0).1
    refine ⟨_, map_mem_monomials i hπ hπ' hle hgR hm, _, map_mem_monomials i hπ hπ' hle hgR hm', ?_⟩
    have hc₁K : algebraMap k K c₁ ≠ 0 := (map_ne_zero _).2 hc₁0
    have hp : ((∏ j, c.e j ^ (Pi.single l (1 : ℤ) : Fin c.r → ℤ) j : Kˣ) : K) = (c.e l : K) := by
      rw [Fintype.prod_eq_single l fun j hj => by rw [Pi.single_eq_of_ne hj, zpow_zero], Pi.single_eq_same, zpow_one]
    rw [← map_div₀]
    congr 1
    simp only [monomialTerm, hp, Pi.zero_apply, zpow_zero, Finset.prod_const_one, Units.val_one, mul_one]
    rw [mul_div_cancel_left₀ _ hc₁K]
  have hyR : ∀ l, c.y l ∈ R := by
    intro l
    have : c.y l ∈ nonunitsIn R := by erw [c.maxl]; exact Submodule.subset_span (Or.inr ⟨l, rfl⟩)
    exact this.1
  have hWR : ∀ l, c.W l ∈ R := by
    intro l
    have hX : IsPrimitive vk (MvPolynomial.X l : MvPolynomial (Fin c.d) k) := by
      classical
      refine ⟨fun m => ?_, Finsupp.single l 1, by simp [MvPolynomial.coeff_X]⟩
      rw [MvPolynomial.coeff_X']; split_ifs <;> simp
    have := (c.res.1 (MvPolynomial.X l) hX).1
    simpa using this
  have hIsPt : IsPoint R' := isPoint_of_mem_spec_cubeChartOfGenerator hB hNF i v N hQ g hR hR'sp hdom
  have htr : Algebra.trdeg k K' = (Fintype.card ((Fin c.r ⊕ Fin c.c ⊕ Fin c.d) ⊕ ι) : Cardinal.{u}) := by
    erw [trdeg_eq_add_card_of_algebraicIndependent i v hQ.2.1 hQ.2.2, c.dim]
    simp only [Fintype.card_sum, Fintype.card_fin]
    push_cast; ring
  have hkeep : MapsCoeffsInto τ' R' := by
    have := hA.word_keeps [tor', q'] (S := (R' : Set K')) R'.zero_mem (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      exacts [hKt, hKq])
    intro f hf; erw [hτ']; exact this f hf
  have hradτ : ∀ f ∈ π' R', HasCoeffsIn (radical R' (π' R')) (τ' f) := by
    have hkr := hK.krad tor'.τ hKt hsub' (fun f hf => (hrad f hf).1)
    have h0r : (0 : K') ∈ radical R' (π' R') :=
      ⟨R'.zero_mem, 1, by erw [pow_one]; exact (Submodule.span R' _).zero_mem⟩
    intro f hf
    erw [hτ']
    have hw := hasCoeffsIn_expansionOfList_singleton q' _ h0r f (hrad f hf).2
    have key : ∀ d' : Fin tor'.N ⊕ (expansionOfList [q']).σ →₀ ℕ,
        coeff d' (composeExpansions tor'.τ (expansionOfList [q']).τ f) ∈ radical R' (π' R') := by
      intro d'
      erw [coeff_composeExpansions]
      exact hkr _ (hw _) _
    exact key
  let x : (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) ⊕ ι → K' :=
    Sum.elim (Sum.elim (fun l => i (c.e l : K)) (Sum.elim (fun l => i (c.y l)) (fun l => i (c.W l)))) v
  let ε : (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) ⊕ ι → Bool :=
    Sum.elim (Sum.elim (fun _ => true) (fun _ => false)) (fun _ => true)
  let a' : (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) ⊕ ι → (expansionOfList [tor', q']).σ :=
    Sum.elim (fun l => torusWordVarsMap σ h h' hq (a l)) (fun b => cubeTorusVar (M' := q'.N) σ h' b)
  have hx : ∀ r, if ε r then ∃ m ∈ monomials π' R', ∃ m' ∈ monomials π' R', x r = m / m' else x r ∈ R' := by
    rintro ((l | l | l) | b)
    · simpa [ε, x] using heM l
    · simpa [ε, x] using hle ⟨_, hyR l, rfl⟩
    · simpa [ε, x] using hle ⟨_, hWR l, rfl⟩
    · simp only [ε, x, Sum.elim_inr, if_true]
      exact ⟨v b, hvM b, 1, h1M, by erw [div_one]⟩
  have ha'1 : ∀ l, a' (Sum.inl l) = torusWordVarsMap σ h h' hq (a l) := fun _ => rfl
  have ha'2 : ∀ b, a' (Sum.inr b) = cubeTorusVar (M' := q'.N) σ h' b := fun _ => rfl
  have WL := coeff_single_expansionOfList_torus_cube i v Gr Gr' σ hpc hT hT' hInd h h' hq
  have W1 : ∀ (u : (expansionOfList [tor, q]).σ) (f : K),
      coeff (Finsupp.single (torusWordVarsMap σ h h' hq u : (expansionOfList [tor', q']).σ) 1) ((expansionOfList [tor', q']).τ (i f)) =
        i (coeff (Finsupp.single u 1) ((expansionOfList [tor, q]).τ f)) := WL.1
  have W2 : ∀ (b : ι) (f : K),
      coeff (Finsupp.single (cubeTorusVar (M' := q'.N) σ h' b : (expansionOfList [tor', q']).σ) 1) ((expansionOfList [tor', q']).τ (i f)) = 0 :=
    WL.2.1
  have W3 : ∀ (b : ι) (u : (expansionOfList [tor, q]).σ),
      coeff (Finsupp.single (torusWordVarsMap σ h h' hq u : (expansionOfList [tor', q']).σ) 1) ((expansionOfList [tor', q']).τ (v b)) = 0 :=
    WL.2.2.1
  have W4 : ∀ (b b' : ι),
      coeff (Finsupp.single (cubeTorusVar (M' := q'.N) σ h' b' : (expansionOfList [tor', q']).σ) 1) ((expansionOfList [tor', q']).τ (v b)) =
        if b = b' then v b else 0 := WL.2.2.2
  set M := (Matrix.of fun r l => coeff (Finsupp.single (a l) 1)
    (Sum.elim (fun r => C ((c.e r : K)⁻¹) * (expansionOfList [tor, q]).τ (c.e r))
      (Sum.elim (fun r => (expansionOfList [tor, q]).τ (c.y r)) (fun r => (expansionOfList [tor, q]).τ (c.W r))) r)) with hM
  have hmat : (Matrix.of fun r l => coeff (Finsupp.single (a' l) 1)
      (if ε r then C (x r)⁻¹ * τ' (x r) else τ' (x r))) = Matrix.fromBlocks (M.map (i.restrictScalars vk.integer)) 0 0 1 := by
    ext r l
    rcases r with (r | r | r) | b <;> rcases l with l | b'
    · simp [x, ε, ha'1, ha'2, M, hτ', W1, W2, W3, W4, MvPowerSeries.coeff_C_mul, Matrix.one_apply, map_inv₀, hv0] <;> exact W1 _ _
    · simp [x, ε, ha'1, ha'2, M, hτ', W1, W2, W3, W4, MvPowerSeries.coeff_C_mul, Matrix.one_apply, map_inv₀, hv0] <;> exact W2 _ _
    · simp [x, ε, ha'1, ha'2, M, hτ', W1, W2, W3, W4, MvPowerSeries.coeff_C_mul, Matrix.one_apply, map_inv₀, hv0] <;> exact W1 _ _
    · simp [x, ε, ha'1, ha'2, M, hτ', W1, W2, W3, W4, MvPowerSeries.coeff_C_mul, Matrix.one_apply, map_inv₀, hv0] <;> exact W2 _ _
    · simp [x, ε, ha'1, ha'2, M, hτ', W1, W2, W3, W4, MvPowerSeries.coeff_C_mul, Matrix.one_apply, map_inv₀, hv0] <;> exact W1 _ _
    · simp [x, ε, ha'1, ha'2, M, hτ', W1, W2, W3, W4, MvPowerSeries.coeff_C_mul, Matrix.one_apply, map_inv₀, hv0] <;> exact W2 _ _
    · simp [x, ε, ha'1, ha'2, M, hτ', W1, W2, W3, W4, MvPowerSeries.coeff_C_mul, Matrix.one_apply, map_inv₀, hv0] <;> exact W3 _ _
    · simp [x, ε, ha'1, ha'2, M, hτ', W1, W2, W3, W4, MvPowerSeries.coeff_C_mul, Matrix.one_apply, map_inv₀, hv0] <;>
      exact (congrArg (fun z => (v b)⁻¹ * z) (W4 b b')).trans (by split_ifs <;> simp [hv0 b])
  have hdetU : IsUnitIn R' (Matrix.of fun r l => coeff (Finsupp.single (a' l) 1)
      (if ε r then C (x r)⁻¹ * τ' (x r) else τ' (x r))).det := by
    erw [hmat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    have e : (M.map (i.restrictScalars vk.integer)).det = i M.det := by
      erw [← AlgHom.coe_toRingHom, RingHom.map_det]; rfl
    erw [e]
    exact isUnitIn_mono hle (isUnitIn_map i hdet)
  have hlevw : MapsFieldOfDefinitionToPowerSeries vk ⇑τ' := by
    obtain ⟨K₀, hK₀, htk, hqk⟩ := hlev0
    refine ⟨_, isFieldOfDefinition_cube (vk := vk) i ι v N hQ K₀ hK₀, fun f hf d => ?_⟩
    rw [hτ' f]
    exact GaussNorms.coeff_expansionOfList_mem_subfield _ [tor', q'] (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ChainLiftsToCube.coeff_mem_closure_of_isTorusPresentation hPowerSeriesExtension i v Gr Gr' σ hpc hT hT' K₀ htk
      · exact ChainLiftsToCube.coeff_mem_closure_of_extendsPresentationFixingVars i v hInd K₀ hqk) f hf d
  exact hSubm π' R' (expansionOfList [tor', q']) τ' x ε a' hIsPt hgood hsub' hnz hτ' hmv' hlevw hkeep hradτ htr hx hdetU

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
