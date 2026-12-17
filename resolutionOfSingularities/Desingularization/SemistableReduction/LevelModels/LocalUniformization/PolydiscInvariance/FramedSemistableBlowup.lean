import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RadicalCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfBallInvariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExtensionFixing
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem exists_framedSemistableRing_blowup_of_gaussExtension (hB : SpecLocalizationProperties vk) (hPowerSeriesExtensionProperties : PowerSeriesExtensionProperties vk) (hSA : CoeffSpanProperties vk) (hK : CoeffPreservationProperties vk) (hWeightedBoundProperties : WeightedBoundProperties vk) (hRS : SemistableChartLogCoordinates vk) (hG : GaussExtensionProperties vk)
    (hToricRefinement : ToricRefinement vk) (hChartFromBlowup : ChartFromBlowup vk) (hKN : PreservesNormalizationLocalizations vk)
    (hlev : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀)
    {η : SeminormPoint vk K} {R A₀ : Subalgebra vk.integer K} (hA₀ : GlobalPrincipalization.IsAffineChart A₀) (hRA : IsLocalizationOf A₀ R) (hcen : η.HasCenter R)
    (hRpt : IsPoint R) (P : List (LocalPresentation vk K)) {p : K} (hp : p ∈ nonunitsIn R) (hp0 : p ≠ 0)
    (hkeeps : ∀ q ∈ P, MapsCoeffsInto q.τ R ∧ ScalesByUnit R q.τ p) (hηtop : η.R = ⊤)
    {s : ℕ} (c : Fin s → ℝ) (hc : ∀ b, 0 < c b ∧ c b < 1)
    {K' : Type u} [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (v : Fin s → K') (η' : SeminormPoint vk K')
    (hV : IsPurelyTranscendentalBy i v) (hGE : IsGaussExtension i v c η η')
    (C₁ : FramedSemistableRing η') (hC₁ch : C₁.IsChart) (hDen : C₁.HasMonomialDenominators (Algebra.adjoin vk.integer (i '' (A₀ : Set K) ∪ Set.range v)))
    (hSp : C₁.IsAdaptedMonomial (i p)) (hSv : ∀ b, C₁.IsAdaptedMonomial (v b))
    (hKext : ∀ q ∈ P, ∀ τ' : PowerSeriesHom vk K' (Fin q.N), IsExtensionFixing i v q.τ τ' → C₁.PreservesCoordinates τ')
    (hKtor : ∀ b (τ' : PowerSeriesHom vk K' Unit), IsVariableTorus i v b τ' → C₁.PreservesCoordinates τ')
    {I : Type} (αI : I → PowerSeriesHom vk K Unit) (ℓI : I → Fin s) (Q : I → Prop) (hαmv : ∀ a, IsDeformationMap (αI a))
    (hax : ∀ a (α' : PowerSeriesHom vk K' Unit), IsExtensionFixing i v (αI a) α' → C₁.PreservesCoordinates (rescaleBy (fun _ => v (ℓI a)) α') ∧
      (Q a → MovesVisibly C₁.R (Set.range C₁.x) (rescaleBy (fun _ => v (ℓI a)) α')))
    (R' : Subalgebra vk.integer K') (E : Set K') (hEfin : E.Finite) (hEv : Set.range v ⊆ E)
    (hE : ∀ e ∈ E, ∃ a ∈ monomials (principalIdeal p) R, ∃ b ∈ monomials (principalIdeal p) R, ∃ n : Fin s → ℤ, e = i a / i b * ∏ t, v t ^ n t)
    (hR'pt : IsPoint R') (hR'spec : R' ∈ spec (GlobalPrincipalization.normalization (Algebra.adjoin vk.integer (i '' (R : Set K) ∪ E))))
    (hR'cen : η'.HasCenter R') :
    ∃ (T : Set K') (j : K') (C : FramedSemistableRing η'), T.Finite ∧ T ⊆ R' ∧ j ∈ T ∧ j ≠ 0 ∧ (∃ n : ℕ, (i p * ∏ t, v t) ^ n ∈ T) ∧
      C.R ∈ spec (normalizedBlowupChart R' T j) ∧ (∀ m ∈ C.R, m ∈ monomials (principalIdeal (i p * ∏ t, v t)) C.R ↔ C.IsMonomial m) ∧
      (∀ q ∈ P, ∀ τ' : PowerSeriesHom vk K' (Fin q.N), IsExtensionFixing i v q.τ τ' → MapsCoeffsInto τ' (span R' T) ∧ C.PreservesCoordinates τ') ∧
      (∀ b (τ' : PowerSeriesHom vk K' Unit), IsVariableTorus i v b τ' → MapsCoeffsInto τ' (span R' T) ∧ C.PreservesCoordinates τ') ∧
      (∀ a (α' : PowerSeriesHom vk K' Unit), IsExtensionFixing i v (αI a) α' → C.PreservesCoordinates (rescaleBy (fun _ => v (ℓI a)) α') ∧
        (Q a → MovesVisibly C.R {m | C.IsMonomial m} (rescaleBy (fun _ => v (ℓI a)) α'))) ∧
      C.s = 0 := by
  classical
  have htop := hG.top hV hGE (fun a => (hc a).1)
  have hη'top : η'.R = ⊤ := htop.1.2 hηtop
  have hv0 : ∀ t, v t ≠ 0 := fun t => (htop.2 t).2.1
  have hres : ∀ f, η.v f = η'.v (i f) := hGE.1.2
  have hpR : p ∈ R := hp.1
  have hA₀frac : IsFractionSubalgebra A₀ := hA₀.2.1
  have hiC₁ : ∀ f ∈ R, i f ∈ C₁.R := map_mem_of_isLocalizationOf_of_hasCenter hRA i hcen hres C₁.cen
    (fun a ha => hDen.1 (Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)))
  have hMonE : ∀ e ∈ E, C₁.IsMonomial e := by
    intro e he
    obtain ⟨a, ha, b, hb, n, rfl⟩ := hE e he
    have h1 := isMonomial_map_of_mem_monomials hRS C₁ i hiC₁ hSp.1 hpR ha
    have h2 := isMonomial_map_of_mem_monomials hRS C₁ i hiC₁ hSp.1 hpR hb
    rw [div_eq_mul_inv]
    exact isMonomial_mul hRS C₁ (isMonomial_mul hRS C₁ h1 (isMonomial_inv hRS C₁ h2))
      (isMonomial_prod hRS C₁ _ _ fun t _ => isMonomial_zpow hRS C₁ (hSv t).1 _)
  obtain ⟨C₂, hC₂ch, hC₂S, -, hC₁₂, hMon12, hSees12, hDen12, hKept12⟩ :=
    hToricRefinement η' C₁ hEfin.toFinset hη'top hC₁ch (fun ψ hψ => hMonE ψ (hEfin.mem_toFinset.1 hψ))
  set B0 := Algebra.adjoin vk.integer (i '' (R : Set K) ∪ E) with hB0
  have hiB : ∀ f ∈ R, i f ∈ B0 := fun f hf => Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩)
  have hlocR' : IsLocalizationOf (GlobalPrincipalization.normalization B0) R' := (hB.spec_iff.1 hR'spec).2
  have hB0R' : B0 ≤ R' := le_trans (le_normalization B0) hlocR'.1
  have hEC₂ : ∀ e ∈ E, e ∈ C₂.R := fun e he =>
    (hC₂S e (hEfin.mem_toFinset.2 he)).2.1 (hR'cen.2 e (hB0R' (Algebra.subset_adjoin (Or.inr he)))).1
  have hB0C₂ : B0 ≤ C₂.R := by
    rw [hB0, Algebra.adjoin_le_iff]
    rintro _ (⟨f, hf, rfl⟩ | he)
    · exact hC₁₂ (hiC₁ f hf)
    · exact hEC₂ _ he
  have hR'C₂ : R' ≤ C₂.R :=
    le_of_hasCenter_of_isLocalizationOf hR'cen C₂.cen hlocR' (normalization_le_of_isNormal hB (hB.pt C₂.pt).2.1 hB0C₂)
  set A₁ := Algebra.adjoin vk.integer (i '' (A₀ : Set K) ∪ Set.range v) with hA₁
  have hA₁R' : A₁ ≤ R' := by
    rw [hA₁, Algebra.adjoin_le_iff]
    rintro _ (⟨f, hf, rfl⟩ | ⟨t, rfl⟩)
    · exact hB0R' (hiB f (hRA.1 hf))
    · exact hB0R' (Algebra.subset_adjoin (Or.inr (hEv ⟨t, rfl⟩)))
  have hDenR' : C₂.HasMonomialDenominators R' := ⟨hR'C₂, fun f hf => by
    obtain ⟨b, hb, hbm, hfb⟩ := (hDen12 _ hDen).2 f hf
    exact ⟨b, hA₁R' hb, hbm, hA₁R' hfb⟩⟩
  have hA₁frac : IsFractionSubalgebra A₁ := isFractionSubalgebra_adjoin_of_adjoin_eq_top (adjoin_image_union_eq_top_of_isPurelyTranscendentalBy hV hA₀frac (Set.range v) subset_rfl)
  set A₂ := Algebra.adjoin vk.integer (i '' (A₀ : Set K) ∪ E) with hA₂
  have hA₂fg : A₂.FG := fg_adjoin_image_union_finite i hA₀.1 hEfin
  have hA₂frac : IsFractionSubalgebra A₂ := isFractionSubalgebra_adjoin_of_adjoin_eq_top (adjoin_image_union_eq_top_of_isPurelyTranscendentalBy hV hA₀frac E hEv)
  have hA₂loc : IsLocalizationOf A₂ B0 := isLocalizationOf_adjoin_image_union i hRA E
  have keepsR' : ∀ {σ : Type} [Finite σ] (τ' : PowerSeriesHom vk K' σ), IsDeformationMap τ' →
      (∀ f ∈ R, HasCoeffsIn (B0 : Set K') (τ' (i f))) → (∀ a ∈ monomials (principalIdeal p) R, ScalesByUnit (B0 : Set K') τ' (i a)) →
      (∀ t, ScalesByUnit (B0 : Set K') τ' (v t)) → MapsCoeffsInto τ' (R' : Set K') := by
    intro σ _ τ' hmv h1 h2 h3
    exact hKN τ' A₂ B0 R' hmv hA₂fg hA₂frac hA₂loc (mapsCoeffsInto_adjoin_image_union_monomialRatios hK hSA i v hv0 hE τ' h1 h2 h3) hR'spec
  let τb : Fin s → PowerSeriesHom vk K' Unit := fun b => Classical.choose (exists_isVariableTorus hPowerSeriesExtensionProperties hV b)
  have hτb : ∀ b, IsVariableTorus i v b (τb b) := fun b => Classical.choose_spec (exists_isVariableTorus hPowerSeriesExtensionProperties hV b)
  have hτbmv : ∀ b, IsDeformationMap (τb b) := fun b => isDeformationMap_of_isVariableTorus hV (hτb b)
  have hlev' : ∃ K₀ : Subfield K', IsFieldOfDefinition vk K₀ := exists_isFieldOfDefinition_of_isPurelyTranscendentalBy hV hlev
  have hτbl : ∀ b, MapsFieldOfDefinitionToPowerSeries vk (τb b) := fun b => mapsFieldOfDefinitionToPowerSeries_of_isVariableTorus hlev hV (hτb b)
  let P' : List (LocalPresentation vk K') :=
    trivialPresentation vk hlev' :: (P.map (extendPresentation hG hV) ++ List.ofFn (fun b => oneVarPresentation (τb b) (hτbmv b) (hτbl b)))
  set p' := i p * ∏ t, v t with hp'
  have hp'0 : p' ≠ 0 := mul_ne_zero ((map_ne_zero i).2 hp0) (Finset.prod_ne_zero_iff.2 fun t _ => hv0 t)
  have hp'R' : p' ∈ R' := R'.mul_mem (hB0R' (hiB p hpR))
    (R'.prod_mem fun t _ => hB0R' (Algebra.subset_adjoin (Or.inr (hEv ⟨t, rfl⟩))))
  have hP' : ∀ q ∈ P', MapsCoeffsInto q.τ R' ∧ ScalesByUnit R' q.τ p' ∧ C₂.PreservesCoordinates q.τ := by
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨mapsCoeffsInto_const R', scalesByUnit_const R' p', preservesCoordinates_const C₂⟩
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.1 hq
      have hext := isExtensionFixing_extendPresentation hG hV q₀
      have hsc : ∀ a ∈ monomials (principalIdeal p) R, ScalesByUnit (B0 : Set K') (extendPresentation hG hV q₀).τ (i a) := fun a ha =>
        scalesByUnit_image_of_isExtensionFixing i B0 hiB hext (scalesByUnit_of_mem_monomials hK hRpt hpR hp0 q₀ (hkeeps q₀ hq₀) ha)
      refine ⟨keepsR' _ (extendPresentation hG hV q₀).id0 (hasCoeffsIn_of_isExtensionFixing i B0 hiB hext (hkeeps q₀ hq₀).1) hsc
        (scalesByUnit_var_of_isExtensionFixing B0 hext), ?_, hKept12 _ (extendPresentation hG hV q₀).id0 (hKext q₀ hq₀ _ hext)⟩
      exact scalesByUnit_mono hB0R' (scalesByUnit_mul (scalesByUnit_image_of_isExtensionFixing i B0 hiB hext (hkeeps q₀ hq₀).2)
        (scalesByUnit_prod _ _ fun t _ => scalesByUnit_var_of_isExtensionFixing B0 hext t))
    · obtain ⟨b, rfl⟩ := List.mem_ofFn.1 hq
      refine ⟨(mapsCoeffsInto_renameVars_iff _ _ _).2 (keepsR' _ (hτbmv b) (hasCoeffsIn_of_isVariableTorus i B0 hiB (hτb b))
        (fun a _ => scalesByUnit_image_of_isVariableTorus i B0 hiB (hτb b) a) (scalesByUnit_var_of_isVariableTorus B0 (hτb b))), ?_,
        preservesCoordinates_renameVars C₂ _ _ (hKept12 _ (hτbmv b) (hKtor b _ (hτb b)))⟩
      exact scalesByUnit_renameVars _ _ (scalesByUnit_mono hB0R' (scalesByUnit_mul (scalesByUnit_image_of_isVariableTorus i B0 hiB (hτb b) p)
        (scalesByUnit_prod _ _ fun t _ => scalesByUnit_var_of_isVariableTorus B0 (hτb b) t)))
  have hpu : IsUnitIn η'.R p' := by rw [hη'top]; exact isUnitIn_top hp'0
  have hfrac : ∀ f ∈ η'.R, ∃ b ∈ R', IsUnitIn η'.R b ∧ f * b ∈ R' := by
    intro f _
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA₁frac f
    exact ⟨b, hA₁R' hb, by rw [hη'top]; exact isUnitIn_top hb0, by rw [div_mul_cancel₀ a hb0]; exact hA₁R' ha⟩
  have hgauss : ∀ f ∈ R', η'.v f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η' ((trivialPresentation vk hlev').τ f) := fun f _ => by rw [trivialPresentation_expansion, gaussNorm_C]
  have hMp' : C₂.IsMonomial p' := hMon12 _ (isMonomial_mul hRS C₁ hSp.1 (isMonomial_prod hRS C₁ _ _ fun t _ => (hSv t).1))
  have hvp : η'.v (i p) < 1 := by rw [← hres]; exact ((hcen.2 p hpR).2.2 hp.2)
  have hpx : p' ∈ span C₂.R {g | ∃ c : k, vk c < 1 ∧ g = algebraMap k K' c} := by
    have hv : ∏ t, v t ∈ C₂.R := C₂.R.prod_mem fun t _ =>
      (hSees12 _ (hSv t)).2.1 (by rw [hGE.2.2.1 t]; exact (hc t).2.le)
    have h1 : i p ∈ Submodule.span C₂.R {g | ∃ c : k, vk c < 1 ∧ g = algebraMap k K' c} := (hSees12 _ hSp).2.2 hvp
    have h2 := Submodule.smul_mem _ (⟨∏ t, v t, hv⟩ : C₂.R) h1
    rw [hp', mul_comm]; exact h2
  obtain ⟨T, s', z, j, C', hTfin, hTR, hjT, hj0, hpT, hkT, hs', hz, hC'R, hC₂z, hgen, hC'kept, -, ⟨hr, hxr⟩, -, hmono, hC's⟩ :=
    hChartFromBlowup η' η' R' P' (trivialPresentation vk hlev') C₂ p' hR'pt hR'cen hpu hfrac (List.mem_cons_self) hP' hη'top hgauss hDenR' hp'R' hMp' hpx
      hC₂ch.2.2.2.2
  have hgen' : IsGenericTranslate (fun f : K' => (C f : MvPowerSeries (Fin 0) K')) z C₂.R := by
    have e : (⇑(trivialPresentation vk hlev').τ : K' → MvPowerSeries (Fin 0) K') = fun f => C f := funext (trivialPresentation_expansion hlev')
    rw [e] at hgen; exact hgen
  have hRR : C'.R = C₂.R := by rw [hC'R, eq_of_isGenericTranslate_C hB hgen']
  refine ⟨T, j, C', hTfin, hTR, hjT, hj0, hpT, by rw [hC'R, ← hs']; exact hz, ?_, ?_, ?_, ?_, hC's⟩
  · intro m hm; rw [hC'R] at hm ⊢; exact hmono m hm
  · intro q hq τ' hτ'
    have hq' : extendPresentation hG hV q ∈ P' := List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hq))
    have e := isExtensionFixing_unique hV hτ' (isExtensionFixing_extendPresentation hG hV q)
    rw [e]; exact ⟨hkT _ hq', hC'kept _ hq'⟩
  · intro b τ' hτ'
    have hq' : oneVarPresentation (τb b) (hτbmv b) (hτbl b) ∈ P' := List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨b, rfl⟩))
    have e := isVariableTorus_unique hV hτ' (hτb b)
    rw [e]
    exact ⟨(mapsCoeffsInto_renameVars_iff _ _ _).1 (hkT _ hq'), preservesCoordinates_of_renameVars C' _ _ (hC'kept _ hq')⟩
  · intro a α' hα'
    have hα'mv := isDeformationMap_of_isExtensionFixing hV (hαmv a) hα'
    obtain ⟨τs, hτsmv, hτs⟩ := hWeightedBoundProperties.exists_deformation_eq_rescale α' (fun _ => v (ℓI a)) hα'mv
    have e : (⇑τs : K' → MvPowerSeries Unit K') = rescaleBy (fun _ => v (ℓI a)) α' := funext hτs
    obtain ⟨hk1, hv1⟩ := hax a α' hα'
    rw [← e] at hk1 ⊢
    haveI : IsEmpty (Fin C'.s) := by rw [hC's]; infer_instance
    refine ⟨preservesCoordinates_of_ring_eq_of_isUnitIn_div hRR hr hxr hτsmv (hKept12 τs hτsmv hk1) (fun j => isEmptyElim j), fun hQ => ?_⟩
    have hv2 := hv1 hQ
    rw [← e] at hv2
    refine movesVisibly_mono (le_trans hC₁₂ (le_of_eq hRR.symm)) ?_ hv2
    rintro _ ⟨l, rfl⟩
    exact isMonomial_of_ring_eq_of_isUnitIn_div hRR hr hxr hC₂ch.2.2.2.2 (hMon12 _ (isMonomial_boundaryCoord C₁ l))

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfBallInvariant
