import Desingularization.SemistableReduction.PolydiscInvariance.RadicalCoefficients
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfInvariantBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations.ExtendedPresentation
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_blowup_logCoordinateSystem_of_isGaussExtension (hB : SubalgebraSpectrumProperties k) (hDeformationExtensionProperties : DeformationExtensionProperties k) (hSA : CoeffSpanProperties k) (hK : CoeffPreservationProperties k) (hWeightedBoundProperties : WeightedBoundProperties k) (hRS : RegularChartLogCoordCorrespondence k) (hG : GaussExtensionProperties k)
    (hToricRefinement : ToricRefinementExists k) (hChartFromInvariantBlowup : ChartComesFromInvariantBlowup k) (hKN : PreservesNormalizationLocalizations k)
    {η : Desingularization.LogRegularModels.SeminormPoint k K} {R A₀ : Subalgebra k K} (hA₀ : Desingularization.LogRegularModels.IsAffineChart A₀) (hRA : IsLocalizationOf A₀ R) (hcen : η.HasCenter R)
    (hRpt : IsPoint R) (P : List (LocalPresentation k K)) {p : K} (hp : p ∈ Desingularization.LogRegularModels.nonUnits R) (hp0 : p ≠ 0)
    (hkeeps : ∀ q ∈ P, PreservesCoeffs q.τ R ∧ MapsToUnitMultiple R q.τ p) (hηtop : η.R = ⊤)
    {s : ℕ} (c : Fin s → ℝ) (hc : ∀ b, 0 < c b ∧ c b < 1)
    {K' : Type u} [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (v : Fin s → K') (η' : Desingularization.LogRegularModels.SeminormPoint k K')
    (hV : IsPureTranscendentalExtension i v) (hGE : IsGaussExtension i v c η η')
    (C₁ : LogCoordinateSystem η') (hC₁ch : C₁.IsChart) (hDen : C₁.HasMonomialDenominators (Algebra.adjoin k (i '' (A₀ : Set K) ∪ Set.range v)))
    (hSp : C₁.IsAdaptedMonomial (i p)) (hSv : ∀ b, C₁.IsAdaptedMonomial (v b))
    (hKext : ∀ q ∈ P, ∀ τ' : SeriesAlgHom k K' (Fin q.N), ExtendsFixing i v q.τ τ' → C₁.PreservesChart τ')
    (hKtor : ∀ b (τ' : SeriesAlgHom k K' Unit), IsVariableTorus i v b τ' → C₁.PreservesChart τ')
    {I : Type} (αI : I → SeriesAlgHom k K Unit) (ℓI : I → Fin s) (Q : I → Prop) (hαmv : ∀ a, IsDeformation (αI a))
    (hax : ∀ a (α' : SeriesAlgHom k K' Unit), ExtendsFixing i v (αI a) α' → C₁.PreservesChart (rescaleSeries (fun _ => v (ℓI a)) α') ∧
      (Q a → MovesVisibly C₁.R (Set.range C₁.x) (rescaleSeries (fun _ => v (ℓI a)) α')))
    (R' : Subalgebra k K') (E : Set K') (hEfin : E.Finite) (hEv : Set.range v ⊆ E)
    (hE : ∀ e ∈ E, ∃ a ∈ Desingularization.LogRegularModels.monomials (principalIdeal p) R, ∃ b ∈ Desingularization.LogRegularModels.monomials (principalIdeal p) R, ∃ n : Fin s → ℤ, e = i a / i b * ∏ t, v t ^ n t)
    (hR'pt : IsPoint R') (hR'spec : R' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (Algebra.adjoin k (i '' (R : Set K) ∪ E))))
    (hR'cen : η'.HasCenter R') :
    ∃ (T : Set K') (j : K') (C : LogCoordinateSystem η'), T.Finite ∧ T ⊆ R' ∧ j ∈ T ∧ j ≠ 0 ∧ (∃ n : ℕ, (i p * ∏ t, v t) ^ n ∈ T) ∧
      C.R ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart R' T j) ∧ (∀ m ∈ C.R, m ∈ Desingularization.LogRegularModels.monomials (principalIdeal (i p * ∏ t, v t)) C.R ↔ C.IsMonomial m) ∧
      (∀ q ∈ P, ∀ τ' : SeriesAlgHom k K' (Fin q.N), ExtendsFixing i v q.τ τ' → PreservesCoeffs τ' (Desingularization.LogRegularModels.spanIn R' T) ∧ C.PreservesChart τ') ∧
      (∀ b (τ' : SeriesAlgHom k K' Unit), IsVariableTorus i v b τ' → PreservesCoeffs τ' (Desingularization.LogRegularModels.spanIn R' T) ∧ C.PreservesChart τ') ∧
      ∀ a (α' : SeriesAlgHom k K' Unit), ExtendsFixing i v (αI a) α' → C.PreservesChart (rescaleSeries (fun _ => v (ℓI a)) α') ∧
        (Q a → MovesVisibly C.R {m | C.IsMonomial m} (rescaleSeries (fun _ => v (ℓI a)) α')) := by
  classical
  have htop := hG.top hV hGE (fun a => (hc a).1)
  have hη'top : η'.R = ⊤ := htop.1.2 hηtop
  have hv0 : ∀ t, v t ≠ 0 := fun t => (htop.2 t).2.1
  have hres : ∀ f, η.v f = η'.v (i f) := hGE.1.2
  have hpR : p ∈ R := hp.1
  have hA₀frac : SpansFractionField A₀ := hA₀.2.1
  have hiC₁ : ∀ f ∈ R, i f ∈ C₁.R := map_mem_of_isLocalizationOf_hasCenter hRA i hcen hres C₁.cen
    (fun a ha => hDen.1 (Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)))
  have hMonE : ∀ e ∈ E, C₁.IsMonomial e := by
    intro e he
    obtain ⟨a, ha, b, hb, n, rfl⟩ := hE e he
    have h1 := isMonomial_map_of_mem_monomials hRS C₁ i hiC₁ hSp.1 hpR ha
    have h2 := isMonomial_map_of_mem_monomials hRS C₁ i hiC₁ hSp.1 hpR hb
    rw [div_eq_mul_inv]
    exact isMonomial_mul hRS C₁ (isMonomial_mul hRS C₁ h1 (isMonomial_inv hRS C₁ h2))
      (isMonomial_prod hRS C₁ _ _ fun t _ => isMonomial_zpow hRS C₁ (hSv t).1 _)
  obtain ⟨C₂, -, hC₂S, -, hC₁₂, hMon12, hSees12, hDen12, hKept12⟩ :=
    hToricRefinement η' C₁ hEfin.toFinset hη'top hC₁ch (fun ψ hψ => hMonE ψ (hEfin.mem_toFinset.1 hψ))
  set B0 := Algebra.adjoin k (i '' (R : Set K) ∪ E) with hB0
  have hiB : ∀ f ∈ R, i f ∈ B0 := fun f hf => Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩)
  have hlocR' : IsLocalizationOf (Desingularization.LogRegularModels.normalization B0) R' := (hB.spec_iff.1 hR'spec).2
  have hB0R' : B0 ≤ R' := le_trans (le_normalization B0) hlocR'.1
  have hEC₂ : ∀ e ∈ E, e ∈ C₂.R := fun e he =>
    (hC₂S e (hEfin.mem_toFinset.2 he)).2.1 (hR'cen.2 e (hB0R' (Algebra.subset_adjoin (Or.inr he)))).1
  have hB0C₂ : B0 ≤ C₂.R := by
    rw [hB0, Algebra.adjoin_le_iff]
    rintro _ (⟨f, hf, rfl⟩ | he)
    · exact hC₁₂ (hiC₁ f hf)
    · exact hEC₂ _ he
  have hR'C₂ : R' ≤ C₂.R :=
    le_of_hasCenter_of_isLocalizationOf hR'cen C₂.cen hlocR' (normalization_le hB (hB.pt C₂.pt).2.1 hB0C₂)
  set A₁ := Algebra.adjoin k (i '' (A₀ : Set K) ∪ Set.range v) with hA₁
  have hA₁R' : A₁ ≤ R' := by
    rw [hA₁, Algebra.adjoin_le_iff]
    rintro _ (⟨f, hf, rfl⟩ | ⟨t, rfl⟩)
    · exact hB0R' (hiB f (hRA.1 hf))
    · exact hB0R' (Algebra.subset_adjoin (Or.inr (hEv ⟨t, rfl⟩)))
  have hDenR' : C₂.HasMonomialDenominators R' := ⟨hR'C₂, fun f hf => by
    obtain ⟨b, hb, hbm, hfb⟩ := (hDen12 _ hDen).2 f hf
    exact ⟨b, hA₁R' hb, hbm, hA₁R' hfb⟩⟩
  have hA₁frac : SpansFractionField A₁ := spansFractionField_of_intermediateField_adjoin_eq_top (intermediateField_adjoin_image_union_eq_top hV hA₀frac (Set.range v) subset_rfl)
  set A₂ := Algebra.adjoin k (i '' (A₀ : Set K) ∪ E) with hA₂
  have hA₂fg : A₂.FG := fg_adjoin_image_union i hA₀.1 hEfin
  have hA₂frac : SpansFractionField A₂ := spansFractionField_of_intermediateField_adjoin_eq_top (intermediateField_adjoin_image_union_eq_top hV hA₀frac E hEv)
  have hA₂loc : IsLocalizationOf A₂ B0 := isLocalizationOf_adjoin_image_union i hRA E
  have keepsR' : ∀ {σ : Type} [Finite σ] (τ' : SeriesAlgHom k K' σ), IsDeformation τ' →
      (∀ f ∈ R, HasCoeffsIn (B0 : Set K') (τ' (i f))) → (∀ a ∈ Desingularization.LogRegularModels.monomials (principalIdeal p) R, MapsToUnitMultiple (B0 : Set K') τ' (i a)) →
      (∀ t, MapsToUnitMultiple (B0 : Set K') τ' (v t)) → PreservesCoeffs τ' (R' : Set K') := by
    intro σ _ τ' hmv h1 h2 h3
    exact hKN τ' A₂ B0 R' hmv hA₂fg hA₂frac hA₂loc (preservesCoeffs_adjoin_image_union hK hSA i v hv0 hE τ' h1 h2 h3) hR'spec
  let τb : Fin s → SeriesAlgHom k K' Unit := fun b => Classical.choose (exists_isVariableTorus hDeformationExtensionProperties hV b)
  have hτb : ∀ b, IsVariableTorus i v b (τb b) := fun b => Classical.choose_spec (exists_isVariableTorus hDeformationExtensionProperties hV b)
  have hτbmv : ∀ b, IsDeformation (τb b) := fun b => isDeformation_of_isVariableTorus hV (hτb b)
  let P' : List (LocalPresentation k K') := trivialPresentation k :: (P.map (extendPresentation hG hV) ++ List.ofFn (fun b => multiplicativePresentationOfDeformation (τb b) (hτbmv b)))
  set p' := i p * ∏ t, v t with hp'
  have hp'0 : p' ≠ 0 := mul_ne_zero ((map_ne_zero i).2 hp0) (Finset.prod_ne_zero_iff.2 fun t _ => hv0 t)
  have hp'R' : p' ∈ R' := R'.mul_mem (hB0R' (hiB p hpR))
    (R'.prod_mem fun t _ => hB0R' (Algebra.subset_adjoin (Or.inr (hEv ⟨t, rfl⟩))))
  have hP' : ∀ q ∈ P', PreservesCoeffs q.τ R' ∧ MapsToUnitMultiple R' q.τ p' ∧ C₂.PreservesChart q.τ := by
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨constSeriesAlgHom_preservesCoeffs R', constSeriesAlgHom_mapsToUnitMultiple R' p', constSeriesAlgHom_preservesChart C₂⟩
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.1 hq
      have hext := extendsFixing_extendPresentation hG hV q₀
      have hsc : ∀ a ∈ Desingularization.LogRegularModels.monomials (principalIdeal p) R, MapsToUnitMultiple (B0 : Set K') (extendPresentation hG hV q₀).τ (i a) := fun a ha =>
        mapsToUnitMultiple_map_of_extendsFixing i B0 hiB hext (mapsToUnitMultiple_of_mem_monomials_principalIdeal hK hRpt hpR hp0 q₀ (hkeeps q₀ hq₀) ha)
      refine ⟨keepsR' _ (extendPresentation hG hV q₀).id0 (hasCoeffsIn_map_of_extendsFixing i B0 hiB hext (hkeeps q₀ hq₀).1) hsc
        (mapsToUnitMultiple_var_of_extendsFixing B0 hext), ?_, hKept12 _ (extendPresentation hG hV q₀).id0 (hKext q₀ hq₀ _ hext)⟩
      exact mapsToUnitMultiple_mono hB0R' (mapsToUnitMultiple_mul (mapsToUnitMultiple_map_of_extendsFixing i B0 hiB hext (hkeeps q₀ hq₀).2)
        (mapsToUnitMultiple_prod _ _ fun t _ => mapsToUnitMultiple_var_of_extendsFixing B0 hext t))
    · obtain ⟨b, rfl⟩ := List.mem_ofFn.1 hq
      refine ⟨(preservesCoeffs_rename_iff _ _ _).2 (keepsR' _ (hτbmv b) (hasCoeffsIn_map_of_isVariableTorus i B0 hiB (hτb b))
        (fun a _ => mapsToUnitMultiple_map_of_isVariableTorus i B0 hiB (hτb b) a) (mapsToUnitMultiple_var_of_isVariableTorus B0 (hτb b))), ?_,
        preservesChart_rename C₂ _ _ (hKept12 _ (hτbmv b) (hKtor b _ (hτb b)))⟩
      exact mapsToUnitMultiple_rename _ _ (mapsToUnitMultiple_mono hB0R' (mapsToUnitMultiple_mul (mapsToUnitMultiple_map_of_isVariableTorus i B0 hiB (hτb b) p)
        (mapsToUnitMultiple_prod _ _ fun t _ => mapsToUnitMultiple_var_of_isVariableTorus B0 (hτb b) t)))
  have hpu : Desingularization.LogRegularModels.IsUnitIn η'.R p' := by rw [hη'top]; exact isUnitIn_top hp'0
  have hfrac : ∀ f ∈ η'.R, ∃ b ∈ R', Desingularization.LogRegularModels.IsUnitIn η'.R b ∧ f * b ∈ R' := by
    intro f _
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA₁frac f
    exact ⟨b, hA₁R' hb, by rw [hη'top]; exact isUnitIn_top hb0, by rw [div_mul_cancel₀ a hb0]; exact hA₁R' ha⟩
  have hgauss : ∀ f ∈ R', η'.v f = Desingularization.SemistableReduction.BallPresentations.gaussNorm η' ((trivialPresentation k).τ f) := fun f _ => by rw [trivialPresentation_expand, gaussNorm_C]
  have hMp' : C₂.IsMonomial p' := hMon12 _ (isMonomial_mul hRS C₁ hSp.1 (isMonomial_prod hRS C₁ _ _ fun t _ => (hSv t).1))
  have hvp : η'.v (i p) < 1 := by rw [← hres]; exact ((hcen.2 p hpR).2.2 hp.2)
  have hpx : p' / ∏ j, C₂.x j ∈ C₂.R := by
    rw [hp', mul_div_right_comm]
    refine C₂.R.mul_mem ((hSees12 _ hSp).2.2 hvp) (C₂.R.prod_mem fun t _ => ?_)
    exact (hSees12 _ (hSv t)).2.1 (by rw [hGE.2.2.1 t]; exact (hc t).2.le)
  obtain ⟨T, s', z, j, C', hTfin, hTR, hjT, hj0, hpT, hkT, hs', hz, hC'R, hC₂z, hgen, hC'kept, -, ⟨hr, hxr⟩, -, hmono⟩ :=
    hChartFromInvariantBlowup η' η' R' P' (trivialPresentation k) C₂ p' hR'pt hR'cen hpu hfrac (List.mem_cons_self) hP' hη'top hgauss hDenR' hp'R' hMp' hpx
  have hgen' : IsGenericTranslate (fun f : K' => (C f : MvPowerSeries (Fin 0) K')) z C₂.R := by
    have e : (⇑(trivialPresentation k).τ : K' → MvPowerSeries (Fin 0) K') = fun f => C f := funext trivialPresentation_expand
    rw [e] at hgen; exact hgen
  have hRR : C'.R = C₂.R := by rw [hC'R, eq_of_isGenericTranslate_C hB hgen']
  refine ⟨T, j, C', hTfin, hTR, hjT, hj0, hpT, by rw [hC'R, ← hs']; exact hz, ?_, ?_, ?_, ?_⟩
  · intro m hm; rw [hC'R] at hm ⊢; exact hmono m hm
  · intro q hq τ' hτ'
    have hq' : extendPresentation hG hV q ∈ P' := List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hq))
    have e := extendsFixing_unique hV hτ' (extendsFixing_extendPresentation hG hV q)
    rw [e]; exact ⟨hkT _ hq', hC'kept _ hq'⟩
  · intro b τ' hτ'
    have hq' : multiplicativePresentationOfDeformation (τb b) (hτbmv b) ∈ P' := List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨b, rfl⟩))
    have e := isVariableTorus_unique hV hτ' (hτb b)
    rw [e]
    exact ⟨(preservesCoeffs_rename_iff _ _ _).1 (hkT _ hq'), preservesChart_of_rename C' _ _ (hC'kept _ hq')⟩
  · intro a α' hα'
    have hα'mv := isDeformation_of_extendsFixing hV (hαmv a) hα'
    obtain ⟨τs, hτsmv, hτs⟩ := hWeightedBoundProperties.exists_deformation_eq_rescale α' (fun _ => v (ℓI a)) hα'mv
    have e : (⇑τs : K' → MvPowerSeries Unit K') = rescaleSeries (fun _ => v (ℓI a)) α' := funext hτs
    obtain ⟨hk1, hv1⟩ := hax a α' hα'
    rw [← e] at hk1 ⊢
    refine ⟨preservesChart_of_ring_eq_of_isUnitIn_div hRR hr hxr hτsmv (hKept12 τs hτsmv hk1), fun hQ => ?_⟩
    have hv2 := hv1 hQ
    rw [← e] at hv2
    refine movesVisibly_mono (le_trans hC₁₂ (le_of_eq hRR.symm)) ?_ hv2
    rintro _ ⟨l, rfl⟩
    exact isMonomial_of_ring_eq_of_isUnitIn_div hRR hr hxr (hMon12 _ (isMonomial_monomialCoord C₁ l))

end Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfInvariantBall
