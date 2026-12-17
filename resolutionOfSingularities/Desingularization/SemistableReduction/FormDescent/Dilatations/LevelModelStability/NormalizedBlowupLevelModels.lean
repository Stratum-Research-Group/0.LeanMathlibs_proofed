import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.IdealNorm
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.CoefficientPreservation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.UnitScalingRadical
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.StandingHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.LogBlowupsAndGaussPoints
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.FormValuationHypotheses
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LevelModelStrictStability
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.FormDescent.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.GroundResidueMap
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.JacobianParametersOverIntegers
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.LevelPropertiesAtEveryLevel
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.LevelIdeals.AttainedMaximum

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem normalizedBlowupIsLevelModelEverywhere_of_blowup (hO : GroundValuationHypotheses g) (hs : ExistsFormModelOfDefinedOverForm.{u}) (hL : ∀ {K : Type u} [Field K] [Algebra g.Eb K] (M : FunctionFieldForm g K), FormValuationHypotheses M) (hI : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties L.valuation)
    (hCG : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ExtendByClosureProperties L.valuation) (hBC : BlowupAtEveryLevel g) (hM : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties g.vE) : NormalizedBlowupIsLevelModelEverywhere g := by
  intro A L 𝔰 hok hm V' 𝔍 hV hJ hp hst
  have hl := hL L
  have hId := hI L.toDiscreteSubfieldOver
  have hW : IsSeparatedVariety (L.formSpace A.variety) := hok.var
  have hop : ∀ {X : ModelSpace L.valuation L.FormField}, IsSeparatedVariety X → IsOpenSubspace X X := fun hX => ⟨subset_rfl, fun R hR => hl.var.pt hX hR⟩
  have hN1 := hl.normalized_blowup_charts.var hW hm.idl
  have hNv : IsSeparatedVariety (levelModel A L 𝔰) := hN1.1
  have hP : IsCoherentIdealSheaf (levelModel A L 𝔰) (pullback (L.formSpace A.variety) 𝔰) := (hId.pull_idl hW (hop hNv) hN1.2.1.1 hm.idl).1
  have hIc : IsCoherentIdealSheaf (levelModel A L 𝔰) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V' 𝔍) ∧ ∀ S ∈ V', Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V' 𝔍 S = 𝔍 S := by
    rcases V'.eq_empty_or_nonempty with h0 | hne
    · subst h0
      have e : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom (∅ : ModelSpace L.valuation L.FormField) 𝔍 = Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.oneIdeal := by
        funext R
        ext f
        simp [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.oneIdeal]
      exact ⟨e ▸ (hId.ops hP hP).2.2.2.2, fun S hS => hS.elim⟩
    · have hV'v : IsSeparatedVariety V' := hl.var.openVar _ V' (levelModel A L 𝔰) hNv hV hne
      have h := hCG L.toDiscreteSubfieldOver hNv hV'v hJ
      exact ⟨h.1, h.2.1⟩
  obtain ⟨d, hbc⟩ := hBC L hW hm.idl hIc.1
  obtain ⟨hpull, hnbl⟩ := hbc d le_rfl
  have hPd : IsCoherentIdealSheaf (levelModel A L 𝔰) (idealPow (pullback (L.formSpace A.variety) 𝔰) d) := (hId.ops hP hP).2.2.1 d
  have hJi : IsCoherentIdealSheaf (levelModel A L 𝔰) (idealMul (idealPow (pullback (L.formSpace A.variety) 𝔰) d) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V' 𝔍)) := (hId.ops hPd hIc.1).1
  have hidl' := (hCG L.toDiscreteSubfieldOver hW hNv hJi).1
  have hv' : ∀ S ∈ V', pullback (L.formSpace A.variety) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom (levelModel A L 𝔰) (idealMul (idealPow (pullback (L.formSpace A.variety) 𝔰) d) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V' 𝔍))) S =
      idealMul (idealPow (pullback (L.formSpace A.variety) 𝔰) d) 𝔍 S := by
    intro S hS
    rw [hpull S (hV.1 hS)]
    simp only [idealMul, hIc.2 S hS]
  have hpts : ∀ S ∈ levelModel A L 𝔰, ∀ p, IsPresentationAt A L S p → PresentationPreserves L p (S : Set L.FormField) := fun S hS p h => presentationPreserves_of_mem_levelModel hO hs hl hok hm hS h
  have hPst : IsStrictlyStable A L (levelModel A L 𝔰) (pullback (L.formSpace A.variety) 𝔰) := by
    intro S' hS' p h
    have hpl := isPresentationOverForm_of_isPresentationAt hok h
    have hkS' := (presentationPreserves_iff_mapsCoeffsInto L p hpl _).1 (hpts S' hS' p h)
    have hloc := (hl.base.pt (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.isPoint_of_mem_levelModel hO hs hl hok hm hS')).1
    rw [presentationPreserves_iff_mapsCoeffsInto L p hpl]
    refine hl.keep.kspan (levelMove L p hpl) hkS' ?_
    rintro f ⟨R, hR, hdom, hf⟩ e
    have hat : IsPresentationAt A L R p := isPresentationAt_of_dominates hs hl.base hl.var hok hR hloc hdom h
    exact Submodule.subset_span ⟨R, hR, hdom, (presentationPreserves_iff_mapsCoeffsInto L p hpl _).1 (hm.sst R hR p hat) f hf e⟩
  have hCst : IsStrictlyStable A L (levelModel A L 𝔰) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V' 𝔍) := by
    intro S hS p h
    have hpl := isPresentationOverForm_of_isPresentationAt hok h
    rw [presentationPreserves_iff_mapsCoeffsInto L p hpl]
    intro f hf e
    exact ⟨(presentationPreserves_iff_mapsCoeffsInto L p hpl _).1 (hpts S hS p h) f hf.1 e,
      fun R' hR' hle => (presentationPreserves_iff_mapsCoeffsInto L p hpl _).1 (hst R' hR' p (isPresentationAt_mono h hle)) f (hf.2 R' hR' hle) e⟩
  have hPow := (isStrictlyStable_mul_add_pow hl.keep hok hpts hPst hPst).2.2 d
  have hJst := (isStrictlyStable_mul_add_pow hl.keep hok hpts hPow hCst).1
  have hsst : IsStrictlyStable A L (L.formSpace A.variety) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom (levelModel A L 𝔰) (idealMul (idealPow (pullback (L.formSpace A.variety) 𝔰) d) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V' 𝔍))) := by
    intro R hR p h
    have hpl := isPresentationOverForm_of_isPresentationAt hok h
    rw [presentationPreserves_iff_mapsCoeffsInto L p hpl]
    intro f hf e
    exact ⟨(presentationPreserves_iff_mapsCoeffsInto L p hpl _).1 (keepsAtForm_points_of_presentationAt hO.base hO.var hO.tor hO.keep hok hR h) f hf.1 e,
      fun R' hR' hle => (presentationPreserves_iff_mapsCoeffsInto L p hpl _).1 (hJst R' hR' p (isPresentationAt_mono h hle)) f (hf.2 R' hR' hle) e⟩
  have hpow : ContainsUniformizerPow L (L.formSpace A.variety) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom (levelModel A L 𝔰) (idealMul (idealPow (pullback (L.formSpace A.variety) 𝔰) d) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V' 𝔍))) := by
    obtain ⟨a, ha⟩ := hm.pow
    obtain ⟨b, hb⟩ := hp
    refine ⟨a * d + b, fun R _ => ⟨pow_mem (uniformizerForm_mem_functionFieldForm_subalgebra L R) _, fun R' hR' _ => ?_⟩⟩
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := id hR'
    have h1 : L.uniformizerForm ^ a ∈ pullback (L.formSpace A.variety) 𝔰 R' := Submodule.subset_span ⟨R₀, hR₀, hd, ha R₀ hR₀⟩
    have h2 : L.uniformizerForm ^ (a * d) ∈ idealPow (pullback (L.formSpace A.variety) 𝔰) d R' := by
      rw [pow_mul]
      exact Submodule.pow_mem_pow _ (Submodule.subset_span h1) d
    have h3 : L.uniformizerForm ^ b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V' 𝔍 R' := ⟨pow_mem (uniformizerForm_mem_functionFieldForm_subalgebra L R') b, fun R'' hR'' _ => hb R'' hR''⟩
    rw [pow_add]
    exact Submodule.subset_span ⟨_, h2, _, h3, rfl⟩
  refine ⟨_, d, ⟨hidl', hpow, hsst⟩, hnbl, hv', ?_, hpull⟩
  intro z hz S hS hcS
  have hS' : S ∈ levelModel A L 𝔰 := hV.1 hS
  obtain ⟨S₀, hS₀, -, -, -, -, -, -, hd⟩ := id hS'
  obtain ⟨R, ⟨hR, hcR⟩, huR⟩ := hM.centre (hM.self A.F).1 hz.1
  have e0 : S₀ = L.restrictSubalgebra R := eq_of_isCenterAtLevel hl.var hW ⟨R, hR, rfl⟩ hS₀ (isCenterAtLevel_restrictSubalgebra_of_hasCenter hcR) (isCenterAtLevel_of_dominates hcS hd)
  subst e0
  have hu : ∀ R' ∈ A.variety, z.HasCenter R' → R' = R := fun R' hR' hc' => huR R' ⟨hR', hc'⟩
  have hS1 : ∀ x ∈ S, L.incl x ∈ z.R ∧ z.v (L.incl x) ≤ 1 := fun x hx => ⟨(hcS x hx).1, (hcS x hx).2.1⟩
  have hcR' := isCenterAtLevel_restrictSubalgebra_of_hasCenter (L := L) hcR
  have hR1 : ∀ x ∈ L.restrictSubalgebra R, L.incl x ∈ z.R ∧ z.v (L.incl x) ≤ 1 := fun x hx => ⟨(hcR' x hx).1, (hcR' x hx).2.1⟩
  have hlocS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra S := (hl.base.pt (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.isPoint_of_mem_levelModel hO hs hl hok hm hS')).1
  have fg : ∀ {X : ModelSpace L.valuation L.FormField} {I : IdealSheaf L.valuation L.FormField} {T : Subalgebra L.valuation.integer L.FormField}, IsOpenSubspace X X → IsCoherentIdealSheaf X I → T ∈ X →
      (∀ x ∈ T, L.incl x ∈ z.R ∧ z.v (L.incl x) ≤ 1) → I T ⊆ T ∧ ∃ a, IsAttainedMax L z (I T) a := by
    intro X I T hX hIX hT hT1
    obtain ⟨hsub, -, U, hUf, ⟨u, hu, -⟩, hU⟩ := hId.at_pt hX hIX hT
    have hUSubsetI : U ⊆ I T := by rw [hU]; exact Submodule.subset_span
    exact ⟨hsub, exists_isAttainedMax_span_of_finite hT1 hUf ⟨u, hu⟩ (hUSubsetI.trans hsub) hU⟩
  obtain ⟨hsub𝔰, a, ha⟩ := fg (hop hW) hm.idl hS₀ hR1
  obtain ⟨hsub𝔰', a', ha'⟩ := fg (hop hW) hidl' hS₀ hR1
  obtain ⟨hsub𝔍, t, ht⟩ := fg ⟨subset_rfl, hV.2⟩ hJ hS hS1
  have hPS : pullback (L.formSpace A.variety) 𝔰 S = span S (𝔰 (L.restrictSubalgebra R)) := hId.pull_at hW hS₀ hlocS hd
  have hPmax : IsAttainedMax L z (pullback (L.formSpace A.variety) 𝔰 S) a := by
    rw [hPS]; exact isAttainedMax_span hS1 (fun x hx => hd.1 (hsub𝔰 hx)) ha
  have hPsub : pullback (L.formSpace A.variety) 𝔰 S ⊆ S := by
    rw [hPS]; exact LevelIdeal.span_subset_of_subset (fun x hx => hd.1 (hsub𝔰 hx))
  obtain ⟨hpowsub, hpowm⟩ := isAttainedMax_span_pow hS1 hPsub hPmax d
  have hprod := isAttainedMax_mul hS1 hpowsub hsub𝔍 hpowm ht
  have hprodsub : {f | ∃ x ∈ (((Submodule.span S (pullback (L.formSpace A.variety) 𝔰 S)) ^ d : Submodule S L.FormField) : Set L.FormField),
      ∃ y ∈ 𝔍 S, f = x * y} ⊆ S := by
    rintro f ⟨x, hx, y, hy, rfl⟩; exact S.mul_mem (hpowsub hx) (hsub𝔍 hy)
  have hJ1 : IsAttainedMax L z (idealMul (idealPow (pullback (L.formSpace A.variety) 𝔰) d) 𝔍 S) (a ^ d * t) := isAttainedMax_span hS1 hprodsub hprod
  have hJ2 : IsAttainedMax L z (idealMul (idealPow (pullback (L.formSpace A.variety) 𝔰) d) 𝔍 S) a' := by
    rw [← hv' S hS, hId.pull_at hW hS₀ hlocS hd]
    exact isAttainedMax_span hS1 (fun x hx => hd.1 (hsub𝔰' hx)) ha'
  have e : a' = a ^ d * t := isAttainedMax_unique hJ2 hJ1
  have hn1 : A.idealNorm (extendedIdeal L 𝔰) z = a := idealNorm_eq_of_isAttainedMax hR hcR hu (fun y hy => hsub𝔰 hy) rfl ha
  have hn2 : A.idealNorm (extendedIdeal L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom (levelModel A L 𝔰) (idealMul (idealPow (pullback (L.formSpace A.variety) 𝔰) d) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V' 𝔍)))) z = a' :=
    idealNorm_eq_of_isAttainedMax hR hcR hu (fun y hy => hsub𝔰' hy) rfl ha'
  rw [hn1, hn2, idealNormAt_eq_of_isAttainedMax ht, e]

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
