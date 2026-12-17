import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ConormalMinors
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.RestrictSubalgebraLiesOver
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LevelFormData
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.LevelSubrings
open Desingularization.SemistableReduction.LevelIdeals.FormSpace
open Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.RestrictionLiesOver
universe u

theorem principalMinorIdealAtVerticalPoints_of_isNoetherianRing_point {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (oV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE) (lV : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation)
    (hNo : ∀ (L : DiscreteSubfield g) (K' : Type u) [Field K'] [Algebra L.E K'] (S : Subalgebra L.valuation.integer K'), Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint S → IsNoetherianRing S)
    (h6k : KernelHasForm.{u}) (h6c : FractionalColonHasForm.{u}) (hPrincipalDescent : PrincipalDescentAtLocalForm.{u}) : PrincipalMinorIdealAtVerticalPoints g := by
  intro A ξ c D a₁ hin L Rd Fm dat ys hys R hR hRv
  obtain ⟨f, hf⟩ := (hin.good R hR).2
  have hV := lV L.toDiscreteSubfieldOver
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd₀⟩ := id hR
  have hvarY : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (L.formSpace A.variety) := by
    (rw [← model_eq_formSpace dat.sp]; exact dat.sp.var)
  have hvarT : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace (L.formSpace A.variety) Rd.ρs) := by
    rw [dat.res]
    (rw [← model_eq_formSpace dat.sT]; exact dat.sT.var)
  have hloc : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra (Fm.toFunctionFieldForm.restrictSubalgebra R) := by
    obtain ⟨A1, -, h1, -⟩ := hV.pt dat.s1.var (dat.s1.sub R hR)
    exact (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 h1).1
  have hRloc : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R := by
    obtain ⟨A1, -, h1, -⟩ := oV.pt hin.var hR
    exact (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 h1).1
  have hS₀ : Fm.toFunctionFieldForm.restrictSubalgebra R₀ ∈ Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace (L.formSpace A.variety) Rd.ρs := by
    rw [dat.res]; exact ⟨R₀, hR₀, rfl⟩
  have hdS : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates (Fm.toFunctionFieldForm.restrictSubalgebra R) (Fm.toFunctionFieldForm.restrictSubalgebra R₀) := by
    exact dominates_restrictSubalgebra Fm.toFunctionFieldForm hd₀
  obtain ⟨A1, hA1, hS₀A1, -⟩ := hV.pt hvarT hS₀
  have hS₀loc := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hS₀A1).1
  have hS₀noeth := hNo L.toDiscreteSubfieldOver Rd.KT (Fm.toFunctionFieldForm.restrictSubalgebra R₀) ⟨A1, hA1, hS₀A1⟩
  have locX : ∀ P ∈ A.variety, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra P := fun P hP => by
    obtain ⟨A1, -, h1, -⟩ := oV.pt A.F.var hP
    exact (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 h1).1
  have hξl := locX ξ hin.mem
  have hρ := D.res.res
  have tie' : ∀ x : L.restrictSubalgebra ξ, ∃ y : Fm.toFunctionFieldForm.FormField, Fm.toFunctionFieldForm.incl y = D.ρ (L.restrictSubalgebraHom ξ x) :=
    fun x => ⟨Rd.ρs x, Fm.tie x⟩
  have clLev : ∀ P ∈ A.variety, P ≤ ξ → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ P = L.extendIdeal P (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal (L.restrictSubalgebra ξ) (L.restrictSubalgebra P)) := by
    intro P hP hPξ
    exact closureIdeal_eq_extendIdeal L Fm.toFunctionFieldForm D.ρ h6k rfl hρ tie' dat.sp.cov hξl hP hPξ
  have hdnIff : ∀ x : L.FormField, x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra ξ) → L.incl x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ := by
    intro x hx
    exact (mem_nonunitsIn_restrictSubalgebra_iff L ξ x).1 hx
  have hgen : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span ξ (Set.range fun l => L.incl (ys l)) := by
    have h1 := clLev ξ hin.mem le_rfl
    apply Set.Subset.antisymm
    · intro f hf
      have h2 : f ∈ L.extendIdeal ξ (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal (L.restrictSubalgebra ξ) (L.restrictSubalgebra ξ)) := by
        rw [← h1]; exact ⟨hf.1, fun _ => hf⟩
      refine (Submodule.span_le.2 ?_ : Submodule.span ξ (L.incl '' Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal (L.restrictSubalgebra ξ) (L.restrictSubalgebra ξ)) ≤ _) h2
      rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
      have hx' := hx le_rfl
      rw [hys.1] at hx'
      obtain ⟨w, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hx'
      rw [map_sum]
      refine Submodule.sum_mem _ fun l _ => ?_
      have := Submodule.smul_mem (Submodule.span ξ (Set.range fun l => L.incl (ys l))) (L.restrictSubalgebraHom ξ (w l))
        (Submodule.subset_span ⟨l, rfl⟩)
      rw [Subalgebra.smul_def, smul_eq_mul] at this
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
      exact this
    · intro f hf
      refine mem_of_mem_span_of_subset_closed ξ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ) _
        (by
          exact zero_mem_nonunitsIn ξ)
        (fun x hx y hy => by
          exact add_mem_nonunitsIn hξl hx hy)
        (fun r hr x hx => by
          exact mul_mem_nonunitsIn ξ hr hx) ?_ f hf
      rintro _ ⟨l, rfl⟩
      have hm : ys l ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra ξ) := by
        rw [hys.1]
        exact Submodule.subset_span ⟨l, rfl⟩
      exact hdnIff (ys l) hm
  have hy' : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsMinimalGeneratingSystem ξ (fun l => L.incl (ys l)) := by
    exact isMinimalGenerators_of_span_eq (ρ := D.ρ) hρ D.gen hgen
  obtain ⟨u, hu, hmin⟩ := CoefficientMinors.exists_minors_eq_image_mul (ρ := D.ρ) hρ D.gen hy'
  have hR₀v : IsVertical g R₀ := by
    exact isVertical_of_dominates hd₀ hRv
  have hR₀l := dat.ptT.1 R₀ hR₀ hR₀v
  have hRl := dat.pt1.1 R hR hRv
  have hadd : ∀ a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Fm.toFunctionFieldForm.restrictSubalgebra R), ∀ b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Fm.toFunctionFieldForm.restrictSubalgebra R),
      a + b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Fm.toFunctionFieldForm.restrictSubalgebra R) := by
    intro a ha b hb
    exact add_mem_nonunitsIn hloc ha hb
  have hR₀' := hR₀
  rw [D.res.X_eq] at hR₀'
  obtain ⟨P, hbP, -⟩ := hR₀'
  have hPX := hbP.1
  have hbPs := liesOver_restrictSubalgebra Fm hbP (locX P hPX)
  have huniq : ∀ Q, Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.LiesOver (L.formSpace A.variety) Rd.ρs (Fm.toFunctionFieldForm.restrictSubalgebra R₀) Q → Q = L.restrictSubalgebra P :=
    fun Q hQ => Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.NormalizedClosureRestrictionProperties.liesOver_unique hV Rd.res hvarY hS₀loc hQ hbPs
  set Is : Set L.FormField := Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal (L.restrictSubalgebra ξ) (L.restrictSubalgebra P) with hIs
  set Δs : Set Rd.KT := Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.conormalMinors Rd.ρs ys Is with hΔs
  have hIsN : Is ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra ξ) := fun x hx => hx.2 hbPs.2.1
  have hIsN' : L.incl '' Is ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ := by
    rintro _ ⟨x, hx, rfl⟩
    exact hdnIff x (hIsN hx)
  let y' : Fin c → A.K := fun l => L.incl (ys l)
  let ΔO : Set D.K' :=
    {δ | ∃ P', Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.LiesOver A.variety D.ρ R₀ P' ∧ δ ∈ Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.conormalMinors D.ρ y' (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ P')}
  have step1 : D.jacobianIdeal R₀ = Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.mulInvSpan R₀ ΔO := by
    have e1 : {δ | ∃ P', Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.LiesOver A.variety D.ρ R₀ P' ∧ δ ∈ Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.conormalMinors D.ρ D.y (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ P')} =
        (fun δ => u * δ) '' ΔO := by
      ext δ
      constructor
      · rintro ⟨P', hb, hδ⟩
        have hδ' : δ ∈ CoefficientMinors.coefficientMinors D.ρ D.y (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ P') := hδ
        rw [hmin] at hδ'
        obtain ⟨δ', h', rfl⟩ := hδ'
        exact ⟨δ', ⟨P', hb, h'⟩, rfl⟩
      · rintro ⟨δ', ⟨P', hb, h'⟩, rfl⟩
        refine ⟨P', hb, ?_⟩
        show _ ∈ CoefficientMinors.coefficientMinors D.ρ D.y (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ P')
        rw [hmin]
        exact ⟨δ', h', rfl⟩
    show Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.mulInvSpan R₀ _ = _
    rw [e1]
    exact CoefficientMinors.invProd_image_mul R₀ hu ΔO
  have step2 : Submodule.span R₀ ΔO = Submodule.span R₀ (Fm.ι '' Δs) := by
    apply le_antisymm <;> refine Submodule.span_le.2 ?_
    · rintro δ ⟨P', hb', hδ⟩
      have hbs' := liesOver_restrictSubalgebra Fm hb' (locX P' hb'.1)
      have hP'e : L.restrictSubalgebra P' = L.restrictSubalgebra P := huniq _ hbs'
      have hcl := clLev P' hb'.1 hb'.2.1
      have h1 := CoefficientMinors.minors_subset_span (ρ := D.ρ) hρ hy' P' hb'.2.1 R₀ (fun q hq => hb'.2.2.1 ⟨q, hq, rfl⟩)
        (L.incl '' Is) hIsN' (I := Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ P') (by rw [hcl, hP'e]; exact subset_rfl) hδ
      refine Submodule.span_mono ?_ h1
      exact CoefficientMinors.minors_map_subset_image_minors (ρ := D.ρ) (ρs := Rd.ρs) L.incl Fm.ι (fun x => x.2) Fm.tie hρ hy' hys hIsN
    · rintro _ ⟨δ, hδ, rfl⟩
      have h1 := CoefficientMinors.image_minors_subset_minors_map (ρ := D.ρ) (ρs := Rd.ρs) (ys := ys) L.incl Fm.ι (fun x => x.2) Fm.tie Is
        ⟨δ, hδ, rfl⟩
      refine Submodule.subset_span ⟨P, hbP, CoefficientMinors.minors_mono ?_ h1⟩
      rw [clLev P hPX hbP.2.1]
      exact Submodule.subset_span
  obtain ⟨A2, hA2, hPA2, -⟩ := hV.pt hvarY hbPs.1
  have hPnoeth := hNo L.toDiscreteSubfieldOver L.FormField (L.restrictSubalgebra P) ⟨A2, hA2, hPA2⟩
  obtain ⟨T, hTs, hTf, hTspan⟩ := exists_finite_subset_span_eq_of_isNoetherianRing hPnoeth (S := Is) (fun x hx => hx.1)
  have hsf : (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.conormalMinors Rd.ρs ys T).Finite :=
    CoefficientMinors.minors_finite (ρ := Rd.ρs) Rd.res hys hTf (hTs.trans hIsN)
  have hspan_s : Submodule.span (Fm.toFunctionFieldForm.restrictSubalgebra R₀) ((hsf.toFinset : Finset Rd.KT) : Set Rd.KT) =
      Submodule.span (Fm.toFunctionFieldForm.restrictSubalgebra R₀) Δs := by
    rw [hsf.coe_toFinset]
    refine le_antisymm (Submodule.span_mono (CoefficientMinors.minors_mono hTs)) (Submodule.span_le.2 ?_)
    refine CoefficientMinors.minors_subset_span (ρ := Rd.ρs) Rd.res hys (L.restrictSubalgebra P) hbPs.2.1 (Fm.toFunctionFieldForm.restrictSubalgebra R₀)
      (fun q hq => hbPs.2.2.1 ⟨q, hq, rfl⟩) T (hTs.trans hIsN) ?_
    intro x hx
    have : x ∈ Submodule.span (L.restrictSubalgebra P) Is := Submodule.subset_span hx
    rw [← hTspan] at this
    exact this
  set Js : Set Rd.KT := Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.minorsIdeal (L.formSpace A.variety) Rd.ρs ys (Fm.toFunctionFieldForm.restrictSubalgebra R₀) with hJs
  have hJe : Js = Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.mulInvSpan (Fm.toFunctionFieldForm.restrictSubalgebra R₀) Δs := minorsIdeal_eq_mulInvSpan_conormalMinors ys hbPs huniq
  have hdel : D.jacobianIdeal R₀ = Fm.toFunctionFieldForm.extendIdeal R₀ Js := by
    rw [step1]
    have e2 : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.mulInvSpan R₀ ΔO =
        Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.mulInvSpan R₀ (Fm.toFunctionFieldForm.incl '' ((hsf.toFinset : Finset Rd.KT) : Set Rd.KT)) :=
      CoefficientMinors.invProd_congr R₀ (step2.trans
        (span_image_inclusion_eq_of_span_eq Fm.toFunctionFieldForm (S' := Fm.toFunctionFieldForm.restrictSubalgebra R₀) (W := R₀) (fun _ h => h) hspan_s.symm))
    rw [e2, mulInvSpan_image_inclusion_eq_extendIdeal h6c Fm.toFunctionFieldForm hR₀v hR₀l, hJe]
    congr 1
    exact CoefficientMinors.invProd_congr (Fm.toFunctionFieldForm.restrictSubalgebra R₀) hspan_s
  have hpullO : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback D.F'.X D.jacobianIdeal R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (D.jacobianIdeal R₀) :=
    pullback_eq_span_of_dominates oV D.F'.var D.jacobianIdeal hR₀ hRloc hd₀
  have hpullS : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace (L.formSpace A.variety) Rd.ρs) (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.minorsIdeal (L.formSpace A.variety) Rd.ρs ys)
      (Fm.toFunctionFieldForm.restrictSubalgebra R) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (Fm.toFunctionFieldForm.restrictSubalgebra R) Js :=
    pullback_eq_span_of_dominates hV hvarT _ hS₀ hloc hdS
  obtain ⟨T', hT's, hT'f, hT'span⟩ := exists_finite_subset_span_eq_of_isNoetherianRing hS₀noeth (S := Js)
    (by rw [hJe]; exact CoefficientMinors.invProd_subset (Fm.toFunctionFieldForm.restrictSubalgebra R₀) Δs)
  have hup : Fm.toFunctionFieldForm.extendIdeal R ((hT'f.toFinset : Finset Rd.KT) : Set Rd.KT) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {f} := by
    rw [← hf, hpullO, hdel, hT'f.coe_toFinset]
    show ((Submodule.span R (Fm.toFunctionFieldForm.incl '' T') : Submodule R D.K') : Set D.K') =
      ((Submodule.span R _ : Submodule R D.K') : Set D.K')
    rw [show Fm.toFunctionFieldForm.extendIdeal R₀ Js = ((Submodule.span R₀ (Fm.toFunctionFieldForm.incl '' Js) : Submodule R₀ D.K') : Set D.K') from rfl,
      span_span_of_le hd₀.1,
      span_image_inclusion_eq_of_span_eq Fm.toFunctionFieldForm (S' := Fm.toFunctionFieldForm.restrictSubalgebra R₀) (W := R) (fun _ h => hd₀.1 h) hT'span]
  obtain ⟨f', hf'⟩ := hPrincipalDescent kk g D.K' Fm.toFunctionFieldForm R hRv hRl hadd hT'f.toFinset f hup
  refine ⟨f', ?_⟩
  rw [hpullS, ← hf', hT'f.coe_toFinset]
  exact congrArg (fun M : Submodule (Fm.toFunctionFieldForm.restrictSubalgebra R) Rd.KT => (M : Set Rd.KT)) (span_eq_span_of_le_of_span_eq hdS.1 hT'span).symm

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
