import Desingularization.SemistableReduction.EquivariantFamilies.GradedFiberPreservation
import Desingularization.SemistableReduction.EquivariantFamilies.ParameterFieldMultiplication
import Desingularization.SemistableReduction.EquivariantFamilies.SimpleRootGeneration
import Desingularization.SemistableReduction.EquivariantFamilies.MoveComposition
import Desingularization.SemistableReduction.AbhyankarInequality.HenselizationImmediate
import Desingularization.SemistableReduction.GoodOpenLoci.LetterTowerDefs
import Desingularization.SemistableReduction.GoodOpenLoci.PointwiseWordDefs
import Desingularization.SemistableReduction.GoodOpenLoci.OneParameterFlowOfWordsDefs
import Desingularization.SemistableReduction.GoodOpenLoci.RatFuncToResidueField
import Desingularization.SemistableReduction.GoodOpenLoci.NearAction
open Set IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.OneParameterFlows
open Desingularization.SemistableReduction.EquivariantActions Desingularization.AbsorbingWords Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.SemistableReduction.EquivariantActions.PointClassResidueField Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding Desingularization.AbsorbingWords.NormalizedCharacterSystem Desingularization.SemistableReduction.OneParameterFlows.TransformedEmbeddingFlows
universe u

theorem ratFuncAlgHom_mem_adjoin {k K : Type u} [Field k] [Field K] [Algebra k K] {v : AbsoluteValue K ℝ} {ω : K}
    (hT : ∀ g : Polynomial k, g ≠ 0 → v (Polynomial.aeval ω g) = 1) (c : RatFunc k) :
    RatFuncResidue.ratFuncAlgHom hT c ∈ IntermediateField.adjoin k ({ω} : Set K) := by
  have hP : ∀ g : Polynomial k, Polynomial.aeval ω g ∈ IntermediateField.adjoin k ({ω} : Set K) :=
    fun g => by
      have e := Polynomial.aeval_algHom_apply (IntermediateField.adjoin k ({ω} : Set K)).val
        (⟨ω, IntermediateField.mem_adjoin_simple_self k ω⟩ :
          IntermediateField.adjoin k ({ω} : Set K)) g
      have e2 : ((IntermediateField.adjoin k ({ω} : Set K)).val
        (⟨ω, IntermediateField.mem_adjoin_simple_self k ω⟩ :
          IntermediateField.adjoin k ({ω} : Set K))) = ω := rfl
      rw [e2] at e
      rw [e]
      exact SetLike.coe_mem _
  have e : RatFuncResidue.ratFuncAlgHom hT c = Polynomial.aeval ω c.num / Polynomial.aeval ω c.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom c]
    unfold RatFuncResidue.ratFuncAlgHom
    rw [RatFunc.liftAlgHom_apply_div]
  rw [e]
  exact div_mem (hP _) (hP _)

theorem existsEquivariantFlowLetter_of_existsOneParameterFlowOfWords (hCommutingAction : ExistsOneParameterFlowOfWords.{u, u, 0}) (hH : SpecWordAtSemiInvariant.{u, 0}) (hL : ActionsEquivariantLipschitzComposable.{u})
    (hB : LargeAndComplete.{u}) : ExistsEquivariantFlowLetter.{u} := by
  intro k κ _ _ _ _ _ p _ _ hinf K hValuedFunctionField N a hG n FF hGrp t₀ j₀ sd ω hωT hωs hωf
  obtain ⟨hBig, hcomp⟩ := hB k κ p hinf
  haveI := hcomp
  haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  haveI : CharP κ p := charP_of_injective_algebraMap (algebraMap k κ).injective p
  haveI : Algebra.EssFiniteType k K := hValuedFunctionField.1
  have hw : ImmediateExtensions.IsTrivialOnBase k (Desingularization.AbsorbingWords.RealHahnSeries κ) (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) := fun c hc =>
    NNReal.eq (by change ‖algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c‖ = 1; exact hBig.triv c hc)
  have hb := ImmediateExtensions.henselizationIsImmediateIdempotent_of_isTrivialOnBase hw
  obtain ⟨⟨E, hE⟩, hsub, -⟩ := hb (adjoinTuple K a)
  have hKE : adjoinTuple K a ≤ E := fun x hx => by rw [← SetLike.mem_coe, hE]; exact hsub hx
  have hd : ∀ x ∈ E, ∀ ε : ℝ, 0 < ε → ∃ c ∈ adjoinTuple K a, ‖x - c‖ < ε := fun x hx ε hε => by
    rw [← SetLike.mem_coe, hE] at hx
    obtain ⟨c, hc, hxc⟩ := hx.2 ⟨ε, hε.le⟩ hε
    exact ⟨c, hc, hxc⟩
  have h3 := ImmediateExtensions.existsHenselianRootGenerator_of_isTrivialOnBase hw hb
  set T : Fin n → Desingularization.AbsorbingWords.GaussFamily k E (Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.normAbsoluteValue K) N := fun t => Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.familyOfIsometric E hE hKE hd hG (FF t) with hT
  have hKfin := Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.trdeg_finite (K := K)
  obtain ⟨nK, hnK⟩ : ∃ nK : ℕ, Algebra.trdeg k K ≤ nK := by
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hKfin
    exact ⟨m, hm.le⟩
  have hextE : ∀ σ : E →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, (∀ z, ‖σ z‖ = ‖(z : Desingularization.AbsorbingWords.RealHahnSeries κ)‖) →
      ∃ j : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, (∀ z, ‖j z‖ = ‖z‖) ∧ ∀ z : E, j z = σ z :=
    hBig.ext E (Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.trdeg_finite_of_eq_henselization E hE hKE)
  have htrK : ∀ Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.normAbsoluteValue K), ∃ g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ), ∀ f : K, (g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) f = Q f :=
    fun Q hQ => by
      obtain ⟨j, hj1, hj2⟩ := hBig.ext K hKfin Q (fun z => hQ z)
      exact ⟨⟨j, hj1⟩, hj2⟩
  obtain ⟨S, hs1, hs2, hs3, hs4, hs5, hNil⟩ :=
    exists_system_of_families k K κ p nK hnK hinf (Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.normAbsoluteValue K) (Fin n) N (fun _ => E) T
  have hC : IsAttachedSystem T S := ⟨hs1, hs2, hs3, hs4, hs5⟩
  have hTA : ∀ t {b a' Q Q'}, (T t).IsTransformedEmbedding b a' Q Q' → (FF t).Moves b a' Q Q' :=
    fun t _ _ _ _ h => Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.moves_of_isTransformedEmbedding E hE hKE hd hG hextE h
  have hAT : ∀ t {b a' Q Q'}, (FF t).Moves b a' Q Q' → (T t).IsTransformedEmbedding b a' Q Q' :=
    fun t _ _ _ _ h => Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.isTransformedEmbedding_of_moves E hE hKE hd hG h
  have hGrpS : ∀ t, S.MovesCompose t := fun t => Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.movesCompose_of_isGroupLaw hC t (FF t) (hGrp t) (hTA t) htrK
  have hact : ∀ {b a' Q Q'}, Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.normAbsoluteValue K) → (T t₀).IsTransformedEmbedding b a' Q Q' →
      Q' = (if b then sd.ℓ else sd.ℓi).act Q ![a' j₀] :=
    fun hQ h => sd.act_eq _ _ _ _ (Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.isOverValuation_of_mem_pointsOver hQ) (hTA t₀ h)
  have hgrT := Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.movePreservesIndex_of_preservesGradedFibers hC t₀ j₀ sd.ℓ sd.ℓi hact sd.gr
  obtain ⟨R⟩ := nonemptyRhoOfAdditive k κ _ _ _ (Fin n) N nK S hinf t₀ j₀ hgrT
    (Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.move_move_eq_move_of_add hC t₀ j₀ sd.ℓ sd.ℓi hact sd.add) (Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.exists_move_ne_of_not_isNear hC t₀ j₀ sd.ℓ sd.ℓi hact hG sd.ne)
  have hHens : ∀ t, (T t).IsHenselianGenerated := fun t => Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.familyOfIsometric_isGeneratedBySimpleRoots E hE hKE hd hG (FF t) h3
  have hgri : PreservesSameGraded sd.ℓi := Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.preservesGradedFibers_of_isInverseAction sd.gr sd.inv
  have hvv : ∀ f, Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.normAbsoluteValue K f = Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K f := fun f => rfl
  have hr : ∃ r : K, r ≠ 0 ∧ Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K r < 1 := by
    obtain ⟨x, hx0, hx1⟩ := hValuedFunctionField.2.2
    have hx : x ≠ 0 := fun h => hx0 (by rw [h, map_zero])
    rcases lt_or_gt_of_ne hx1 with h | h
    · exact ⟨x, hx, h⟩
    · refine ⟨x⁻¹, inv_ne_zero hx, ?_⟩
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ h
  haveI : Nonempty (Desingularization.AbsorbingWords.PointClassOver k κ (Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.normAbsoluteValue K)) := ⟨Desingularization.AbsorbingWords.mkPointClassOver K.val Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.val_mem_pointsOver⟩
  have hT' : ∀ g : Polynomial k, g ≠ 0 → Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.normAbsoluteValue K (Polynomial.aeval ω g) = 1 :=
    fun g hg => by rw [Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.normAbsoluteValue_apply]; exact hωT g hg
  have hχω : ∀ t, ∃ χ : (Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ, ∀ Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.normAbsoluteValue K), ∀ a' Q',
      (T t).IsTransformedEmbedding true a' Q Q' → Q' ω = Q ω * χ a' :=
    fun t => Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.exists_mul_eq_of_mulByParameterField E hE hKE hd hG (FF t) (hωs t)
  have hΦω : (T t₀).Φ ((T t₀).ι ω) = (T t₀).ι ω := Subtype.ext hωf
  have hιcongr : ∀ (ξ ξ' : Desingularization.AbsorbingWords.GradedEmbedding k κ (Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.normAbsoluteValue K)) (c : RatFunc k), ξ = ξ' →
      ((RatFuncResidue.ratFuncToResidueField S hs1 hs2 hT' ξ c : S.L ξ) : κ) = ((RatFuncResidue.ratFuncToResidueField S hs1 hs2 hT' ξ' c : S.L ξ') : κ) := by
    rintro _ _ _ rfl; rfl
  obtain ⟨M, sh, u, h, hExt, e, α, Θb, hX, he1, hα, hΘ, hadd, hne, hcomm, hψ⟩ :=
    hCommutingAction k κ _ _ _ (Fin n) p N nK S (RatFunc k)
      (fun y => (RatFuncResidue.ratFuncToResidueField S hs1 hs2 hT' (S.xi y)).toRingHom)
      (fun y y' c hyy => hιcongr _ _ c hyy)
      (fun g y c => by
        show S.res g ((RatFuncResidue.ratFuncToResidueField S hs1 hs2 hT' (S.xi y) c : S.L (S.xi y)) : κ) =
          ((RatFuncResidue.ratFuncToResidueField S hs1 hs2 hT' (S.xi (g • y)) c : S.L (S.xi (g • y))) : κ)
        rw [RatFuncResidue.toAut_ratFuncToResidueField S hs1 hs2 hs4 hT' g (S.xi y) c]
        exact hιcongr _ _ c (S.xi_smul g y).symm)
      hinf hGrpS hNil t₀ j₀ R
      (fun M sh u h => WordAtAdjoinConstantsPointwise (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) T t₀ S M u h ω)
      (fun M sh hBal hgen => hH k K κ hinf (Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.normAbsoluteValue K) (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) hvv hr (Fin n) N nK
        (fun _ => E) T S hC hHens t₀ j₀ R sd.ℓ sd.ℓi sd.gr hgri
        (fun b a' Q Q' hQ hm => hact hQ hm) M sh hBal hgen ω hχω hΦω)
  set A : Desingularization.AbsorbingWords.GradedEmbedding k κ (Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.normAbsoluteValue K) → Fin e → Fin (M * N) → κ :=
    fun ξ j i => ((RatFuncResidue.ratFuncToResidueField S hs1 hs2 hT' ξ (α j i) : S.L ξ) : κ) with hAdef
  have hres : ∀ j P (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.normAbsoluteValue K)),
      (fun i => (P (RatFuncResidue.ratFuncAlgHom hT' (α j i))).coeff 0) = A (S.xi (Desingularization.AbsorbingWords.mkPointClassOver P hP)) j :=
    fun j P hP => funext fun i => (RatFuncResidue.norm_ratFuncAlgHom_le_one_and_coeff_zero S hs1 hs2 hT' P hP (α j i)).2
  have hαW : ∀ y₀ j, MvPolynomial.aeval (A (S.xi y₀) j) (u y₀) ≠ 0 := fun y₀ j => hα y₀ j
  have hΘW : ∀ y₀ s (y : S.Fiber y₀), Θb s y.1 =
      ((Desingularization.AbsorbingWords.valueWord (h y₀) (fun _ => 1) (A (S.xi y₀)) s).1 y).1 := fun y₀ s y => hΘ y₀ s y
  have hXj : ∀ j, _ := fun j => hX (fun i => RatFuncResidue.ratFuncAlgHom hT' (α j i))
    (fun i => ratFuncAlgHom_mem_adjoin hT' (α j i))
    (fun i => by
      have h1 := (RatFuncResidue.norm_ratFuncAlgHom_le_one_and_coeff_zero S hs1 hs2 hT' K.val Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.val_mem_pointsOver (α j i)).1
      have h2 := hvv (RatFuncResidue.ratFuncAlgHom hT' (α j i))
      rw [Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.normAbsoluteValue_apply] at h2
      have h3 : ((Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K (RatFuncResidue.ratFuncAlgHom hT' (α j i)) : ℝ≥0) : ℝ) ≤ 1 := by
        rw [← h2]; exact h1
      exact_mod_cast h3)
    (fun P hP => by rw [hres j P hP]; exact hα (Desingularization.AbsorbingWords.mkPointClassOver P hP) j)
  choose ℓ ℓi hgl hgli hinvl hstep0 hsemi using hXj
  have hstep : ∀ j P hP (s : Desingularization.AbsorbingWords.RealHahnSeries κ), ‖s‖ ≤ 1 → ∃ hQ,
      ((h (Desingularization.AbsorbingWords.mkPointClassOver P hP) (A (S.xi (Desingularization.AbsorbingWords.mkPointClassOver P hP)) j) (s.coeff 0)).1 ⟨Desingularization.AbsorbingWords.mkPointClassOver P hP, rfl⟩).1 =
        Desingularization.AbsorbingWords.mkPointClassOver ((ℓ j).act P ![s]) hQ := fun j P hP s hs => by
    have := hstep0 j P hP s hs
    rw [hres j P hP] at this
    exact this
  obtain ⟨hEL, hcompL⟩ := hL k K κ (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K)
  obtain ⟨Θ, Θi, hgΘ, hgΘi, hinvΘ, hfoldΘ⟩ := hcompL e ℓ ℓi fun i => ⟨hgl i, hgli i, hinvl i⟩
  have hfold : ∀ P s, IsPointOverValuation (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) P → (∀ i, ‖s i‖ ≤ 1) →
      Θ.act P s = (List.finRange e).foldr (fun i Q => (ℓ i).act Q ![s i]) P :=
    fun P s hP hs => (hfoldΘ P s hP hs).1
  refine ⟨e, Θ, Θi, he1, hgΘ, hgΘi, hinvΘ, fun g hg P s hP hs =>
    ⟨(hEL e Θ).1 g hg P s (Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.isPointOverValuation_of_mem_pointsOver (Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.mem_pointsOver_of_isOverValuation hP)) hs,
      (hEL e Θi).1 g hg P s (Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.isPointOverValuation_of_mem_pointsOver (Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.mem_pointsOver_of_isOverValuation hP)) hs⟩,
    fun P Q s s' hP hn hs hs' => ⟨Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.isNear_act_of_lipschitz Θ (hEL e Θ).2 (Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.mem_pointsOver_of_isOverValuation hP) hn hs hs',
      Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.isNear_act_of_lipschitz Θi (hEL e Θi).2 (Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.mem_pointsOver_of_isOverValuation hP) hn hs hs'⟩,
    fun P s c hP hs hc =>
      isNear_act_act_add hExt A hαW Θb hΘW ℓ hstep Θ hfold hadd (Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.mem_pointsOver_of_isOverValuation hP) s c hs hc,
    fun P hP => exists_not_isNear_act hExt A hαW Θb hΘW ℓ hstep Θ hfold hne (Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.mem_pointsOver_of_isOverValuation hP),
    fun t hgt Q a' s Q₁ Q₂ hQ hs h1 h2 => isNear_act_of_isTransformedEmbedding_of_movePreservesIndex hExt A hαW Θb hΘW ℓ hstep Θ hfold hC t
      (Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.movePreservesIndex_of_isGradedTrivial hC t (FF t) hgt (hTA t)) hcomm (Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.mem_pointsOver_of_isOverValuation hQ) hs (hAT t h1) (hAT t h2),
    fun f hsm hfix P s hP hs => ?_, ?_⟩
  · have hχ : ∀ t, ∃ χ : (Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ, ∀ Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.normAbsoluteValue K), ∀ a' Q',
        (T t).IsTransformedEmbedding true a' Q Q' → Q' f = Q f * χ a' :=
      fun t => Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.exists_mul_eq_of_mulByParameterField E hE hKE hd hG (FF t) (hsm t)
    have hΦ : (T t₀).Φ ((T t₀).ι f) = (T t₀).ι f := Subtype.ext hfix
    refine ⟨?_, ?_⟩
    · rw [hfold P s (Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.isPointOverValuation_of_mem_pointsOver (Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.mem_pointsOver_of_isOverValuation hP)) hs]
      exact Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.foldr_act_apply_eq_of_forall_act_apply ℓ s hs f (fun j P' hP' s' hs' => (hsemi j f hχ hΦ P' hP' s' hs').1) _
        (Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.mem_pointsOver_of_isOverValuation hP)
    · rw [(hfoldΘ P s (Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.isPointOverValuation_of_mem_pointsOver (Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.mem_pointsOver_of_isOverValuation hP)) hs).2]
      exact Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.foldl_act_apply_eq_of_forall_act_apply ℓi s hs f (fun j P' hP' s' hs' => (hsemi j f hχ hΦ P' hP' s' hs').2) _
        (Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.mem_pointsOver_of_isOverValuation hP)
  · have hLeg : S.IsLegal (Desingularization.AbsorbingWords.mkPointClassOver K.val Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.val_mem_pointsOver) (fun j => (a j).coeff 0) := by
      unfold Desingularization.AbsorbingWords.MoveSystem.IsLegal; rw [Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.defField_index_mkPointClassOver_eq hC]; exact Desingularization.AbsorbingWords.GaussPointIsometries.algebraicIndependent_of_isGaussPoint (Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.isGaussPoint_of_isGaussTuple hG)
    choose ψb Dv a₁ a₂ Cg hCoef hu1 hu2 hdeg hlead hconn hzC hcC using
      fun t => hψ t (Desingularization.AbsorbingWords.mkPointClassOver K.val Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.val_mem_pointsOver) _ hLeg
    refine ⟨Finset.univ.sup fun t => Finset.univ.sup (Dv t), fun t => ?_⟩
    have hD : ∀ l, Dv t l ≤ Finset.univ.sup fun t => Finset.univ.sup (Dv t) := fun l =>
      (Finset.le_sup (f := Dv t) (Finset.mem_univ l)).trans
        (Finset.le_sup (f := fun t => Finset.univ.sup (Dv t)) (Finset.mem_univ t))
    have hBRF : (S.L (S.xi (Desingularization.AbsorbingWords.mkPointClassOver K.val Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.val_mem_pointsOver)) ⊔ adjoin k (range fun j => (a j).coeff 0) :
        IntermediateField k κ) ≤ Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.residueFieldOfAdjoin K a :=
      sup_le (by rw [Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.defField_index_mkPointClassOver_eq hC]; exact Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.residueIntermediateField_le_residueFieldOfAdjoin a)
        (adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.coeff_zero_mem_residueFieldOfAdjoin (Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.isGaussPoint_of_isGaussTuple hG).1 i))
    obtain ⟨ψ, hψ1, hψ2, hψ3, hψ4, hψ5⟩ := Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.exists_integral_lift_of_coeffsMem p _ hBRF (ψb t) (Dv t) (a₁ t) (a₂ t)
      (hCoef t) (hu1 t) (hu2 t) (hdeg t) (hlead t) _ hD
    refine ⟨ψ, hψ1, hψ2, hψ3, hψ4, fun z hz hlt Q₁ Q₂ h1 h2 => ?_⟩
    have hmem := (hzC t _).1 (hψ5 z hz hlt)
    have hcm := hcC t _ (Desingularization.AbsorbingWords.mkPointClassOver K.val Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.val_mem_pointsOver) hmem rfl
    exact isNear_act_of_isTransformedEmbedding_of_comm hExt A hαW Θb hΘW ℓ hstep Θ hfold hC t Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding.val_mem_pointsOver
      (s := fun j => z (Sum.inl j)) (s' := fun j => z (Sum.inr j)) (fun j => hz _) (fun j => hz _)
      hcm (hAT t h1) (hAT t h2)

end Desingularization.SemistableReduction.OneParameterFlows
