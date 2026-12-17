import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.PresentationLift
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.GroundedLetters
open MvPolynomial Set
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.PresentationLift
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.TransformedEmbedding Desingularization.AbsorbingWords.NormalizedCharacterSystem Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [Algebra k Ω]

theorem adjoinTuple_toSubfield_eq_closure (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) :
    (adjoinTuple K a).toSubfield = Subfield.closure ((K : Set Ω) ∪ Set.range a) := by
  refine le_antisymm ?_ ?_
  · let M := (Subfield.closure ((K : Set Ω) ∪ Set.range a)).toIntermediateField
      (fun c => Subfield.subset_closure (Or.inl (K.algebraMap_mem c)))
    have : adjoinTuple K a ≤ M := sup_le (fun x hx => Subfield.subset_closure (Or.inl hx))
      (IntermediateField.adjoin_le_iff.2 fun x hx => Subfield.subset_closure (Or.inr hx))
    exact fun x hx => this hx
  · rw [Subfield.closure_le]
    rintro x (hx | ⟨i, rfl⟩)
    · exact (le_sup_left : K ≤ adjoinTuple K a) hx
    · exact (le_sup_right : IntermediateField.adjoin k (Set.range a) ≤ adjoinTuple K a)
        (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)

end

theorem familiesHaveHenselPresentation : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding.FamiliesHaveHenselPresentation.{u} := by
  intro k κ _ _ _ _ _ _ κg K hValuedFunctionField N a hG Φ
  classical
  have hle : ∀ c ∈ κg, c ∈ K := IsSmallFiniteTypeOverGround.mem_of_mem_ground hValuedFunctionField.1
  have hn : ∀ c ∈ κg, ‖c‖ ≤ 1 := IsSmallFiniteTypeOverGround.norm_le_one hValuedFunctionField.1
  have hγF : IsFFiniteSubfield (groundComapSubfield κg K) := isFFiniteSubfield_groundComapSubfield (IsSmallFiniteTypeOverGround.isFFiniteSubfield hValuedFunctionField.1) hle
  set v' : Valuation K ℝ≥0 := Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K with hv'def
  set V := v'.integer with hVdef
  set Q₀ : V →+* Desingularization.AbsorbingWords.RealHahnSeries κ := restrictToInteger v' (K.val : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) with hQ₀def
  have hQ₀ : ∀ r : V, ‖Q₀ r‖ = v' (r : K) := fun r => rfl
  have ha1 : ∀ i, ‖a i‖ ≤ 1 := fun i => by
    have := hG.1 i
    change ‖a i‖₊ = 1 at this
    rw [← coe_nnnorm, this]; simp
  have hGa : ∀ (P : MvPolynomial (Fin N) K) d,
      ‖((P.coeff d : K) : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ ≤ ‖eval₂ (K.val : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) a P‖ := fun P d => by
    have h1 := hG.2 P d
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h1
    change ‖(K.val (P.coeff d))‖₊ ≤ ‖eval₂ (K.val : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) a P‖₊ at h1
    exact_mod_cast h1
  have hGV : ∀ (Q : MvPolynomial (Fin N) V) d, ‖Q₀ (Q.coeff d)‖ ≤ ‖eval₂ Q₀ a Q‖ := fun Q d => by
    have := hGa (map V.subtype Q) d
    rwa [coeff_map, eval₂_map] at this
  set T := familyOnHenselization (RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a)) Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding.coe_henselianField_eq RelativeHenselization.le_sharpClosureIntermediateField Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding.exists_mem_adjoin_norm_sub_lt hG Φ with hT
  intro x hx1
  set κ₀ : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ) := κg ⊓ (adjoinTuple K a).toSubfield with hκ₀
  have hxs : (x : Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ sharpClosure κ₀ (Subfield.closure ((K.toSubfield : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) ∪ Set.range a)) := by
    have : (x : Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ henselizationOver κg (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (adjoinTuple K a) := x.2
    rw [show ((K.toSubfield : Set (Desingularization.AbsorbingWords.RealHahnSeries κ))) = (K : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) from rfl, ← adjoinTuple_toSubfield_eq_closure]; exact this
  obtain ⟨S, hS, hcap⟩ := Desingularization.LogResolution.ThickLocalUniformization.sharpClosureValueGaussTuple (Desingularization.AbsorbingWords.RealHahnSeries κ) κ₀ K.toSubfield (fun c hc => hle c hc.1) (Desingularization.LogResolution.ThickLocalUniformization.hasUniqueSolutions κ₀)
    (fun c => hn c c.2.1) hValuedFunctionField.2 N a ha1 (fun P d => hGa P d) (x : Desingularization.AbsorbingWords.RealHahnSeries κ) hxs hx1
  set R : Subring (Desingularization.AbsorbingWords.RealHahnSeries κ) := (restrictToInteger v' (K.val : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ)).range with hRdef
  have hmemR : ∀ y ∈ K, ‖y‖ ≤ 1 → y ∈ R := fun y hy h1 =>
    ⟨⟨⟨y, hy⟩, (show ‖y‖₊ ≤ 1 by exact_mod_cast h1)⟩, rfl⟩
  have hR1 : ∀ y ∈ R, ‖y‖ ≤ 1 := by
    rintro _ ⟨r, rfl⟩
    rw [hQ₀]; exact_mod_cast (r.2 : v' (r : K) ≤ 1)
  set B := Desingularization.LogResolution.ThickLocalUniformization.localizationAtNormOne R a with hBdef
  have hB1 : ∀ y ∈ B, ‖y‖ ≤ 1 := Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds.norm_le_one_of_mem_localizationAtNormOne R hR1 a ha1
  have hκB : κ₀.toSubring ≤ B := fun c hc =>
    ⟨c, Subring.subset_closure (Or.inl (hmemR c (hle c hc.1) (hn c hc.1))), 1, one_mem _, norm_one, (div_one c).symm⟩
  letI : Algebra κ₀ B := (Subring.inclusion hκB).toAlgebra
  obtain ⟨F0, z₀, hF0, hF0x, -⟩ := hcap R (fun y hy => hmemR y (hS y hy).1 (hS y hy).2) hR1 (fun _ => rfl)
  obtain ⟨P, w, -, hPw⟩ := hF0
  have hadmB : IsAdmissible (Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal B) B.subtype := Desingularization.LogResolution.ThickLocalUniformization.henselValues.isAdmissible_normLtOneIdeal_subtype hB1
  obtain ⟨y, hy, -⟩ := UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P B.subtype hadmB
  have hxw : (x : Desingularization.AbsorbingWords.RealHahnSeries κ) = eval₂ B.subtype (Sum.elim y (P.seriesValue B.subtype y)) w := by
    rw [← hF0x]; exact hPw _ hadmB y hy
  have hBL : ∀ b ∈ B, b ∈ (adjoinTuple K a).toSubfield := by
    have hcl : Subring.closure ((R : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) ∪ Set.range a) ≤ (adjoinTuple K a).toSubfield.toSubring := by
      rw [Subring.closure_le]
      rintro _ (⟨r, rfl⟩ | ⟨i, rfl⟩)
      · exact (le_sup_left : K ≤ adjoinTuple K a) (r : K).2
      · exact (le_sup_right : IntermediateField.adjoin k (Set.range a) ≤ adjoinTuple K a)
          (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
    rintro _ ⟨g, hg, h, hh, -, rfl⟩
    exact div_mem (hcl hg) (hcl hh)
  have hmemE : ∀ (f : (B →+* Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ) a₀, Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.IsPresentedFunctionWithResidue κ₀ (Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal B) f a₀ →
      f B.subtype ∈ RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a) := fun f a₀ hf =>
    Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.CompositeJacobian.apply_subtype_mem_sharpClosure κ₀ (adjoinTuple K a).toSubfield B (fun _ => rfl) hBL hB1 _
      (fun b hb => (Desingularization.LogResolution.ThickLocalUniformization.henselValues.mem_normLtOneIdeal_iff hB1 b).1 hb) f a₀ hf
  have hyE : ∀ i, y i ∈ RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a) := fun i => by
    have := hmemE _ _ (isPresentedFunctionWithResidue_evalAtSolution (F := Desingularization.AbsorbingWords.RealHahnSeries κ) P (X (Sum.inl i)))
    rwa [evalAtSolution_eq_eval₂ P _ hadmB hy, eval₂_X, Sum.elim_inl] at this
  have hΦE : ∀ l, P.seriesValue B.subtype y l ∈ RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a) := fun l => by
    have := hmemE _ _ (isPresentedFunctionWithResidue_evalAtSolution (F := Desingularization.AbsorbingWords.RealHahnSeries κ) P (X (Sum.inr l)))
    rwa [evalAtSolution_eq_eval₂ P _ hadmB hy, eval₂_X, Sum.elim_inr] at this
  obtain ⟨U, hU1, hUl⟩ := exists_common_denominator v' (K.val : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) a (presentationCoeffs P w) (presentationCoeffs_mem P w)
  set ψ0 := evalPointInvDenominator v' Q₀ a U with hψ0
  let lift : Desingularization.AbsorbingWords.RealHahnSeries κ → MvPolynomial (Option (Fin N)) V := fun b => if h : ∃ p, ψ0 p = b then h.choose else 0
  have hlift : ∀ b ∈ presentationCoeffs P w, ψ0 (lift b) = b := fun b hb => by
    have h : ∃ p, ψ0 p = b := hUl b hb
    simp only [lift, dif_pos h]; exact h.choose_spec
  have hγV : (groundComapSubfield κg K).toSubring ≤ V := fun c hc => by
    change ‖(c : Desingularization.AbsorbingWords.RealHahnSeries κ)‖₊ ≤ 1
    exact_mod_cast hn _ hc
  have hGr : Desingularization.LogResolution.PushedBall.IsGround ((groundIn (groundComapSubfield κg K) V).map (C : V →+* MvPolynomial (Option (Fin N)) V)) :=
    (IsPresentedFunction.isGround_map_iff _ (C_injective _ _)).2 ((IsPresentedFunction.isGround_groundIn_iff hγV).2 hγF)
  letI : Field ((groundIn (groundComapSubfield κg K) V).map (C : V →+* MvPolynomial (Option (Fin N)) V)) := hGr.1.toField
  letI : Algebra ((groundIn (groundComapSubfield κg K) V).map (C : V →+* MvPolynomial (Option (Fin N)) V)) (MvPolynomial (Option (Fin N)) V) :=
    Algebra.ofSubsemiring _
  let rc : κ₀ → V := fun c => ⟨⟨c, hle c c.2.1⟩, (show ‖(c : Desingularization.AbsorbingWords.RealHahnSeries κ)‖₊ ≤ 1 by exact_mod_cast hn c c.2.1)⟩
  let θ : κ₀ → (groundIn (groundComapSubfield κg K) V).map (C : V →+* MvPolynomial (Option (Fin N)) V) := fun c =>
    ⟨C (rc c), rc c, (show ((c : Desingularization.AbsorbingWords.RealHahnSeries κ)) ∈ κg from c.2.1), rfl⟩
  have hθ : ∀ c, ψ0 (algebraMap ((groundIn (groundComapSubfield κg K) V).map (C : V →+* MvPolynomial (Option (Fin N)) V)) (MvPolynomial (Option (Fin N)) V) (θ c)) = c := fun c => by
    show ψ0 (C (rc c)) = c
    simp only [hψ0, evalPointInvDenominator, coe_eval₂Hom, eval₂_C]; rfl
  have hL : IsPresentationLift P w (Desingularization.LogResolution.AdditiveWords.residueIdealAway v' U) ψ0 lift θ :=
    ⟨hlift, hθ, mem_residueIdealAway_of_norm_lt_one hQ₀ ha1 hU1 hGV, hB1, fun _ => rfl⟩
  have hU1' : ‖eval₂ (restrictPoint T.ι V) T.a U‖ = 1 := by
    have e1 : ((eval₂ (restrictPoint T.ι V) T.a U : RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a)) : Desingularization.AbsorbingWords.RealHahnSeries κ) = eval₂ Q₀ a U := by
      rw [← IntermediateField.coe_val, ← AlgHom.coe_toRingHom, eval₂_comp_left]; rfl
    show ‖((eval₂ (restrictPoint T.ι V) T.a U : RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a)) : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ = 1
    rw [e1]; exact hU1
  refine ⟨U, hU1', fun κ' _ _ j hj => ⟨evalAtSolution (F := Desingularization.AbsorbingWords.RealHahnSeries κ') (liftPresentation hL) (liftCoeffs lift w),
    ⟨_, (IsPresentedFunction.iff_overGroundField_of_isGround hGr).2 (isPresentedFunctionWithResidue_evalAtSolution _ _)⟩, ?_⟩⟩
  let ψE : MvPolynomial (Option (Fin N)) V →+* RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a) := evalPointInvDenominator v' (restrictPoint T.ι V) T.a U
  have hψE : ∀ p, ((RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a)).val : RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a) →+* Desingularization.AbsorbingWords.RealHahnSeries κ) (ψE p) = ψ0 p := fun p => by
    rw [← RingHom.comp_apply, comp_evalPointInvDenominator]; rfl
  have hpt : pointAway v' U (j.comp T.ι) (fun i => j (T.a i)) = (j : RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a) →+* Desingularization.AbsorbingWords.RealHahnSeries κ').comp ψE := by
    rw [comp_evalPointInvDenominator]; rfl
  have hadm : IsAdmissible (Desingularization.LogResolution.AdditiveWords.residueIdealAway v' U) ((j : RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a) →+* Desingularization.AbsorbingWords.RealHahnSeries κ').comp ψE) := by
    rw [← hpt]
    refine isAdmissible_evalPointInvDenominator (fun r => (hj _).trans rfl) (fun i => (hj _).trans_le (ha1 i)) ?_
    have e2 : eval₂ (restrictPoint (j.comp T.ι) V) (fun i => j (T.a i)) U = j (eval₂ (restrictPoint T.ι V) T.a U) := by
      rw [← AlgHom.coe_toRingHom j, eval₂_comp_left]; rfl
    rw [e2, hj, hU1']
  rw [hpt]
  exact (evalAtSolution_liftPresentation_eq hL ((RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a)).val : RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a) →+* Desingularization.AbsorbingWords.RealHahnSeries κ) (fun _ => rfl) ψE hψE
    (j : RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a) →+* Desingularization.AbsorbingWords.RealHahnSeries κ') hj hy (fun i => ⟨y i, hyE i⟩) (fun _ => rfl)
    (fun l => ⟨_, hΦE l⟩) (fun _ => rfl) hadm x hxw).symm

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.PresentationLift
