import Foliation.Curves.Local.BoundedCase.InputStatements
import Foliation.Curves.Local.BoundedCase.InputsFromEarlierSections
import Foliation.Curves.Local.Derivations.LocalTheoryComplete
import Foliation.Curves.Local.ThickTowers.AdaptedTowerExistence
import Foliation.Curves.Local.NormalModule.ExtensionOfBoundedDerivation
import Foliation.Curves.Local.NormalModule.DenseBlockChange
import Foliation.Curves.Local.NormalModule.EvaluationOnDenseBlock
import Foliation.Curves.Local.BoundedCase.GoodChartUnbounded

universe u

namespace Foliation.Curves.Local.BoundedCase

open Derivations ThickTowers NormalModule

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

variable (K : IntermediateField k Ω) (F : MonomialFrame K)

theorem isAlgebraic_of_injective_compatible {R S : Type*} [CommRing R] [CommRing S] [Algebra R Ω] [Algebra S Ω]
    (f : R →+* S) (hf : ∀ r, algebraMap S Ω (f r) = algebraMap R Ω r) (hinj : Function.Injective f)
    {a : Ω} (ha : IsAlgebraic R a) : IsAlgebraic S a := by
  obtain ⟨p, hp0, hpa⟩ := ha
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff hinj).mpr hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hc : (algebraMap S Ω).comp f = algebraMap R Ω := RingHom.ext hf
  rw [hc]; simpa [Polynomial.aeval_def] using hpa

theorem phiBaseFieldEqInfFrameCoeffs : PhiBaseFieldEqInfFrameCoeffs K F := by
  intro h θ _ _ _
  obtain ⟨e2a, e2b, e2c, e2cN, e2d, e2e, e2f, e4, e7, d1, l1, l2, l3, l4p, l4, l5, l6, l7, d5, d7, l8, d8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, hB, hBr, e23, e28, nuapi⟩ := allStatements_of_std K F h
  have : CharZero k := h.1.1
  have : CharZero Ω := NormalModule.charZero_of_std h
  rw [Foliation.Curves.Local.ThickTowers.derivationOrderOn_frameFieldAlgClosure_eq_min h.1.2.2 h.2 d1 hB l7 l8 l10 l14 l15 θ, iInf_sum]
  rfl

theorem adaptedTowerExists : AdaptedTowerExists K F := by
  intro h θ hθ h0 hK hc
  obtain ⟨p, hp⟩ := exists_phi_eq_coe hθ h0
  obtain ⟨A, hA, -⟩ := exists_isAdapted_adaptedTowerData_of_std K F h θ hθ h0 hK p hp (fun e => by
    have h1 := hc (e.trans hp.symm)
    rw [hp] at h1
    exact_mod_cast h1)
  exact ⟨A, hA⟩

theorem integralTranscendenceBasisExists : IntegralTranscendenceBasisExists K F := by
  intro h T _ _
  classical
  set E := towerField F T with hE
  obtain ⟨t0, ht0⟩ := h.1.2.2.fg
  let g : Ω → Ω := fun s => if ‖s‖ ≤ 1 then s else s⁻¹
  have hsK : ∀ s ∈ (t0 : Set Ω), s ∈ K := fun s hs => ht0 ▸ IntermediateField.subset_adjoin k _ hs
  have hgK : ∀ s ∈ (t0 : Set Ω), g s ∈ K := fun s hs => by
    by_cases h1 : ‖s‖ ≤ 1
    · simp only [g, if_pos h1]; exact hsK s hs
    · simp only [g, if_neg h1]; exact inv_mem (hsK s hs)
  have hgn : ∀ s, ‖g s‖ ≤ 1 := fun s => by
    by_cases h1 : ‖s‖ ≤ 1
    · simp only [g, if_pos h1]; exact h1
    · simp only [g, if_neg h1, norm_inv]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h1))
  have hgs : ∀ s, s = g s ∨ s = (g s)⁻¹ := fun s => by
    by_cases h1 : ‖s‖ ≤ 1
    · left; simp only [g, if_pos h1]
    · right; simp only [g, if_neg h1, inv_inv]
  set t : Set Ω := g '' (t0 : Set Ω) with ht
  obtain ⟨u, -, hu⟩ := exists_maximal_algebraicIndependent (R := E) (∅ : Set Ω) t (Set.empty_subset _)
    algebraicIndependent_empty
  have hut : u ⊆ t := hu.1.2
  have hind : AlgebraicIndepOn E id u := hu.1.1
  have hfin : u.Finite := ((t0 : Set Ω).toFinite.image g).subset hut
  have : Finite u := hfin.to_subtype
  let eqv := Finite.equivFin u
  let z : Fin (Nat.card u) → Ω := fun l => ((eqv.symm l : u) : Ω)
  have hrange : Set.range z = u := by
    ext y; constructor
    · rintro ⟨l, rfl⟩; exact (eqv.symm l).2
    · intro hy; exact ⟨eqv ⟨y, hy⟩, by simp only [z, Equiv.symm_apply_apply]⟩
  have hzt : ∀ l, z l ∈ t := fun l => hut (eqv.symm l).2

  have halg_t : ∀ s ∈ t, IsAlgebraic (Algebra.adjoin E (id '' u)) s := by
    intro s hs
    by_cases hsu : s ∈ u
    · exact isAlgebraic_algebraMap (R := Algebra.adjoin E (id '' u))
        (⟨s, Algebra.subset_adjoin ⟨s, hsu, rfl⟩⟩ : Algebra.adjoin E (id '' u))
    · by_contra htr
      have hins : AlgebraicIndepOn E id (insert s u) := hind.insert htr
      have := hu.2 ⟨hins, Set.insert_subset hs hut⟩ (Set.subset_insert s u)
      exact hsu (this (Set.mem_insert s u))

  set M : IntermediateField k Ω := IntermediateField.adjoin k ((E : Set Ω) ∪ u) with hM
  have hsub1 : ∀ y ∈ Algebra.adjoin E (id '' u), y ∈ M := fun y hy => by
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨x', hx', rfl⟩ := hx
      exact IntermediateField.subset_adjoin k _ (Or.inr hx')
    | algebraMap r => exact IntermediateField.subset_adjoin k _ (Or.inl r.2)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  have hsub2 : ∀ y ∈ M, y ∈ IntermediateField.adjoin E (Set.range z) := by
    intro y hy
    have hle : M ≤ (IntermediateField.adjoin E (Set.range z)).restrictScalars k := by
      rw [hM, IntermediateField.adjoin_le_iff]
      rintro x (hx | hx)
      · exact (IntermediateField.adjoin E (Set.range z)).algebraMap_mem ⟨x, hx⟩
      · exact IntermediateField.subset_adjoin E _ (hrange.symm ▸ hx)
    exact hle hy
  let f1 : Algebra.adjoin E (id '' u) →+* M :=
    { toFun := fun r => ⟨r.1, hsub1 r.1 r.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let f2 : M →+* IntermediateField.adjoin E (Set.range z) :=
    { toFun := fun r => ⟨r.1, hsub2 r.1 r.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hKM : K ≤ relAlgClosure M := by
    rw [← ht0, IntermediateField.adjoin_le_iff]
    intro s hs
    have hg : g s ∈ relAlgClosure M := by
      show g s ∈ algebraicClosure M Ω
      rw [mem_algebraicClosure_iff]
      exact isAlgebraic_of_injective_compatible f1 (fun _ => rfl) (fun a b hab => Subtype.ext (show (f1 a).1 = (f1 b).1 from congrArg Subtype.val hab))
        (halg_t _ ⟨s, hs, rfl⟩)
    rcases hgs s with e | e
    · rw [e]; exact hg
    · rw [e]; exact inv_mem hg
  refine ⟨Nat.card u, z, fun l => ?_, fun l => ?_, ?_, fun a ha => ?_⟩
  · obtain ⟨s, hs, e⟩ := hzt l; rw [← e]; exact hgK s hs
  · obtain ⟨s, hs, e⟩ := hzt l; rw [← e]; exact hgn s
  · exact hind.comp _ eqv.symm.injective
  · have h1 : IsAlgebraic M a := by
      have := hKM ha
      change a ∈ algebraicClosure M Ω at this
      exact mem_algebraicClosure_iff.mp this
    exact isAlgebraic_of_injective_compatible f2 (fun _ => rfl) (fun a b hab => Subtype.ext (show (f2 a).1 = (f2 b).1 from congrArg Subtype.val hab)) h1

theorem maxThickChartExists : MaxThickChartExists K F := by
  intro h T hT
  obtain ⟨e2a, e2b, e2c, e2cN, e2d, e2e, e2f, e4, e7, d1, l1, l2, l3, l4p, l4, l5, l6, l7, d5, d7, l8, d8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, hB, hBr, e23, e28, nuapi⟩ := allStatements_of_std K F h
  obtain ⟨c, hc, -⟩ := exists_chart_monoUnit h.2 d1 hB l8 hT.1 (T.stageField F T.numBlocks).one_mem one_ne_zero
  exact ⟨c, hc⟩

theorem coeffValuationBoundExists : CoeffValuationBoundExists K F := by
  intro S hS
  classical
  set B : ℝ := ∑ h ∈ S.coeffDerivativeSet_finite.toFinset, |Real.log ‖h‖| with hBdef
  obtain ⟨C, hCmem, hC⟩ := exists_mem_divisibleValueGroup_gt hS.standard.1.2.2 (max B 0)
  refine ⟨C, hCmem, (le_max_right _ _).trans hC.le, fun h hh => ?_⟩
  by_cases h0 : h = 0
  · subst h0; rw [nu_zero_eq_top]; exact le_top
  rw [nu_of_ne h0, EReal.coe_le_coe_iff]
  have h1 : |Real.log ‖h‖| ≤ B :=
    Finset.single_le_sum (f := fun h : Ω => |Real.log ‖h‖|) (fun _ _ => abs_nonneg _)
      (S.coeffDerivativeSet_finite.mem_toFinset.mpr hh)
  have h2 := le_abs_self (Real.log ‖h‖)
  have h3 := le_max_left B 0
  unfold addValReal
  linarith

theorem continuousExtensionOfBounded : ContinuousExtensionOfBounded K F := by
  intro h D hD hBdd
  classical
  obtain ⟨e2a, e2b, e2c, e2cN, e2d, e2e, e2f, e4, e7, d1, l1, l2, l3, l4p, l4, l5, l6, l7, d5, d7, l8, d8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, hB, hBr, e23, e28, nuapi⟩ := allStatements_of_std K F h
  obtain ⟨T, hT, -, -, hnew⟩ := l15.1 ⟨0, fun j => j.elim0, fun j => j.elim0⟩ (fun j => j.elim0)
    (fun p => p.1.elim0)
  have hTK : ∀ p, T.elemAt p ∈ K := by
    rintro ⟨b, t⟩
    exact (hnew b (Nat.zero_le _)).2 t
  obtain ⟨n, z, hzK, -, hzi, hzs⟩ := integralTranscendenceBasisExists K F h T hT hTK
  obtain ⟨c, hc⟩ := maxThickChartExists K F h T hT
  let S : DenseBlockData F := ⟨D, T, n, z, c⟩
  have hS : S.IsStandard := ⟨h, hD.apply_mem, hD.exists_apply_ne_zero, hT, hTK, hzK, hzi, hzs, hc⟩
  obtain ⟨hext, hKh, -⟩ := DenseBlockData.extendedDerivation_extends_and_preserves_completionIn_and_comm_decompositionGroup S l15 hB hS hBdd
  obtain ⟨hDD, hDhat⟩ := extendedDerivation_mem_boundedDerivations_and_eq_Df S hS l15 hB
  have hle := towerTopField_le_Ka_of_isStandard S hS hB
  have hex : ∃ θ : Derivation k Ω Ω, θ ∈ Derivations.boundedDerivations k Ω ∧ ∀ a : algClosureInCompletion K, θ a = ((D a : algClosureInCompletion K) : Ω) :=
    ⟨S.extendedDerivation, hDD, fun a => hext a⟩
  have hch : continuousExtension D = hex.choose := by unfold continuousExtension; rw [dif_pos hex]
  have heq : hex.choose = S.extendedDerivation := by
    refine ((l15.2.2.1 T hT).1 (dOnLJ S hle)).unique ⟨hex.choose_spec.1, fun a => ?_⟩
      ⟨hDD, fun a => ?_⟩
    · rw [hex.choose_spec.2 ⟨a, hle a.2⟩, dOnLJ_apply S hle a, Df_coe_Ka S ⟨a, hle a.2⟩]
    · rw [hDhat a, dOnLJ_apply S hle a]
  rw [hch, heq]
  exact ⟨hDD, fun a => hext a, hKh⟩

theorem evalLiesInTopField : EvalLiesInTopField K F := by
  intro S hS hc2 C Ca zd c hC _ hadm e
  obtain ⟨e2a, e2b, e2c, e2cN, e2d, e2e, e2f, e4, e7, d1, l1, l2, l3, l4p, l4, l5, l6, l7, d5, d7, l8, d8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, hB, hBr, e23, e28, nuapi⟩ := allStatements_of_std K F hS.standard
  have X : S.StandingChartFacts c := ⟨hS, S.isInfiniteBreadthBlock hS hc2, hadm.isChart, l11, l9, l7, hB⟩
  have hmem : F.valuePow C * S.coeff e ∈ c.stageRing S.towerSnocDense.numBlocks := hadm.xpow_mul_coeffDerivative_mem _ (Or.inl (Or.inl ⟨.inl e, rfl⟩))
  have h1 : c.evalLevel S.tower.numBlocks (F.valuePow C * S.coeff e) = blockEvaluation F S.towerTopField S.denseBlock c.lastBlockData (F.valuePow C * S.coeff e) := by
    show c.evalLevel (S.denseLevel : ℕ) _ = _
    rw [chart_evalLevel_eq_blockEvaluation c X.chartEvaluationProperties_holds X.towerSnocDense_isTower X.isChart S.denseLevel hmem, S.blockEvaluation_denseLevel c]
  unfold DenseBlockData.denseEval
  rw [← hadm.lastBlockData_eq, ← h1]
  exact S.towerTopField.mul_mem (X.xpow_mem_towerTopField (neg_mem hC.1)) (X.mem_towerTopField_of_mem_R (X.evalLevel_mem_R hmem))

theorem topFieldEqOfNoDenseBlock : TopFieldEqOfNoDenseBlock K F := fun S hS hc2 => S.towerTopField_eq_Ka_of_trdeg_eq_zero hS hc2

end Foliation.Curves.Local.BoundedCase
