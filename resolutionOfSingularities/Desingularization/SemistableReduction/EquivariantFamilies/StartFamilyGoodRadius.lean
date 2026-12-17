import Desingularization.SemistableReduction.EquivariantFamilies.EssFiniteTypeAdjoin
import Desingularization.SemistableReduction.EquivariantFamilies.LargeCompleteField
import Desingularization.SemistableReduction.StableCharts.CoordinateFamilyTransport
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.SemistableReduction.EquivariantActions.ShiftAction

universe u

def ExistsChartShiftFixingAdjoinedTuple : Prop := UnderStandingHypotheses.{u} fun k κ _ _ _ _ =>
  ∀ (K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (jT : ℕ) (T : Fin jT → Desingularization.AbsorbingWords.RealHahnSeries κ), Algebra.EssFiniteType k K₀ →
  IsGaussTuple (normValuation _) K₀.val T (fun i => ‖T i‖₊) → (∀ i, T i ≠ 0) → HasLocalMonomializationAtAllEmbeddings (normValuation _) K₀ →
  ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)), K = adjoinTuple K₀ T → Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation _) K) → HasLocalMonomialization (normValuation _) K →
  IsFullValuation (normValuation _) K → HasPosCorank (normValuation _) K →
  ∃ (C : MonomialChart (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (j : Fin C.c), ∀ (P Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (b : Desingularization.AbsorbingWords.RealHahnSeries κ),
    IsOverValuation (normValuation _) P → ‖b‖ < 1 → IsTranslate C j P b Q → Desingularization.AbsorbingWords.SameGraded P Q → ∀ i (f : K), (f : Desingularization.AbsorbingWords.RealHahnSeries κ) = T i →
      Q f = P f

namespace ShiftAction

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ] [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)]
  [CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ)]

theorem exists_isometricFamily_fixing_translateInvariant (hBig : LargeField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hHenselizationIsImmediateIdempotent : ImmediateExtensions.HenselizationIsImmediateIdempotent k (Desingularization.AbsorbingWords.RealHahnSeries κ) (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)))
    (hHF : LocalMonomialization.HenselizationProperties k (Desingularization.AbsorbingWords.RealHahnSeries κ) (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ))) (hPS : Charts.ExistsUniquePointOfCoordinates k (Desingularization.AbsorbingWords.RealHahnSeries κ) (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)))
    (htriv : ∀ c : k, ‖algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c‖ ≤ 1)
    {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} (Ch : MonomialChart (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (j : Fin Ch.c)
    {θ : Desingularization.AbsorbingWords.RealHahnSeries κ} {G : Polynomial (MvPolynomial Ch.CoordinateIndex k)} (hstd : Ch.IsStandardEtale θ G)
    {r : ℝ≥0} (hr0 : 0 < r) (hr1 : r < 1) (hgood : ClosedDiscShiftsSameGraded Ch j r)
    (hne : ∀ P b Q, IsOverValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P → IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P ![b] (fun _ => r) →
      IsTranslate Ch j P b Q → ¬ IsNear P Q)
    {N : ℕ} (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (j₀ : Fin N) (ha : IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K.val a 1)
    {u : Desingularization.AbsorbingWords.RealHahnSeries κ} (hu : IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (adjoinTuple K a).val ![u] (fun _ => r))
    (hfin : Algebra.trdeg k (adjoinTuple (K ⊔ k⟮u⟯) a) < Cardinal.aleph0)
    (hfin' : Algebra.trdeg k (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) < Cardinal.aleph0)
    (K' : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hK' : K' = K ⊔ k⟮u⟯) :
    ∃ Φ : IsometricFamily K' a, Nonempty (AdditiveActionData Φ j₀) ∧ Φ.IsGroupLaw ∧ Φ.IsGradedTrivial ∧ Φ.g u = u ∧
      ∀ x ∈ K, (∀ (P Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (b : Desingularization.AbsorbingWords.RealHahnSeries κ), IsOverValuation (normValuation _) P → ‖b‖ < 1 →
        IsTranslate Ch j P b Q → Desingularization.AbsorbingWords.SameGraded P Q → ∀ f : K, (f : Desingularization.AbsorbingWords.RealHahnSeries κ) = x → Q f = P f) → Φ.g x = x := by
  subst hK'
  obtain ⟨Φ, hD, hgrp, hgtr, hgu, -, hgK⟩ := exists_isometricFamily_extending_shiftAction hBig hHenselizationIsImmediateIdempotent hHF hPS Desingularization.HenselianFunctions.henselian_function_axioms htriv Ch j hstd
    hr0 hr1 hgood hne a j₀ ha hu hfin hfin'
  refine ⟨Φ, ⟨hD⟩, hgrp, hgtr, hgu, fun x hx hfix => ?_⟩
  have H : ShiftHypotheses Ch j r u := ⟨hgood, isGaussTuple_of_le (le_adjoinTuple K a) hu, hr0, hr1, hPS⟩
  have haj : ‖a j₀‖ = 1 := by
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) (ha.1 j₀)
    simpa [normValuation_apply] using this
  have hs : ‖(1 : Desingularization.AbsorbingWords.RealHahnSeries κ) * a j₀‖ ≤ 1 := by rw [one_mul, haj]
  have hsh := (isShiftFixingGenerator_shiftAction_and_sameGraded (C := Ch) (j := j) (r := r) H isPointOverValuation_val hs).1.1
  have hb : ‖(K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)).val ⟨u, mem_sup_adjoin u⟩ * (1 * a j₀)‖ < 1 := by
    rw [norm_mul, one_mul, haj, mul_one]
    change ‖u‖ < 1
    rw [norm_adjoined_eq H (e := 1) (Or.inl rfl)]; exact_mod_cast hr1
  have hOv : IsOverValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (((K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)).val).comp
      (IntermediateField.inclusion (le_sup_adjoin u))) := isOverValuation_iff_norm_eq.2 fun f => by
    simp [IntermediateField.coe_inclusion]
  have hsg := sameGraded_comp_inclusion (le_sup_adjoin u) (isShiftFixingGenerator_shiftAction_and_sameGraded (C := Ch) (j := j) (r := r) H isPointOverValuation_val hs).2
  have h1 := hfix _ _ _ hOv hb hsh hsg ⟨x, hx⟩ rfl
  simp only [AlgHom.comp_apply] at h1
  have e : IntermediateField.inclusion (le_sup_adjoin u) (⟨x, hx⟩ : K) =
      (⟨x, le_sup_adjoin u hx⟩ : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ))) :=
    Subtype.ext (by simp [IntermediateField.coe_inclusion])
  rw [e] at h1
  have h2 := hgK ⟨x, le_sup_adjoin u hx⟩
  rw [h1] at h2
  exact h2

end ShiftAction

theorem existsStartFamilyGaussOverField_of_existsGoodRadius (hA : ExistsGoodRadius.{u}) (hF : ExistsChartShiftFixingAdjoinedTuple.{u}) : FormalFlows.ExistsStartFamilyGaussOverField.{u} := by
  intro k κ _ _ _ _ _ p _ _ hinf K₀ jT T hK₀ hTG hT0 hLocalMonomialization0 K hKeq hValuedFunctionField hLocalMonomialization hFull hPos N a j₀ ha M hM hMfin
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  obtain ⟨hBig, hComp⟩ := largeAndComplete k κ p hinf
  obtain ⟨C, j, hfix⟩ := hF k κ p hinf K₀ jT T hK₀ hTG hT0 hLocalMonomialization0 K hKeq hValuedFunctionField hLocalMonomialization hFull hPos
  obtain ⟨r, hr0, hr1, hgood, hne⟩ := hA k κ p hinf K hValuedFunctionField hLocalMonomialization hFull C j
  have htriv : ∀ c : k, ‖algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c‖ ≤ 1 := fun c => by
    by_cases hc : c = 0
    · simp [hc]
    · exact (hBig.triv c hc).le
  have hw : ImmediateExtensions.IsTrivialOnBase k (Desingularization.AbsorbingWords.RealHahnSeries κ) (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) := fun c hc => by
    ext; simp [hBig.triv c hc]
  obtain ⟨θ, G, hstd⟩ := (Charts.TrivialOnBase.chartHasMonicStandardPresentation_of_isTrivialOnBase hw K C).2
  have hPS := Charts.TrivialOnBase.existsUniquePointOfCoordinates_of_isTrivialOnBase hw
  have hHenselizationIsImmediateIdempotent := ImmediateExtensions.HenselizationPropositions.henselizationIsImmediateIdempotent hw
  have hHF := ImmediateExtensions.HenselizationPropositions.henselizationProperties p hw
  have hK : Algebra.EssFiniteType k K := hValuedFunctionField.1
  obtain ⟨b, hb⟩ := hBig.gauss M hMfin 1 (fun _ => r) (fun _ => hr0)
  have hbu : b = ![b 0] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
  rw [hbu] at hb
  set u := b 0
  have hu := isGaussTuple_of_le hM hb
  have hfin' : Algebra.trdeg k (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) < Cardinal.aleph0 :=
    trdeg_sup_adjoin_lt_alephZero hK {u} (finite_singleton u)
  have hfin : Algebra.trdeg k (adjoinTuple (K ⊔ k⟮u⟯) a) < Cardinal.aleph0 :=
    trdeg_sup_adjoin_lt_alephZero (essFiniteType_sup_adjoin hK {u} (finite_singleton u)) _ (finite_range a)
  have hK' : adjoinTuple K ![u] = K ⊔ k⟮u⟯ := by
    have : range (![u] : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ) = {u} := by
      ext x; simp
    simp only [adjoinTuple, this]
  obtain ⟨Φ, hD, hgrp, hgtr, hgu, hfixg⟩ := exists_isometricFamily_fixing_translateInvariant hBig hHenselizationIsImmediateIdempotent hHF hPS htriv C j hstd hr0 hr1 hgood hne
    a j₀ ha hu hfin hfin' (adjoinTuple K ![u]) hK'
  have hTK : ∀ i, T i ∈ K := fun i => by
    rw [hKeq]
    exact (le_sup_right : adjoin k (range T) ≤ adjoinTuple K₀ T) (subset_adjoin k _ ⟨i, rfl⟩)
  refine ⟨u, r, hr0, hr1, ?_, Φ, hD, hgrp, hgtr, hgu, fun i =>
    hfixg (T i) (hTK i) fun P Q b hP hb' hsh hsg f hf => hfix P Q b hP hb' hsh hsg i f hf⟩
  convert hb using 2 with i
  rw [Subsingleton.elim i 0]
  rfl

end Desingularization.SemistableReduction.EquivariantActions
