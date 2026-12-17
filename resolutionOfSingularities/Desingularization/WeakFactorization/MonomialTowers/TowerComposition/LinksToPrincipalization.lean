import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.WeakFactorization.MonomialTowers.TowerComposition.Domination
import Desingularization.WeakFactorization.MonomialTowers.TowerComposition.LogLaurentMonomials
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.TowerComposition
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem coordinateCentre_of_coordinateCentre' {π II C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : CoordinatesFor' π II C R) : CoordinatesFor π II C R := by
  unfold CoordinatesFor' at h
  unfold CoordinatesFor
  intro P
  rcases h P with h1 | ⟨h1, h2, -⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h1, h2⟩

theorem coordinateCentre'_congr {π II II' C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : II R = II' R)
    (hC : CoordinatesFor' π II C R) : CoordinatesFor' π II' C R := by
  unfold CoordinatesFor' at hC ⊢
  intro P
  have hm : monomialHull π II R = monomialHull π II' R := monomialHull_congr h
  rcases hC (logMonomialPresentationOfEq h.symm P) with hA | ⟨hB, hD, hE⟩
  · exact Or.inl hA
  · refine Or.inr ⟨?_, ?_, ?_⟩
    · rw [hm] at hB
      exact hB
    · rw [← h, ← mulIdeal_congr hm]
      exact hD
    · unfold IsPrincipalAt at hE ⊢
      rw [← hm]
      exact hE

theorem coordinated_of_coordinated' {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : BlowupTower X π) (h : T.Coordinates' II) : T.Coordinates II := by
  unfold BlowupTower.Coordinates' at h
  unfold BlowupTower.Coordinates
  intro i R hR h1
  exact coordinateCentre_of_coordinateCentre' (h i R hR h1)

theorem coordinated_of_alpha' {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : BlowupTower X π) (h : T.ConditionAlpha) : T.Coordinates' II := by
  unfold BlowupTower.ConditionAlpha at h
  unfold BlowupTower.Coordinates' CoordinatesFor'
  intro i R hR h1 P
  have hb := h i R hR h1
  unfold BoundaryCenter at hb
  exact Or.inl (hb P.coordinates P.snc)

end

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {K : Type u} [Field K] [Algebra k K]

theorem exists_tower_append (hTC : TowerConcatenation k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) (T : BlowupTower X π)
    (T' : BlowupTower T.last T.lastDivisor) (h1 : T.CentersOffIdeal II) (h2 : T.Coordinates' II) (h1' : T'.CentersOffIdeal (_root_.Desingularization.LogRegularModels.pullback X II))
    (h2' : T'.Coordinates' (_root_.Desingularization.LogRegularModels.pullback X II)) :
    ∃ T'' : BlowupTower X π, T''.last = T'.last ∧ T''.lastDivisor = T'.lastDivisor ∧ T''.CentersOffIdeal II ∧ T''.Coordinates' II ∧
      ∀ R ∈ T'.last, _root_.Desingularization.LogRegularModels.pullback T.last (_root_.Desingularization.LogRegularModels.pullback X II) R = _root_.Desingularization.LogRegularModels.pullback X II R := by
  obtain ⟨T'', hlast, hdiv, hsteps, hpull⟩ := hTC K X π T T' hX
  have hp : ∀ R ∈ T'.last, _root_.Desingularization.LogRegularModels.pullback T.last (_root_.Desingularization.LogRegularModels.pullback X II) R = _root_.Desingularization.LogRegularModels.pullback X II R :=
    fun R hR => hpull II (Fin.last _) R hR
  refine ⟨T'', hlast, hdiv, ?_, ?_, hp⟩
  · unfold BlowupTower.CentersOffIdeal at h1 h1' ⊢
    intro i
    rcases hsteps i with ⟨j, hs, hd, hc⟩ | ⟨j, hs, hd, hc⟩
    · rw [hs, hd, hc]
      exact h1 j
    · rw [hs, hd, hc]
      intro R hR hone
      apply h1' j R hR
      rw [mulIdeal_congr (hpull II j.castSucc R hR)]
      exact hone
  · unfold BlowupTower.Coordinates' at h2 h2' ⊢
    intro i R hR hC
    rcases hsteps i with ⟨j, hs, hd, hc⟩ | ⟨j, hs, hd, hc⟩
    · rw [hs] at hR
      rw [hc] at hC ⊢
      rw [hd]
      exact h2 j R hR hC
    · rw [hs] at hR
      rw [hc] at hC ⊢
      rw [hd]
      exact coordinateCentre'_congr (hpull II j.castSucc R hR) (h2' j R hR hC)

theorem exists_tower_rounds (hP : PermissibleBlowup k) (hL : LogMonomialPersists k) (hLP : LogPrincipalMonomial k) (hR : LogMonomialRound' k) (hTC : TowerConcatenation k)
    {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) (hII : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X II) (hLM : IsLogMonomial π II X) :
    ∀ N : ℕ, ∃ T : BlowupTower X π, T.CentersOffIdeal II ∧ T.Coordinates' II ∧
      (∀ R ∈ T.last, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (monomialHull T.lastDivisor (_root_.Desingularization.LogRegularModels.pullback X II)) R) ∧
      ∀ R ∈ T.last, _root_.Desingularization.LogRegularModels.pullback X II R ≠ monomialHull T.lastDivisor (_root_.Desingularization.LogRegularModels.pullback X II) R → OrderAtLeast T.lastDivisor (_root_.Desingularization.LogRegularModels.pullback X II) R N := by
  intro N
  induction N with
  | zero =>
    obtain ⟨T, hα, hone, hpr⟩ := hLP K X π II hX hII hLM
    have hc' : T.Coordinates' II := coordinated_of_alpha' T hα
    have hsn := tower_steps_snc_over_logMonomial hP hL T hX hII hLM (coordinated_of_coordinated' T hc')
    refine ⟨T, tower_offIdeal_of_centres_off T hX hII (fun i => (hsn i).1) hone, hc', hpr, ?_⟩
    intro R _ _
    unfold OrderAtLeast
    intro P
    exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨T, h1, h2, hpr, hord⟩ := ih
    have hsn := tower_steps_snc_over_logMonomial hP hL T hX hII hLM (coordinated_of_coordinated' T h2) (Fin.last _)
    have hcoh : _root_.Desingularization.LogRegularModels.IsCoherentIdeal T.last (_root_.Desingularization.LogRegularModels.pullback X II) :=
      ((ChartProperties.idealSheafAxioms k).pull_idl hX.is_variety (isOpenSubspace_self hsn.1.is_variety) hsn.2.1 hII).1
    obtain ⟨T', h1', h2', hpr', hord'⟩ := hR K T.last T.lastDivisor (_root_.Desingularization.LogRegularModels.pullback X II) n hsn.1 hcoh hsn.2.2 hpr hord
    obtain ⟨T'', hl, hd, h1'', h2'', hp⟩ := exists_tower_append hTC hX T T' h1 h2 h1' h2'
    refine ⟨T'', h1'', h2'', ?_, ?_⟩
    · intro R hR
      rw [hl] at hR
      rw [hd]
      have hpr'' := hpr' R hR
      unfold IsPrincipalAt at hpr'' ⊢
      rw [monomialHull_congr (hp R hR)] at hpr''
      exact hpr''
    · intro R hR hne
      rw [hl] at hR
      rw [hd] at hne ⊢
      apply rhoLowerBound_congr (hp R hR)
      apply hord' R hR
      rw [hp R hR, monomialHull_congr (hp R hR)]
      exact hne

variable (k) in
theorem principalization_lemma_of_links : MonomializationTowerOfLinks' k := by
  unfold MonomializationTowerOfLinks' MonomializationTower'
  intro hME hP hL _hCC _hMS hLP hR hOB hTC K _ _ X π II hX hII hLM
  have hfin : Algebra.trdeg k K < Cardinal.aleph0 := by
    have hv := hX.is_variety
    unfold _root_.Desingularization.LogRegularModels.IsNormalVariety at hv
    obtain ⟨⟨s, _, ⟨A, hAs⟩, hch, _⟩, _⟩ := hv
    have hA := hch A hAs
    unfold _root_.Desingularization.LogRegularModels.IsAffineChart at hA
    obtain ⟨hfg, hfrac, _⟩ := hA
    haveI : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).mp hfg
    haveI : Algebra.IsAlgebraic A K := by
      constructor
      intro x
      obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x
      refine ⟨Polynomial.C (⟨b, hb⟩ : A) * Polynomial.X - Polynomial.C (⟨a, ha⟩ : A), ?_, ?_⟩
      · intro h0
        have h1 := congrArg (fun p => Polynomial.coeff p 1) h0
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h1
        apply hb0
        simpa using congrArg Subtype.val h1
      · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        show b * (a / b) - a = 0
        field_simp
        ring
    have h0 : Algebra.trdeg A K = 0 := trdeg_eq_zero_iff.2 inferInstance
    rw [← trdeg_add_eq k A, h0, add_zero]
    exact trdeg_lt_aleph0_of_finiteType
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hfin
  obtain ⟨T, h1, h2, hpr, hord⟩ := exists_tower_rounds hP hL hLP hR hTC hX hII hLM (m + 1)
  have hsn := tower_steps_snc_over_logMonomial hP hL T hX hII hLM (coordinated_of_coordinated' T h2) (Fin.last _)
  refine ⟨T, h1, h2, fun R hR => ?_⟩
  have heq : _root_.Desingularization.LogRegularModels.pullback X II R = monomialHull T.lastDivisor (_root_.Desingularization.LogRegularModels.pullback X II) R := by
    by_contra hne
    have hle := hOB K T.last T.lastDivisor (_root_.Desingularization.LogRegularModels.pullback X II) R (m + 1) hsn.1 hsn.2.2 hR hne (hord R hR hne)
    rw [hm] at hle
    have := Nat.cast_le.mp hle
    omega
  obtain ⟨P⟩ := hsn.2.2 R hR
  refine ⟨?_, isMonomialIdeal_of_eq_monomialHull hsn.1 hR P heq (hME K T.last T.lastDivisor (_root_.Desingularization.LogRegularModels.pullback X II) R P hsn.1 hR)⟩
  have hpr' := hpr R hR
  unfold IsPrincipalAt at hpr' ⊢
  rw [heq]
  exact hpr'

end Desingularization.WeakFactorization.MonomialTowers.TowerComposition
