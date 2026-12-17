import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.MonomialBasisChange
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open Set IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

universe u

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} (Ch : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K)

theorem mem_ring_of_mem_of_eq_localizationAtCenter {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω} (hR : (Ch.R : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B)
    {g : Ω} (hg : g ∈ B) : g ∈ Ch.R := by
  have : g ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B := ⟨g, hg, 1, one_mem _, by simp, by simp⟩
  rw [← hR] at this
  exact this

theorem mem_ring_of_isStandardEtalePresentation {θ : Ω} {G : Polynomial Ω} (hstd : Ch.IsStandardEtalePresentation θ G) : θ ∈ Ch.R := by
  rw [hstd.2.2.2.2.2]
  exact Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin _ {θ} ≤ _) (Algebra.subset_adjoin rfl))

theorem complementCoord_mem_intermediateField {E : IntermediateField k Ω} (hx : ∀ i, Ch.x i ∈ E) : Ch.x0 ∈ E := by
  have hne : ∏ i, Ch.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => Ch.valIndep.1 i
  rw [eq_div_of_mul_eq hne Ch.prod_eq]
  exact div_mem (E.algebraMap_mem _) (prod_mem fun i _ => hx i)

theorem le_of_isStandardEtalePresentation_of_coord_mem {θ : Ω} {G : Polynomial Ω} (hstd : Ch.IsStandardEtalePresentation θ G) {E : IntermediateField k Ω} (hθ : θ ∈ E)
    (ht : ∀ o, Ch.coord o ∈ E) : K ≤ E := by
  intro f hf
  obtain ⟨B, hB, hR⟩ := Ch.aff
  obtain ⟨g, hg, h, hh, rfl⟩ := (hB.2.2 f).1 hf
  have hle : Ch.baseAlgebra ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) {θ} ≤ E.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) := by
    refine sup_le (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
    · rintro _ (rfl | ⟨o, rfl⟩)
      · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.complementCoord_mem_intermediateField Ch fun i => ht (Sum.inl i)
      · exact ht o
    · rintro _ rfl; exact hθ
  have key : ∀ x ∈ Ch.R, x ∈ E := fun x hx => by
    rw [hstd.2.2.2.2.2] at hx
    obtain ⟨g', hg', h', hh', -, rfl⟩ := hx
    exact div_mem (hle hg') (hle hh')
  exact div_mem (key _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.mem_ring_of_mem_of_eq_localizationAtCenter Ch hR hg)) (key _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.mem_ring_of_mem_of_eq_localizationAtCenter Ch hR hh))

theorem complementCoord_eq_pi_mul_laurentMonomial {jT : ℕ} (T : Fin jT → Ω) :
    Ch.x0 = algebraMap k Ω Ch.π * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim Ch.x T) (-(∑ i, Pi.single (Sum.inl i) 1)) := by
  classical
  have hne : ∏ i, Ch.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => Ch.valIndep.1 i
  have h1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim Ch.x T) (∑ i : Fin Ch.r, Pi.single (Sum.inl i) 1) = ∏ i, Ch.x i := by
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.laurentMonomial_sum_eq_prod_mul_prod]
    have e1 : ∀ j : Fin Ch.r, (∑ i : Fin Ch.r, (Pi.single (Sum.inl i) 1 : Fin Ch.r ⊕ Fin jT → ℤ)) (Sum.inl j) = 1 := fun j => by
      rw [Finset.sum_apply, Finset.sum_eq_single j (fun i _ hi => by
        rw [Pi.single_apply, if_neg (fun h => hi (Sum.inl_injective h).symm)]) (fun h => absurd (Finset.mem_univ _) h),
        Pi.single_eq_same]
    have e2 : ∀ l : Fin jT, (∑ i : Fin Ch.r, (Pi.single (Sum.inl i) 1 : Fin Ch.r ⊕ Fin jT → ℤ)) (Sum.inr l) = 0 := fun l => by
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun i _ => by rw [Pi.single_apply, if_neg (by simp)]
    simp only [e1, e2, zpow_one, zpow_zero, Finset.prod_const_one, mul_one, Sum.elim_inl]
  rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial_neg, h1, ← div_eq_mul_inv]
  exact eq_div_of_mul_eq hne Ch.prod_eq

end

section
variable {Ω : Type u} [Field Ω]
open Polynomial

theorem scaleRoots_comp_C_mul_X (p : Polynomial Ω) (s : Ω) : (scaleRoots p s).comp (C s * X) = C (s ^ p.natDegree) * p := by
  have h := scaleRoots_eval₂_mul (p := p) (C : Ω →+* Polynomial Ω) X s
  rw [eval₂_C_X] at h
  rw [map_pow]
  exact h

theorem derivative_scaleRoots_eval_mul (p : Polynomial Ω) (s θ : Ω) :
    s * (derivative (scaleRoots p s)).eval (s * θ) = s ^ p.natDegree * (derivative p).eval θ := by
  have h := congrArg (fun q => (derivative q).eval θ) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.scaleRoots_comp_C_mul_X p s)
  simp only [derivative_comp, derivative_C_mul, derivative_X, mul_one, eval_mul, eval_C, eval_comp, eval_X] at h
  exact h

theorem scaleRoots_eval_mul (p : Polynomial Ω) (s θ : Ω) : (scaleRoots p s).eval (s * θ) = s ^ p.natDegree * p.eval θ := by
  have h := scaleRoots_eval₂_mul (p := p) (RingHom.id Ω) θ s
  simpa [eval₂_id] using h

end

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K₀ : IntermediateField k (Ω)} (C₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation (Ω)) K₀) {jT : ℕ}
  {T : Fin jT → Ω} (D : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.MonomialBasisChange k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) C₀.x T)

noncomputable def refinedCoordinates : Fin D.r' ⊕ Fin C₀.c ⊕ Fin (C₀.s + D.c') → Ω :=
  Sum.elim D.boundaryVar (Sum.elim C₀.y (Fin.append C₀.W D.unitVar))

noncomputable def refinedBaseRing : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω := Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (insert D.complementaryVar (range (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedCoordinates C₀ D)))

structure IsFullCoordinatesAndVariables : Prop where
  x0 : D.IsUniformizerMultiple C₀.π (-(∑ i, Pi.single (Sum.inl i) 1))
  x : ∀ i, D.IsUniformizerMultiple 1 (Pi.single (Sum.inl i) 1)
  T : ∀ m, D.IsUniformizerMultiple 1 (Pi.single (Sum.inr m) 1)

theorem refinedCoordinates_mem_refinedBaseRing (o) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedCoordinates C₀ D o ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedBaseRing C₀ D := Algebra.subset_adjoin (mem_insert_of_mem _ ⟨o, rfl⟩)

theorem unitVar_mem_refinedBaseRing (l : Fin D.c') : D.unitVar l ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedBaseRing C₀ D := by
  have := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedCoordinates_mem_refinedBaseRing C₀ D (Sum.inr (Sum.inr (Fin.natAdd C₀.s l)))
  simpa [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedCoordinates, Fin.append_right] using this

theorem residueCoord_mem_refinedBaseRing (l : Fin C₀.s) : C₀.W l ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedBaseRing C₀ D := by
  have := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedCoordinates_mem_refinedBaseRing C₀ D (Sum.inr (Sum.inr (Fin.castAdd D.c' l)))
  simpa [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedCoordinates, Fin.append_left] using this

theorem interiorCoord_mem_refinedBaseRing (j : Fin C₀.c) : C₀.y j ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedBaseRing C₀ D := by
  have := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedCoordinates_mem_refinedBaseRing C₀ D (Sum.inr (Sum.inl j))
  simpa [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedCoordinates] using this

theorem modelSubalgebra_le_refinedBaseRing : Desingularization.SemistableReduction.TerminalPresentations.ChartDescent.modelSubalgebra (k := k) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) D.complementaryVar D.boundaryVar ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedBaseRing C₀ D := by
  refine Algebra.adjoin_le ?_
  rintro _ (rfl | ⟨j, rfl⟩)
  · exact Algebra.subset_adjoin (mem_insert _ _)
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedCoordinates_mem_refinedBaseRing C₀ D (Sum.inl j)

theorem prodUnitVars_mem_refinedBaseRing : D.prodUnitVars ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedBaseRing C₀ D := prod_mem fun l _ => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.unitVar_mem_refinedBaseRing C₀ D l

theorem exists_eq_varpi_mul_laurentMonomial_unitVar {γ : k} {a : Fin C₀.r ⊕ Fin jT → ℤ} (h : D.IsUniformizerMultiple γ a) :
    ∃ g ∈ Desingularization.SemistableReduction.TerminalPresentations.ChartDescent.modelSubalgebra (k := k) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) D.complementaryVar D.boundaryVar,
      algebraMap k Ω γ * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim C₀.x T) a = algebraMap k Ω D.ϖ * g * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial D.unitVar (D.unitExponents a) := by
  obtain ⟨g, hg, e⟩ := h
  refine ⟨g, hg, ?_⟩
  rw [← e, D.laurentMonomial_eq a, map_mul]; ring

theorem exists_laurentMonomial_unitVar_mul_pow_mem (β : Fin D.c' → ℤ) : ∃ N : ℕ, ∀ M, N ≤ M → Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial D.unitVar β * D.prodUnitVars ^ M ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedBaseRing C₀ D := by
  refine ⟨∑ l, (β l).natAbs, fun M hM => ?_⟩
  rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.MonomialBasisChange.prodUnitVars, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine prod_mem fun l _ => ?_
  have h1 : (β l).natAbs ≤ M :=
    (Finset.single_le_sum (f := fun l => (β l).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hM
  have h2 : 0 ≤ β l + M := by omega
  rw [← zpow_natCast (D.unitVar l) M, ← zpow_add₀ (D.unitVar_ne_zero l), ← Int.toNat_of_nonneg h2, zpow_natCast]
  exact pow_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.unitVar_mem_refinedBaseRing C₀ D l) _

theorem exists_mul_prodUnitVars_pow_mem_of_isUniformizerMultiple {γ : k} {a : Fin C₀.r ⊕ Fin jT → ℤ} (h : D.IsUniformizerMultiple γ a) :
    ∃ N : ℕ, ∀ M, N ≤ M → algebraMap k Ω γ * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim C₀.x T) a * D.prodUnitVars ^ M ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedBaseRing C₀ D := by
  obtain ⟨g, hg, e⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.exists_eq_varpi_mul_laurentMonomial_unitVar C₀ D h
  obtain ⟨N, hN⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.exists_laurentMonomial_unitVar_mul_pow_mem C₀ D (D.unitExponents a)
  refine ⟨N, fun M hM => ?_⟩
  rw [e, mul_assoc]
  refine mul_mem (mul_mem ?_ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.modelSubalgebra_le_refinedBaseRing C₀ D hg)) (hN M hM)
  exact (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedBaseRing C₀ D).algebraMap_mem (⟨D.ϖ, D.hϖ1.le⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))

variable (hF : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.IsFullCoordinatesAndVariables C₀ D)
include hF

theorem exists_mul_prodUnitVars_pow_mem_refinedBaseRing : ∀ g ∈ C₀.baseAlgebra, ∃ N : ℕ, ∀ M, N ≤ M → g * D.prodUnitVars ^ M ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedBaseRing C₀ D := by
  classical
  intro g hg
  induction hg using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with rfl | ⟨o, rfl⟩
    · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.complementCoord_eq_pi_mul_laurentMonomial C₀ T]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.exists_mul_prodUnitVars_pow_mem_of_isUniformizerMultiple C₀ D hF.x0
    · rcases o with i | j | l
      · have := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.exists_mul_prodUnitVars_pow_mem_of_isUniformizerMultiple C₀ D (hF.x i)
        rwa [map_one, one_mul, Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial_single] at this
      · exact ⟨0, fun M _ => mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.interiorCoord_mem_refinedBaseRing C₀ D j) (pow_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.prodUnitVars_mem_refinedBaseRing C₀ D) _)⟩
      · exact ⟨0, fun M _ => mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.residueCoord_mem_refinedBaseRing C₀ D l) (pow_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.prodUnitVars_mem_refinedBaseRing C₀ D) _)⟩
  | algebraMap r => exact ⟨0, fun M _ => mul_mem ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedBaseRing C₀ D).algebraMap_mem r) (pow_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.prodUnitVars_mem_refinedBaseRing C₀ D) _)⟩
  | add f f' _ _ ih ih' =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨N', hN'⟩ := ih'
    refine ⟨max N N', fun M hM => ?_⟩
    rw [add_mul]
    exact add_mem (hN M ((le_max_left _ _).trans hM)) (hN' M ((le_max_right _ _).trans hM))
  | mul f f' _ _ ih ih' =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨N', hN'⟩ := ih'
    refine ⟨N + N', fun M hM => ?_⟩
    have e : f * f' * D.prodUnitVars ^ M = (f * D.prodUnitVars ^ N) * (f' * D.prodUnitVars ^ (M - N)) := by
      have : M = N + (M - N) := by omega
      conv_lhs => rw [this, pow_add]
      ring
    rw [e]
    exact mul_mem (hN N le_rfl) (hN' _ (by omega))

section
variable {θ : Ω} {G : Polynomial Ω} (hstd : C₀.IsStandardEtalePresentation θ G)
include hstd

theorem exists_scaleRoots_prodUnitVars_pow_monic : ∃ N : ℕ, (Polynomial.scaleRoots G (D.prodUnitVars ^ N)).Monic ∧
    (∀ n, (Polynomial.scaleRoots G (D.prodUnitVars ^ N)).coeff n ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedBaseRing C₀ D) ∧
    (Polynomial.scaleRoots G (D.prodUnitVars ^ N)).eval (D.prodUnitVars ^ N * θ) = 0 ∧
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω ((Polynomial.derivative (Polynomial.scaleRoots G (D.prodUnitVars ^ N))).eval (D.prodUnitVars ^ N * θ)) = 1 := by
  classical
  choose Nf hNf using fun n => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.exists_mul_prodUnitVars_pow_mem_refinedBaseRing C₀ D hF (G.coeff n) (hstd.2.1 n)
  set N := ∑ n ∈ Finset.range (G.natDegree + 1), Nf n with hN
  have hs1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (D.prodUnitVars ^ N) = 1 := by rw [map_pow, D.valuation_prodUnitVars, one_pow]
  refine ⟨N, (Polynomial.monic_scaleRoots_iff _).2 hstd.1, fun n => ?_, ?_, ?_⟩
  · rw [Polynomial.coeff_scaleRoots, ← pow_mul]
    rcases lt_trichotomy n G.natDegree with h | h | h
    · refine hNf n _ ?_
      have h1 : Nf n ≤ N :=
        Finset.single_le_sum (f := Nf) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
      exact h1.trans (Nat.le_mul_of_pos_right _ (by omega))
    · rw [h, Nat.sub_self, mul_zero, pow_zero, mul_one, hstd.1.coeff_natDegree]; exact one_mem _
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h, zero_mul]; exact zero_mem _
  · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.scaleRoots_eval_mul, hstd.2.2.2.1, mul_zero]
  · have h := congrArg (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.derivative_scaleRoots_eval_mul G (D.prodUnitVars ^ N) θ)
    rwa [map_mul, map_mul, map_pow _ (D.prodUnitVars ^ N), hs1, one_mul, one_pow, one_mul, hstd.2.2.2.2.1] at h

omit hF in
theorem adjoinParams_eq_adjoin_insert_refinedCoordinates (N : ℕ) (L : IntermediateField k (Ω)) (hL : L = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) :
    L = adjoin k (insert (D.prodUnitVars ^ N * θ) (range (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedCoordinates C₀ D))) := by
  classical
  subst hL
  set E := adjoin k (insert (D.prodUnitVars ^ N * θ) (range (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedCoordinates C₀ D)))
  have hE : ∀ o, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedCoordinates C₀ D o ∈ E := fun o => subset_adjoin k _ (Or.inr ⟨o, rfl⟩)
  have hx' : ∀ j, D.boundaryVar j ∈ E := fun j => hE (Sum.inl j)
  have hζ : ∀ l, D.unitVar l ∈ E := fun l => by
    have := hE (Sum.inr (Sum.inr (Fin.natAdd C₀.s l)))
    simpa [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedCoordinates, Fin.append_right] using this
  have hZ : D.prodUnitVars ∈ E := prod_mem fun l _ => hζ l
  have hmon : ∀ a, Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim C₀.x T) a ∈ E := fun a => by
    rw [D.laurentMonomial_eq a]
    exact mul_mem (mul_mem (E.algebraMap_mem _) (prod_mem fun j _ => zpow_mem (hx' j) _))
      (prod_mem fun l _ => zpow_mem (hζ l) _)
  have hθ : θ ∈ E := by
    have h1 : D.prodUnitVars ^ N * θ ∈ E := subset_adjoin k _ (mem_insert _ _)
    have h2 : θ = (D.prodUnitVars ^ N)⁻¹ * (D.prodUnitVars ^ N * θ) := by
      rw [inv_mul_cancel_left₀ (pow_ne_zero _ D.prodUnitVars_ne_zero)]
    rw [h2]; exact mul_mem (inv_mem (pow_mem hZ _)) h1
  have hK0 : ∀ y ∈ K₀, y ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T := fun y hy => (le_sup_left : K₀ ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) hy
  have hR : ∀ y ∈ C₀.R, y ∈ K₀ := fun y hy => C₀.mem_field_of_mem_ring hy
  have huL : ∀ o, Sum.elim C₀.x T o ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T := by
    rintro (i | m)
    · exact hK0 _ (hR _ (C₀.x_mem i).1)
    · exact (le_sup_right : adjoin k (range T) ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) (subset_adjoin k _ ⟨m, rfl⟩)
  apply le_antisymm
  · refine sup_le (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.le_of_isStandardEtalePresentation_of_coord_mem C₀ hstd hθ ?_) (adjoin_le_iff.2 ?_)
    · rintro (i | j | l)
      · have := hmon (Pi.single (Sum.inl i) 1); rwa [Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial_single] at this
      · have := hE (Sum.inr (Sum.inl j)); simpa [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedCoordinates, Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart.coord] using this
      · have := hE (Sum.inr (Sum.inr (Fin.castAdd D.c' l))); simpa [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedCoordinates, Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart.coord, Fin.append_left] using this
    · rintro _ ⟨m, rfl⟩
      have := hmon (Pi.single (Sum.inr m) 1); rwa [Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial_single] at this
  · refine adjoin_le_iff.2 ?_
    rintro _ (rfl | ⟨o, rfl⟩)
    · exact mul_mem (pow_mem (prod_mem fun l _ => D.unitVar_mem huL l) _) (hK0 _ (hR _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.mem_ring_of_isStandardEtalePresentation C₀ hstd)))
    · rcases o with j | j | l
      · exact D.boundaryVar_mem huL j
      · exact hK0 _ (hR _ (C₀.y_mem j).1)
      · simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedCoordinates, Sum.elim_inr]
        refine Fin.addCases (fun l => ?_) (fun l => ?_) l
        · rw [Fin.append_left]; exact hK0 _ (hR _ (C₀.W_mem l))
        · rw [Fin.append_right]; exact D.unitVar_mem huL l

end

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement
