import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.WeightedElements
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerInduction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics.MaximalImmediateExtension

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : ChartPredatum p ι t j} {hj : j ≤ n} {w₀ : Fin j → series j P}
  {E : FieldExtensionData k P} {L : FieldTower S₀ hj w₀ E} {M : IntermediateField k K}

def IntegersOfCompositum (L : FieldTower S₀ hj w₀ E) {s : ℕ} (y : Fin s → E.Q) : Prop :=
  ∀ G : MvPolynomial (Fin s) E.Q, (∀ I, G.coeff I ∈ L.K') → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval y G‖

def IsAdmissible (L : FieldTower S₀ hj w₀ E) (M : IntermediateField k K) (s : ℕ) : Prop :=
  ∃ y : Fin s → E.Q, (∀ l, IsOfWeight L M (y l)) ∧ (∀ l, ‖y l‖ ≤ 1) ∧ IntegersOfCompositum L y

theorem isAdmissible_zero : IsAdmissible L M 0 := by
  refine ⟨Fin.elim0, fun l => l.elim0, fun l => l.elim0, fun G _ I => ?_⟩
  have hI : I = 0 := Subsingleton.elim _ _
  subst hI
  rw [MvPolynomial.eval_eq]
  by_cases h0 : G.coeff 0 = 0
  · rw [h0, norm_zero]; exact norm_nonneg _
  have hs : G.support = {0} := by
    ext x; rw [Subsingleton.elim x 0]; simp [h0]
  rw [hs, Finset.sum_singleton]; simp

noncomputable abbrev compositum (L : FieldTower S₀ hj w₀ E) : Subfield (residue E.Q) := coefficientField L.K'.subtype

theorem isAlgebraic_of_isMaximal {s : ℕ} {y : Fin s → E.Q}
    (hAI : AlgebraicIndependent (compositum L) (fun l => residuePolynomial (y l)))
    (hon : ∀ y' : Fin (s + 1) → E.Q, (∀ l, ‖y' l‖ ≤ 1) →
      AlgebraicIndependent (compositum L) (fun l => residuePolynomial (y' l)) → IntegersOfCompositum L y')
    (hyW : ∀ l, IsOfWeight L M (y l)) (hy : ∀ l, ‖y l‖ ≤ 1) (hmax : ¬ IsAdmissible L M (s + 1))
    {z : E.Q} (hz : IsOfWeight L M z) (hz1 : ‖z‖ ≤ 1) :
    IsAlgebraic (Algebra.adjoin (compositum L) (Set.range fun l => residuePolynomial (y l))) (residuePolynomial z) := by
  by_contra hT
  apply hmax
  have h2 : AlgebraicIndependent (compositum L) (fun o : Option (Fin s) => o.elim (residuePolynomial z) fun l => residuePolynomial (y l)) :=
    AlgebraicIndependent.option_iff.2 ⟨hAI, hT⟩
  set y' : Fin (s + 1) → E.Q := Fin.snoc y z
  have hres : (fun l => residuePolynomial (y' l)) =
      (fun o : Option (Fin s) => o.elim (residuePolynomial z) fun l => residuePolynomial (y l)) ∘ finSuccEquiv' (Fin.last s) := by
    funext l
    refine Fin.lastCases ?_ (fun i => ?_) l
    · simp [y', finSuccEquiv'_at]
    · simp [y', finSuccEquiv'_last_apply_castSucc]
  have h3 : AlgebraicIndependent (compositum L) (fun l => residuePolynomial (y' l)) := by
    rw [hres]; exact h2.comp _ (finSuccEquiv' (Fin.last s)).injective
  have hy' : ∀ l, ‖y' l‖ ≤ 1 := fun l => Fin.lastCases (by simpa [y'] using hz1)
    (fun i => by simpa [y'] using hy i) l
  refine ⟨y', fun l => Fin.lastCases (by simpa [y'] using hz) (fun i => by simpa [y'] using hyW i) l,
    hy', hon y' hy' h3⟩
end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerInduction
