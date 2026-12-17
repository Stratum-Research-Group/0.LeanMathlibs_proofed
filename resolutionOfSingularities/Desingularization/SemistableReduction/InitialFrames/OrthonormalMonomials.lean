import Desingularization.SemistableReduction.InitialFrames.PointSpan
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs.MaximalIsometricGraphs

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : PowerSeriesModel p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E} {M : IntermediateField k K}

def MonomialsOrthonormal (L : FieldTower S₀ hj w₀ E) {s : ℕ} (y : Fin s → E.Q) : Prop :=
  ∀ G : MvPolynomial (Fin s) E.Q, (∀ I, G.coeff I ∈ L.K') → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval y G‖

def ExistsOrthonormalFamily (L : FieldTower S₀ hj w₀ E) (M : IntermediateField k K) (s : ℕ) : Prop :=
  ∃ y : Fin s → E.Q, (∀ l, MemPointSpan L M (y l)) ∧ (∀ l, ‖y l‖ ≤ 1) ∧ MonomialsOrthonormal L y

theorem existsOrthonormalFamily_zero : ExistsOrthonormalFamily L M 0 := by
  refine ⟨Fin.elim0, fun l => l.elim0, fun l => l.elim0, fun G _ I => ?_⟩
  have hI : I = 0 := Subsingleton.elim _ _
  subst hI
  rw [MvPolynomial.eval_eq]
  by_cases h0 : G.coeff 0 = 0
  · rw [h0, norm_zero]; exact norm_nonneg _
  have hs : G.support = {0} := by
    ext x; rw [Subsingleton.elim x 0]; simp [h0]
  rw [hs, Finset.sum_singleton]; simp

noncomputable abbrev residueBaseField (L : FieldTower S₀ hj w₀ E) : Subfield (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) := residueSubfield L.K'.subtype

theorem isAlgebraic_residue_of_not_existsOrthonormalFamily {s : ℕ} {y : Fin s → E.Q}
    (hAI : AlgebraicIndependent (residueBaseField L) (fun l => residue (y l)))
    (hon : ∀ y' : Fin (s + 1) → E.Q, (∀ l, ‖y' l‖ ≤ 1) →
      AlgebraicIndependent (residueBaseField L) (fun l => residue (y' l)) → MonomialsOrthonormal L y')
    (hyW : ∀ l, MemPointSpan L M (y l)) (hy : ∀ l, ‖y l‖ ≤ 1) (hmax : ¬ ExistsOrthonormalFamily L M (s + 1))
    {z : E.Q} (hz : MemPointSpan L M z) (hz1 : ‖z‖ ≤ 1) :
    IsAlgebraic (Algebra.adjoin (residueBaseField L) (Set.range fun l => residue (y l))) (residue z) := by
  by_contra hT
  apply hmax
  have h2 : AlgebraicIndependent (residueBaseField L) (fun o : Option (Fin s) => o.elim (residue z) fun l => residue (y l)) :=
    AlgebraicIndependent.option_iff.2 ⟨hAI, hT⟩
  set y' : Fin (s + 1) → E.Q := Fin.snoc y z
  have hres : (fun l => residue (y' l)) =
      (fun o : Option (Fin s) => o.elim (residue z) fun l => residue (y l)) ∘ finSuccEquiv' (Fin.last s) := by
    funext l
    refine Fin.lastCases ?_ (fun i => ?_) l
    · simp [y', finSuccEquiv'_at]
    · simp [y', finSuccEquiv'_last_apply_castSucc]
  have h3 : AlgebraicIndependent (residueBaseField L) (fun l => residue (y' l)) := by
    rw [hres]; exact h2.comp _ (finSuccEquiv' (Fin.last s)).injective
  have hy' : ∀ l, ‖y' l‖ ≤ 1 := fun l => Fin.lastCases (by simpa [y'] using hz1)
    (fun i => by simpa [y'] using hy i) l
  refine ⟨y', fun l => Fin.lastCases (by simpa [y'] using hz) (fun i => by simpa [y'] using hyW i) l,
    hy', hon y' hy' h3⟩
end
end Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies
