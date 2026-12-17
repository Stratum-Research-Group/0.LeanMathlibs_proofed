import Desingularization.SemistableReduction.DerivationLifting.SpanOverSubfield
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.PolydiscHull
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

lemma constantCoeff_subst {c : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hc : ∀ l, constantCoeff (c l) = 0) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) :
    constantCoeff (subst c f) = constantCoeff f := by
  have hs : HasSubst c := hasSubst_of_constantCoeff_zero hc
  have h1 : subst c f = C (constantCoeff f) + subst c (f - C (constantCoeff f)) := by
    rw [← coe_substAlgHom hs, map_sub, coe_substAlgHom hs, subst_C]; ring
  have h2 := constantCoeff_subst_eq_zero hs hc (f := f - C (constantCoeff f)) (by simp)
  rw [h1, map_add, h2]; simp

lemma subst_X (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) : subst (fun l => (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)) f = f := by
  rw [show (fun l => (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)) = X from rfl, subst_self]; rfl

lemma subst_subst_of_inverse {c d : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hc : ∀ l, constantCoeff (c l) = 0)
    (hd : ∀ l, constantCoeff (d l) = 0) (h : ∀ l, subst d (c l) = X l) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) :
    subst d (subst c f) = f := by
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hc) (hasSubst_of_constantCoeff_zero hd),
    show (fun s => subst d (c s)) = fun l => (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) from funext h, subst_X]

lemma exists_subst_inverse [CompleteSpace P] {c : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hc : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism c) (h0 : ∀ l, constantCoeff (c l) = 0) :
    ∃ d : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P, (∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (d l) ∧ constantCoeff (d l) = 0) ∧
      (∀ l, subst c (d l) = X l) ∧ ∀ l, subst d (c l) = X l := by
  obtain ⟨σ', hσ', h1, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hc
  have hd0 : ∀ l, constantCoeff (σ' l) = 0 := fun l => by
    have := congrArg constantCoeff (h1 l)
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst h0, constantCoeff_subst h0] at this
    simpa using this
  refine ⟨σ', fun l => ⟨(hσ'.1 l).1, hd0 l⟩, fun l => ?_, fun l => ?_⟩
  · rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst h0]; exact h1 l
  · rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hd0]; exact h2 l

lemma isBdd_aeval {y : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hy : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (y l)) (G : MvPolynomial (Fin m) P) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (MvPolynomial.aeval y G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simpa [MvPowerSeries.algebraMap_apply] using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C a
  | add p q hp hq => rw [map_add]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add hp hq
  | mul_X p l hp => rw [map_mul, MvPolynomial.aeval_X]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hp ⟨1, hy l⟩

lemma norm_coeff_le_supN_aeval_subst_of_inverse {c d z : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hc : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c l) ∧ constantCoeff (c l) = 0)
    (hd : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (d l) ∧ constantCoeff (d l) = 0) (hcd : ∀ l, subst c (d l) = X l)
    (hz : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (z l))
    (hind : ∀ (G : MvPolynomial (Fin m) P) I, ∃ I', ‖G.coeff I‖ ≤ ‖coeff I' (MvPolynomial.aeval z G)‖) :
    (∀ l, CoeffsNormLeOne (subst d (z l))) ∧ ∀ (G : MvPolynomial (Fin m) P) I,
      ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval (fun l => subst d (z l)) G) := by
  have hyI : ∀ l, CoeffsNormLeOne (subst d (z l)) := fun l I => by
    obtain ⟨d', hd'⟩ := FiberSystemRenaming.exists_norm_coeff_subst_le (fun s => (hd s).2) (fun s => (hd s).1) (z l) I
    exact hd'.trans (hz l d')
  refine ⟨hyI, fun G I => ?_⟩
  obtain ⟨I', hI'⟩ := hind G I
  have hsc : HasSubst c := hasSubst_of_constantCoeff_zero fun l => (hc l).2
  have hzc : z = fun l => subst c (subst d (z l)) := funext fun l =>
    (subst_subst_of_inverse (fun s => (hd s).2) (fun s => (hc s).2) hcd (z l)).symm
  have hag : MvPolynomial.aeval z G = subst c (MvPolynomial.aeval (fun l => subst d (z l)) G) := by
    conv_lhs => rw [hzc]
    rw [← coe_substAlgHom hsc]
    exact (DFunLike.congr_fun (MvPolynomial.comp_aeval (R := P) (substAlgHom hsc)
      (f := fun l => subst d (z l))) G).symm
  rw [hag] at hI'
  obtain ⟨d', hd'⟩ := FiberSystemRenaming.exists_norm_coeff_subst_le (fun s => (hc s).2) (fun s => (hc s).1)
    (MvPolynomial.aeval (fun l => subst d (z l)) G) I'
  exact hI'.trans (hd'.trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (isBdd_aeval hyI _) d'))

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.PolydiscHull
