import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.IntegralityCondition
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.NormLowerBound
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.WeightedAlgebra
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.RestrictedSeriesEvaluation
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerInduction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics.MaximalImmediateExtension

namespace RestrictedIntegrality
section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : ChartPredatum p ι t j} {hj : j ≤ n} {w₀ : Fin j → series j P}
  {E : FieldExtensionData k P} {L : FieldTower S₀ hj w₀ E} {Y : TowerLayer L}

theorem monotone (Z : Y.BaseHull) {s : ℕ} (y : Fin s → E.Q) (hy : ∀ l, y l ∈ L.KK) (J : Fin s →₀ ℕ) :
    theta Z ⟨∏ i ∈ J.support, y i ^ J i, prod_mem fun i _ => pow_mem (hy i) _⟩ =
      ∏ i ∈ J.support, theta Z ⟨y i, hy i⟩ ^ J i := by
  have e : (⟨∏ i ∈ J.support, y i ^ J i, prod_mem fun i _ => pow_mem (hy i) _⟩ : L.KK) =
      ∏ i ∈ J.support, (⟨y i, hy i⟩ : L.KK) ^ J i := by
    apply Subtype.ext
    simp
  rw [e, ← thetaHom_apply, map_prod]
  simp only [map_pow, thetaHom_apply]

theorem aeval_eq_eval (Z : Y.BaseHull) {s : ℕ} (y : Fin s → E.Q) (hy : ∀ l, y l ∈ L.KK)
    (G : MvPolynomial (Fin s) E.Q) :
    MvPolynomial.aeval (fun l => theta Z ⟨y l, hy l⟩) G =
      ∑ J ∈ G.support, G.coeff J •
        theta Z ⟨∏ i ∈ J.support, y i ^ J i, prod_mem fun i _ => pow_mem (hy i) _⟩ := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [monotone, smul_eq_C_mul, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply]

theorem restrict_eq (Z : Y.BaseHull) {x : E.Q} (hx : IsOfWeight L Y.S.M x) (hK : x ∈ L.KK) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (theta Z ⟨x, hK⟩) := by
  obtain ⟨r, a, g, ha, hxe⟩ := hx
  rw [isLinearMap_theta Z a (fun i => baseField_le_intermediateField L (ha i)) (fun i => (g i : K)) ⟨x, hK⟩ hxe]
  exact Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators.isRestricted_sum _ _ fun i _ =>
    Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators.isRestricted_smul _ (Z.H.restr _)

theorem aeval_restrict (Z : Y.BaseHull) {s : ℕ} (y : Fin s → E.Q) (hyW : ∀ l, IsOfWeight L Y.S.M (y l))
    (G : MvPolynomial (Fin s) E.Q) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (MvPolynomial.aeval (fun l => theta Z ⟨y l, mem_of_mem_subfield Y (hyW l)⟩) G) := by
  rw [aeval_eq_eval Z y (fun l => mem_of_mem_subfield Y (hyW l)) G]
  exact Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators.isRestricted_sum _ _ fun J _ => Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators.isRestricted_smul _
    (restrict_eq Z (IsOfWeight.prod _ _ fun i _ => (hyW i).pow _) _)

theorem le_of_monotone [Fact p.Prime] [CharP k p] (hJ : Y.IdealHull) (Z : Y.BaseHull)
    (hv : ∀ r : ℝ, 0 < r → ∃ c ∈ L.K', ‖c‖ = r) {s : ℕ} (y : Fin s → E.Q)
    (hyW : ∀ l, IsOfWeight L Y.S.M (y l)) (hy : ∀ l, ‖y l‖ ≤ 1) (hON : IntegersOfCompositum L y)
    (G : MvPolynomial (Fin s) E.Q) (I : Fin s →₀ ℕ) :
    ‖G.coeff I‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (MvPolynomial.aeval (fun l => theta Z ⟨y l, mem_of_mem_subfield Y (hyW l)⟩) G) := by
  classical
  by_cases hI : I ∈ G.support
  swap
  · rw [MvPolynomial.notMem_support_iff.mp hI, norm_zero]
    exact SeriesComposition.supNorm_nonneg _
  let e := G.support.equivFin
  let Jb : Fin G.support.card → (Fin s →₀ ℕ) := fun b => (e.symm b : Fin s →₀ ℕ)
  have hJinj : Function.Injective Jb := fun a b h => e.symm.injective (Subtype.ext h)
  have hmW : ∀ J : Fin s →₀ ℕ, IsOfWeight L Y.S.M (∏ i ∈ J.support, y i ^ J i) :=
    fun J => IsOfWeight.prod _ _ fun i _ => (hyW i).pow _
  obtain ⟨r, A, g, hA, hrep⟩ := merge_eq _ (fun b => ∏ i ∈ (Jb b).support, y i ^ (Jb b) i)
    fun b => hmW _
  have hAj : ∀ b l, A b l ∈ L.Kj := fun b l => baseField_le_intermediateField L (hA b l)
  have hONb : ∀ y' : Fin G.support.card → E.Q, (∀ b, y' b ∈ L.Kj) → ∀ a,
      ‖y' a‖ ≤ ‖∑ b, y' b * ∑ l, A b l * L.η (g l)‖ := by
    intro y' hy' a
    have hs : ∑ b, y' b * ∑ l, A b l * L.η (g l) =
        ∑ b, y' b * ∏ i ∈ (Jb b).support, y i ^ (Jb b) i :=
      Finset.sum_congr rfl fun b _ => by rw [← hrep b]
    rw [hs]
    let G' : MvPolynomial (Fin s) E.Q := ∑ b, MvPolynomial.monomial (Jb b) (y' b)
    have hc : ∀ J, G'.coeff J = ∑ b, if Jb b = J then y' b else 0 := fun J => by
      simp only [G', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    have hca : G'.coeff (Jb a) = y' a := by
      rw [hc, Finset.sum_eq_single a (fun b _ hb => if_neg (fun h => hb (hJinj h)))
        (fun h => absurd (Finset.mem_univ a) h), if_pos rfl]
    have hev : MvPolynomial.eval y G' = ∑ b, y' b * ∏ i ∈ (Jb b).support, y i ^ (Jb b) i := by
      simp only [G', map_sum, MvPolynomial.eval_monomial]; rfl
    have := exists_orthonormalBasis_intermediateField hv y hy hON G' (fun J => by
      rw [hc]; exact sum_mem fun b _ => by split_ifs; exacts [hy' b, L.Kj.zero_mem]) (Jb a)
    rwa [hca, hev] at this
  have key := norm_lower_bound hJ Z hv g A hAj hONb (fun b => G.coeff (Jb b)) (e ⟨I, hI⟩)
  have hJI : Jb (e ⟨I, hI⟩) = I := by simp [Jb]
  rw [hJI] at key
  refine key.trans (le_of_eq ?_)
  congr 1
  rw [aeval_eq_eval Z y (fun l => mem_of_mem_subfield Y (hyW l)) G]
  have hth : ∀ b, ∑ l, A b l • Z.H.ex ⟨(g l : K), trivial⟩ =
      theta Z ⟨∏ i ∈ (Jb b).support, y i ^ (Jb b) i,
        prod_mem fun i _ => pow_mem (mem_of_mem_subfield Y (hyW i)) _⟩ := fun b =>
    (isLinearMap_theta Z (A b) (hAj b) (fun l => (g l : K)) _ (hrep b)).symm
  simp only [hth]
  rw [← Finset.sum_coe_sort G.support]
  exact Fintype.sum_equiv e.symm _ _ (fun b => rfl)

theorem isAlgebraic_of_map [Fact p.Prime] [CharP k p] (hJ : Y.IdealHull) (Z : Y.BaseHull)
    (hv : ∀ r : ℝ, 0 < r → ∃ c ∈ L.K', ‖c‖ = r) {s : ℕ} (y : Fin s → E.Q)
    (hyW : ∀ l, IsOfWeight L Y.S.M (y l)) (hy : ∀ l, ‖y l‖ ≤ 1) (hON : IntegersOfCompositum L y) :
    AlgebraicIndependent (residue E.Q) (fun l => reduction (theta Z ⟨y l, mem_of_mem_subfield Y (hyW l)⟩)) := by
  classical
  rw [algebraicIndependent_iff]
  intro Pp hP
  by_contra hP0
  obtain ⟨I0, hI0⟩ := MvPolynomial.ne_zero_iff.1 hP0
  choose lf hlf1 hlf2 using fun r : residue E.Q => residue_surjective r
  let G : MvPolynomial (Fin s) E.Q := ∑ d ∈ Pp.support, MvPolynomial.monomial d (lf (Pp.coeff d))
  have hGc : ∀ d, G.coeff d = if d ∈ Pp.support then lf (Pp.coeff d) else 0 := fun d => by
    simp only [G, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  have hG1 : ∀ d, ‖G.coeff d‖ ≤ 1 := fun d => by
    rw [hGc]; split_ifs
    · exact hlf1 _
    · simp
  have hGP : ∀ d, Pp.coeff d = residuePolynomial (G.coeff d) := fun d => by
    rw [hGc]; split_ifs with h
    · exact (hlf2 _).symm
    · rw [residue_zero]; exact MvPolynomial.notMem_support_iff.mp h
  have hθ : ∀ l, IntegralityCondition (theta Z ⟨y l, mem_of_mem_subfield Y (hyW l)⟩) := fun l I =>
    (norm_coeff_theta_le Z _ I).trans (hy l)
  obtain ⟨hFi, hFr⟩ := map_aeval _ hθ G hG1 Pp hGP
  have hlt := (reduction_eq_zero_iff hFi).1 (hFr.trans hP)
  have hlb := le_of_monotone hJ Z hv y hyW hy hON G I0
  have hn1 : ‖G.coeff I0‖ = 1 := norm_eq_one_of_residue_ne_zero (hG1 I0) (by rw [← hGP]; exact hI0)
  rw [hn1] at hlb
  by_cases hF0 : MvPolynomial.aeval (fun l => theta Z ⟨y l, mem_of_mem_subfield Y (hyW l)⟩) G = 0
  · rw [hF0, SeriesComposition.supNorm_zero] at hlb; linarith
  obtain ⟨I, hI⟩ := Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators.exists_norm_eq_supNorm (aeval_restrict Z y hyW G) hF0
  linarith [hlt I]
end
end RestrictedIntegrality
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerInduction
