import Desingularization.LogResolution.OrthonormalFrames.CoeffsInUnitBall
import Desingularization.LogResolution.OrthonormalFrames.OrthonormalExpansionNormBound
import Desingularization.LogResolution.OrthonormalFrames.AdjoinImageIntegrality
import Desingularization.LogResolution.AdditivePolynomials.RestrictedSeriesEvaluation
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

namespace LiftedTaylor
section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E} {Y : TaylorData L}

theorem liftedTaylor_prod_pow (Z : Y.OriginHull) {s : ℕ} (y : Fin s → E.Q) (hy : ∀ l, y l ∈ L.KK) (J : Fin s →₀ ℕ) :
    liftedTaylor Z ⟨∏ i ∈ J.support, y i ^ J i, prod_mem fun i _ => pow_mem (hy i) _⟩ =
      ∏ i ∈ J.support, liftedTaylor Z ⟨y i, hy i⟩ ^ J i := by
  have e : (⟨∏ i ∈ J.support, y i ^ J i, prod_mem fun i _ => pow_mem (hy i) _⟩ : L.KK) =
      ∏ i ∈ J.support, (⟨y i, hy i⟩ : L.KK) ^ J i := by
    apply Subtype.ext; simp
  rw [e, ← liftedTaylorHom_apply, map_prod]
  simp only [map_pow, liftedTaylorHom_apply]

theorem aeval_liftedTaylor_eq_sum (Z : Y.OriginHull) {s : ℕ} (y : Fin s → E.Q) (hy : ∀ l, y l ∈ L.KK)
    (G : MvPolynomial (Fin s) E.Q) :
    MvPolynomial.aeval (fun l => liftedTaylor Z ⟨y l, hy l⟩) G =
      ∑ J ∈ G.support, G.coeff J •
        liftedTaylor Z ⟨∏ i ∈ J.support, y i ^ J i, prod_mem fun i _ => pow_mem (hy i) _⟩ := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [liftedTaylor_prod_pow, smul_eq_C_mul, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply]

theorem isRestricted_liftedTaylor (Z : Y.OriginHull) {x : E.Q} (hx : InSpanOfImage L Y.S.M x) (hK : x ∈ L.KK) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (liftedTaylor Z ⟨x, hK⟩) := by
  obtain ⟨r, a, g, ha, hxe⟩ := hx
  rw [liftedTaylor_eq_sum_smul_expansion Z a (fun i => baseField_le_firstVarsField L (ha i)) (fun i => (g i : K)) ⟨x, hK⟩ hxe]
  exact Desingularization.LogResolution.AnalyticFrames.GenericExpansion.isRestricted_sum _ _ fun i _ =>
    Desingularization.LogResolution.AnalyticFrames.GenericExpansion.isRestricted_smul _ (Z.H.restr _)

theorem isRestricted_aeval_liftedTaylor (Z : Y.OriginHull) {s : ℕ} (y : Fin s → E.Q) (hyW : ∀ l, InSpanOfImage L Y.S.M (y l))
    (G : MvPolynomial (Fin s) E.Q) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (MvPolynomial.aeval (fun l => liftedTaylor Z ⟨y l, mem_completeField_of_inSpanOfImage Y (hyW l)⟩) G) := by
  rw [aeval_liftedTaylor_eq_sum Z y (fun l => mem_completeField_of_inSpanOfImage Y (hyW l)) G]
  exact Desingularization.LogResolution.AnalyticFrames.GenericExpansion.isRestricted_sum _ _ fun J _ => Desingularization.LogResolution.AnalyticFrames.GenericExpansion.isRestricted_smul _
    (isRestricted_liftedTaylor Z (InSpanOfImage.prod _ _ fun i _ => (hyW i).pow _) _)

theorem norm_coeff_le_supNorm_aeval_liftedTaylor [Fact p.Prime] [CharP k p] (hJ : Y.SmoothModelHull) (Z : Y.OriginHull)
    (hv : ∀ r : ℝ, 0 < r → ∃ c ∈ L.K', ‖c‖ = r) {s : ℕ} (y : Fin s → E.Q)
    (hyW : ∀ l, InSpanOfImage L Y.S.M (y l)) (hy : ∀ l, ‖y l‖ ≤ 1) (hON : MonomialsOrthonormal L y)
    (G : MvPolynomial (Fin s) E.Q) (I : Fin s →₀ ℕ) :
    ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval (fun l => liftedTaylor Z ⟨y l, mem_completeField_of_inSpanOfImage Y (hyW l)⟩) G) := by
  classical
  by_cases hI : I ∈ G.support
  swap
  · rw [MvPolynomial.notMem_support_iff.mp hI, norm_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _
  let e := G.support.equivFin
  let Jb : Fin G.support.card → (Fin s →₀ ℕ) := fun b => (e.symm b : Fin s →₀ ℕ)
  have hJinj : Function.Injective Jb := fun a b h => e.symm.injective (Subtype.ext h)
  have hmW : ∀ J : Fin s →₀ ℕ, InSpanOfImage L Y.S.M (∏ i ∈ J.support, y i ^ J i) :=
    fun J => InSpanOfImage.prod _ _ fun i _ => (hyW i).pow _
  obtain ⟨r, A, g, hA, hrep⟩ := exists_common_pointEmbedding_combination _ (fun b => ∏ i ∈ (Jb b).support, y i ^ (Jb b) i)
    fun b => hmW _
  have hAj : ∀ b l, A b l ∈ L.Kj := fun b l => baseField_le_firstVarsField L (hA b l)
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
    have := norm_coeff_le_norm_eval_of_mem_firstVarsField hv y hy hON G' (fun J => by
      rw [hc]; exact sum_mem fun b _ => by split_ifs; exacts [hy' b, L.Kj.zero_mem]) (Jb a)
    rwa [hca, hev] at this
  have key := norm_le_supNorm_sum_smul_expansion_of_orthonormal hJ Z hv g A hAj hONb (fun b => G.coeff (Jb b)) (e ⟨I, hI⟩)
  have hJI : Jb (e ⟨I, hI⟩) = I := by simp [Jb]
  rw [hJI] at key
  refine key.trans (le_of_eq ?_)
  congr 1
  rw [aeval_liftedTaylor_eq_sum Z y (fun l => mem_completeField_of_inSpanOfImage Y (hyW l)) G]
  have hth : ∀ b, ∑ l, A b l • Z.H.ex ⟨(g l : K), trivial⟩ =
      liftedTaylor Z ⟨∏ i ∈ (Jb b).support, y i ^ (Jb b) i,
        prod_mem fun i _ => pow_mem (mem_completeField_of_inSpanOfImage Y (hyW i)) _⟩ := fun b =>
    (liftedTaylor_eq_sum_smul_expansion Z (A b) (hAj b) (fun l => (g l : K)) _ (hrep b)).symm
  simp only [hth]
  rw [← Finset.sum_coe_sort G.support]
  exact Fintype.sum_equiv e.symm _ _ (fun b => rfl)

theorem algebraicIndependent_reduction_liftedTaylor [Fact p.Prime] [CharP k p] (hJ : Y.SmoothModelHull) (Z : Y.OriginHull)
    (hv : ∀ r : ℝ, 0 < r → ∃ c ∈ L.K', ‖c‖ = r) {s : ℕ} (y : Fin s → E.Q)
    (hyW : ∀ l, InSpanOfImage L Y.S.M (y l)) (hy : ∀ l, ‖y l‖ ≤ 1) (hON : MonomialsOrthonormal L y) :
    AlgebraicIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) (fun l => reduction (liftedTaylor Z ⟨y l, mem_completeField_of_inSpanOfImage Y (hyW l)⟩)) := by
  classical
  rw [algebraicIndependent_iff]
  intro Pp hP
  by_contra hP0
  obtain ⟨I0, hI0⟩ := MvPolynomial.ne_zero_iff.1 hP0
  choose lf hlf1 hlf2 using fun r : Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q => exists_residue_eq r
  let G : MvPolynomial (Fin s) E.Q := ∑ d ∈ Pp.support, MvPolynomial.monomial d (lf (Pp.coeff d))
  have hGc : ∀ d, G.coeff d = if d ∈ Pp.support then lf (Pp.coeff d) else 0 := fun d => by
    simp only [G, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  have hG1 : ∀ d, ‖G.coeff d‖ ≤ 1 := fun d => by
    rw [hGc]; split_ifs
    · exact hlf1 _
    · simp
  have hGP : ∀ d, Pp.coeff d = residue (G.coeff d) := fun d => by
    rw [hGc]; split_ifs with h
    · exact (hlf2 _).symm
    · rw [residue_zero]; exact MvPolynomial.notMem_support_iff.mp h
  have hθ : ∀ l, CoeffsInUnitBall (liftedTaylor Z ⟨y l, mem_completeField_of_inSpanOfImage Y (hyW l)⟩) := fun l I =>
    (norm_coeff_liftedTaylor_le Z _ I).trans (hy l)
  obtain ⟨hFi, hFr⟩ := reduction_aeval _ hθ G hG1 Pp hGP
  have hlt := (reduction_eq_zero_iff hFi).1 (hFr.trans hP)
  have hlb := norm_coeff_le_supNorm_aeval_liftedTaylor hJ Z hv y hyW hy hON G I0
  have hn1 : ‖G.coeff I0‖ = 1 := norm_eq_one_of_residue_ne_zero (hG1 I0) (by rw [← hGP]; exact hI0)
  rw [hn1] at hlb
  by_cases hF0 : MvPolynomial.aeval (fun l => liftedTaylor Z ⟨y l, mem_completeField_of_inSpanOfImage Y (hyW l)⟩) G = 0
  · rw [hF0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero] at hlb; linarith
  obtain ⟨I, hI⟩ := Desingularization.LogResolution.AnalyticFrames.GenericExpansion.exists_norm_coeff_eq_supNorm (isRestricted_aeval_liftedTaylor Z y hyW G) hF0
  linarith [hlt I]
end
end LiftedTaylor
end Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies
