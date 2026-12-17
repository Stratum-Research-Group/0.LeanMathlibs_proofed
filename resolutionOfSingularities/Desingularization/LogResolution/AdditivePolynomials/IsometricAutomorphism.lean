import Desingularization.MathlibCompat.RingHom
import Desingularization.LogResolution.AdditivePolynomials.SmallEvaluationIdeal
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}

structure IsometricAutomorphismData (U : FramedSeriesSetting k p η j) (E : Type u) [Field E] (red : U.O → E) (φ₂ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E) where
  H : U.OO ≃+* U.OO
  iso : ∀ f, ‖H f‖ = ‖f‖
  Θ : Matrix (Fin U.M) (Fin U.M) (integralSubring U)
  hΘ : ∀ a, H (U.jA (framePoint U a)) = ∑ l, U.jO (Θ a l) * U.jA (framePoint U l)
  cc : coeffValuationSubring U.K' → integralSubring U
  hcc : ∀ a, U.jO (cc a) = H (U.jO (U.taylor (a : U.K')))
  hcc_red : ∀ a, red (cc a) = φ₂ (IsLocalRing.residue _ a)

variable {U : FramedSeriesSetting k p η j} {E : Type u} [Field E] {red : U.O → E} {φ₂ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E}
  (Dh : IsometricAutomorphismData U E red φ₂)

def IsometricAutomorphismData.residueMatrix : Matrix (Fin U.M) (Fin U.M) E := Matrix.of fun a l => red (Dh.Θ a l)

variable (hred : IsReductionHomOnIntegral U red) (φ₁ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E) (hL : EvalSmallIffMemMapIdeal U red φ₁)
include hred hL

lemma IsometricAutomorphismData.eval₂_substitutedPolynomial (Y : MvPolynomial (Fin U.M) (coeffValuationSubring U.K')) :
    eval₂ (U.jO.comp (integralSubring U).subtype) (fun a => U.jA (framePoint U a)) (substitutedPolynomial Dh.Θ Dh.cc Y) = Dh.H (U.jA (evalFrame U Y)) :=
  Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.eval₂_substitutedPolynomial Dh.H Dh.Θ Dh.cc Dh.hΘ Dh.hcc Y

lemma IsometricAutomorphismData.map_reductionHom_eq_linearSubst_residueMatrix (Y : MvPolynomial (Fin U.M) (coeffValuationSubring U.K')) :
    map (reductionHom hred) (substitutedPolynomial Dh.Θ Dh.cc Y) = linearSubst Dh.residueMatrix (map φ₂ (reduceCoeffs U.K' Y)) :=
  map_reductionHom_eq_linearSubst_of_residue Dh.Θ Dh.cc hred φ₂ Dh.hcc_red Y

theorem IsometricAutomorphismData.linearSubst_map_mem_map_ideal (hI : IsReductionKernelIdeal U.K' U.x U.I) (G : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) (hG : G ∈ U.I) :
    linearSubst Dh.residueMatrix (map φ₂ G) ∈ U.I.map (map φ₁) := by
  obtain ⟨G', hR, hlt⟩ := (hI.2 G).1 hG
  obtain ⟨Y, rfl, rfl⟩ := exists_reduceCoeffs_eq_of_isReduction U.K' hR
  rw [← Dh.map_reductionHom_eq_linearSubst_residueMatrix hred φ₁ hL, ← norm_eval₂_frame_lt_one_iff_mem_map_residueIdeal hred φ₁ hL, Dh.eval₂_substitutedPolynomial hred φ₁ hL, Dh.iso]
  refine (norm_ofAdjoinRange_le U _).trans_lt ?_
  rw [coe_evalFrame, evalIntegral_eq_evalCoeffField]; exact hlt
end
section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j} {E : Type u} [Field E] {red : U.O → E} {φ₂ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E}
  (Dh : IsometricAutomorphismData U E red φ₂) (hred : IsReductionHomOnIntegral U red) (φ₁ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E) (hL : EvalSmallIffMemMapIdeal U red φ₁)
  (hφ : ∀ a : coeffValuationSubring U.K', φ₁ (IsLocalRing.residue _ a) = red (U.taylor (a : U.K')))
  {CC : Subring P} (hCCA : CC ≤ U.AA) {Cb : Subalgebra (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') (MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K'))}
  (hCbI : ∀ G ∈ U.I, G ∈ Cb)
  (hCbL : ∀ Gb ∈ Cb, ∃ Y : MvPolynomial (Fin U.M) (coeffValuationSubring U.K'), reduceCoeffs U.K' Y = Gb ∧ ∃ y ∈ CC,
    ‖evalIntegral U.K' U.x Y - y‖ < 1)
  (hcl : ∀ z ∈ CC, ‖z‖ ≤ 1 → ∃ W ∈ Cb, IsCongrLiftModIdeal U.K' U.x U.I z W)
  (hstab : U.StabilizesSubringUnitBall CC Dh.H)
include hred hL hφ hCCA hCbI hCbL hcl hstab

theorem IsometricAutomorphismData.linearSubst_map_mem_span_image (hI : IsReductionKernelIdeal U.K' U.x U.I) (W : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) (hW : W ∈ Cb) :
    linearSubst Dh.residueMatrix (map φ₂ W) ∈ Submodule.span E (map φ₁ '' (Cb : Set _)) := by
  obtain ⟨Y, rfl, y, hyC, hy⟩ := hCbL W hW
  have hy1 : ‖y‖ ≤ 1 := by
    have : y = evalIntegral U.K' U.x Y - (evalIntegral U.K' U.x Y - y) := by ring
    rw [this]; exact norm_sub_le_one (norm_evalIntegral_le_one U.K' hI.1 Y) hy.le
  obtain ⟨s, c, m, hcm, hlt⟩ := hstab ⟨y, hCCA hyC⟩ hyC hy1
  choose Wk hWk hRk using fun i => hcl (m i) (hcm i).2.1 (hcm i).2.2
  choose Yk hYk1 hYk2 using fun i => (hRk i).2
  let cI : Fin s → integralSubring U := fun i => ⟨c i, (hcm i).1⟩
  let T : MvPolynomial (Fin U.M) (integralSubring U) :=
    substitutedPolynomial Dh.Θ Dh.cc Y - ∑ i, C (cI i) * map (integralTaylorHom U) (Yk i)
  have hT : ‖eval₂ (U.jO.comp (integralSubring U).subtype) (fun a => U.jA (framePoint U a)) T‖ < 1 := by
    simp only [T, eval₂_sub, eval₂_sum, eval₂_mul, eval₂_C, Dh.eval₂_substitutedPolynomial hred φ₁ hL, eval₂_map_integralTaylorHom]
    refine norm_sub_sum_lt_one_of_congr Dh.H Dh.iso cI ⟨y, hCCA hyC⟩ (evalFrame U Y) m (fun i => evalFrame U (Yk i)) ?_ (fun i => ?_) hlt
    · push_cast; rw [coe_evalFrame, norm_sub_rev]; exact hy
    · push_cast; rw [coe_evalFrame, norm_sub_rev]; exact hYk1 i
  have hmem := (norm_eval₂_frame_lt_one_iff_mem_map_residueIdeal hred φ₁ hL T).1 hT
  simp only [T, RingHom.map_sub, (MvPolynomial.map (reductionHom hred)).map_finsetSum, map_mul, map_C, Dh.map_reductionHom_eq_linearSubst_residueMatrix hred φ₁ hL, map_reductionHom_map_integralTaylorHom hred φ₁ hφ] at hmem
  have e : linearSubst Dh.residueMatrix (map φ₂ (reduceCoeffs U.K' Y)) =
      (linearSubst Dh.residueMatrix (map φ₂ (reduceCoeffs U.K' Y)) - ∑ i, C (reductionHom hred (cI i)) * map φ₁ (reduceCoeffs U.K' (Yk i))) +
        ∑ i, C (reductionHom hred (cI i)) * map φ₁ (reduceCoeffs U.K' (Yk i)) := by ring
  rw [e]
  refine Submodule.add_mem _ (mem_span_image_subalgebra_of_mem_map_ideal φ₁ U.I Cb hCbI _ hmem) (Submodule.sum_mem _ fun i _ => ?_)
  rw [← smul_eq_C_mul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨reduceCoeffs U.K' (Yk i), ?_, rfl⟩)
  have : reduceCoeffs U.K' (Yk i) = Wk i - (Wk i - reduceCoeffs U.K' (Yk i)) := by ring
  rw [SetLike.mem_coe, this]
  exact Cb.sub_mem (hWk i) (hCbI _ (hYk2 i))
end
end Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
