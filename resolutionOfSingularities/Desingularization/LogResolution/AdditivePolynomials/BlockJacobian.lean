import Desingularization.LogResolution.AdditivePolynomials.UltrametricSetting
import Desingularization.LogResolution.IsometricExtensions.FiberSystem
import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.LogResolution.UniformizationStates.OrthoPBasis
import Desingularization.LogResolution.AdditivePolynomials.SupportedBelow
import Desingularization.LogResolution.ContractionFlows.PBasisExpChar
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.BlockHomogeneity
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n j : ℕ}

lemma hasBoundedCoeffs_det {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) (h : ∀ a b, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (M a b)) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs M.det := by
  let M' : Matrix ι ι (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n) P) := Matrix.of fun a b => ⟨M a b, h a b⟩
  have h1 : M.det = (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n) P).val.toRingHom M'.det := by
    rw [RingHom.map_det]
    rfl
  rw [h1]
  exact (M'.det).2

lemma hasConstantNorm_of_mul_baseToAll (hj : j ≤ n) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} {h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (hh : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h)
    (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (g * baseToAll hj h)) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm h := by
  have hc : constantCoeff (g * baseToAll hj h) = constantCoeff g * constantCoeff h := by
    rw [map_mul, constantCoeff_baseToAll]
  have hc0 := hf.1
  rw [hc] at hc0
  have hg0 : constantCoeff g ≠ 0 := left_ne_zero_of_mul hc0
  have hh0 : constantCoeff h ≠ 0 := right_ne_zero_of_mul hc0
  refine ⟨hh0, fun I => ?_⟩
  have hsup : Desingularization.NonarchimedeanAnalysis.supNorm (g * baseToAll hj h) ≤ ‖constantCoeff (g * baseToAll hj h)‖ :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) hf.2
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul hg (hasBoundedCoeffs_baseToAll hj hh), supNorm_baseToAll hj hh, hc, norm_mul] at hsup
  have hcg : ‖constantCoeff g‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm g := by
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hg 0
    rwa [coeff_zero_eq_constantCoeff_apply] at this
  have hgpos : 0 < Desingularization.NonarchimedeanAnalysis.supNorm g := lt_of_lt_of_le (norm_pos_iff.2 hg0) hcg
  have hsh : Desingularization.NonarchimedeanAnalysis.supNorm h ≤ ‖constantCoeff h‖ := by
    by_contra hlt
    push Not at hlt
    have : Desingularization.NonarchimedeanAnalysis.supNorm g * ‖constantCoeff h‖ < Desingularization.NonarchimedeanAnalysis.supNorm g * Desingularization.NonarchimedeanAnalysis.supNorm h := mul_lt_mul_of_pos_left hlt hgpos
    nlinarith [norm_nonneg (constantCoeff h)]
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hh I).trans hsh

lemma jacobian_eq_blockDet_mul_baseToAll (hj : j ≤ n) (F : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hF : ∀ m : Fin j, F (Fin.castLE hj m) = baseToAll hj (β m)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F = (Matrix.toSquareBlockProp (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (F a)) (fun c : Fin n => j ≤ (c : ℕ))).det *
      baseToAll hj (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) := by
  classical
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  rw [Matrix.twoBlockTriangular_det _ (fun c : Fin n => j ≤ (c : ℕ))]
  · congr 1
    let eb : Fin j ≃ {a : Fin n // ¬ j ≤ (a : ℕ)} :=
      { toFun := fun m => ⟨Fin.castLE hj m, by simp⟩
        invFun := fun a => ⟨a.1, by have := a.2; omega⟩
        left_inv := fun m => by ext; simp
        right_inv := fun a => by ext; simp }
    rw [← Matrix.det_submatrix_equiv_self eb, ← baseToAllHom_apply,
      show ∀ X, includeBaseAlgHom hj X = (includeBaseAlgHom hj).toRingHom X from fun _ => rfl, RingHom.map_det]
    congr 1
    refine Matrix.ext fun m m' => ?_
    show Desingularization.NonarchimedeanAnalysis.formalPartialDeriv (Fin.castLE hj m') (F (Fin.castLE hj m)) = includeBaseAlgHom hj (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m' (β m))
    rw [hF, formalPartialDeriv_baseToAll, dif_pos (by simp), baseToAllHom_apply]
    rfl
  · intro i hi c hc
    have hi' : (i : ℕ) < j := by omega
    have : i = Fin.castLE hj ⟨i, hi'⟩ := Fin.ext rfl
    simp only [Matrix.of_apply]
    rw [this, hF, formalPartialDeriv_baseToAll, dif_neg (by omega)]
end

section
variable {k : Type u} [Field k] {L : Type u} [Field L] [Algebra k L]

lemma relSeparable_bot_of_isSepBasis {n : ℕ} {x : Fin n → L} (hx : IsSeparatingBasis k x) :
    FiberSystems.IsRelativePBasis (⊥ : IntermediateField k L) x := by
  refine ⟨0, Fin.elim0, by simp, ?_⟩
  have h := Desingularization.LogResolution.ArtinSchreierFlows.PBasisRingExpChar.isPBasis_comp_equiv (p := ringExpChar L) (Equiv.emptySum (Fin 0) (Fin n)) hx
  have he : (fun i => x (Equiv.emptySum (Fin 0) (Fin n) i)) = Sum.elim (Fin.elim0 : Fin 0 → L) x := by
    funext i
    rcases i with i | i
    · exact i.elim0
    · rfl
  rw [he] at h
  exact h

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}

lemma hasBoundedCoeffs_coordinateSeries (S : TangentModelData p η t j) (h : S.M) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (S.Φ h) := ⟨‖η h‖, S.vc.contr h⟩

lemma hasBoundedCoeffs_baseCoordinate (S : TangentModelData p η t j) (hj : j ≤ n) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseMap S hj m) :=
  ⟨‖η (t (Fin.castLE hj m))‖, fun J => by
    rw [baseMap, coeff_fiberCoeff]
    exact S.vc.contr _ _⟩

lemma coordinateSeries_base_eq_baseToAll (S : TangentModelData p η t j) (hj : j ≤ n) (m : Fin j) :
    S.Φ ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ = baseToAll hj (baseMap S hj m) :=
  eq_baseToAll_fiberCoeff_of_varsSubset hj (S.base ⟨Fin.castLE hj m, m.2⟩)

lemma coordinateSeries_eq_baseToAll_of_eq_base (S : TangentModelData p η t j) (hj : j ≤ n) (x : Fin n → S.M)
    (hx : ∀ m : Fin j, (x (Fin.castLE hj m) : K) = t (Fin.castLE hj m)) (m : Fin j) :
    S.Φ (x (Fin.castLE hj m)) = baseToAll hj (baseMap S hj m) := by
  rw [show x (Fin.castLE hj m) = ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ from
    Subtype.ext (hx m)]
  exact coordinateSeries_base_eq_baseToAll S hj m

theorem hasConstantNorm_jacobian_baseCoordinate (S : TangentModelData p η t j) (hj : j ≤ n) (x : Fin n → S.M)
    (hx : ∀ m : Fin j, (x (Fin.castLE hj m) : K) = t (Fin.castLE hj m))
    (hC : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun a => S.Φ (x a))) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap S hj)) := by
  classical
  rw [jacobian_eq_blockDet_mul_baseToAll hj _ _ (coordinateSeries_eq_baseToAll_of_eq_base S hj x hx)] at hC
  refine hasConstantNorm_of_mul_baseToAll hj (hasBoundedCoeffs_det _ fun a b => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hasBoundedCoeffs_coordinateSeries S _) _) ?_ hC
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  exact hasBoundedCoeffs_det _ fun a b => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hasBoundedCoeffs_baseCoordinate S hj a) b

end

end Desingularization.LogResolution.AnalyticFrames.BlockHomogeneity
