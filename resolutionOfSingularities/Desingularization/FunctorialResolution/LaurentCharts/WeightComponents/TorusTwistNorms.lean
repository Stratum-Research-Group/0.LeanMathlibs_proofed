import Desingularization.FunctorialResolution.ChartChainConditions
import Desingularization.FunctorialResolution.EquivariantResolution.Defs
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.GroupoidSmoothness.FrameGroupoidRing
import Desingularization.FunctorialResolution.GroupoidSmoothness.GroupoidPoints
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.JetTubes.JetSetup.FormalPoints
import Desingularization.FunctorialResolution.SncCharts.Ingredients.NormalCrossingsAndDescent
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
namespace Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.TorusTwistNorms
universe u

section

noncomputable section

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.norm_invariant_of_torus_twist {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
    {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {q m : ℕ} [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)] (S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m) {ι : Type}
    (Ach : ι → Subalgebra k S.AmbientFunctionField) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (hPsi : _root_.Desingularization.FunctorialResolution.NormInvariantUnderGroupoid S Ach J) {r : ℕ}
    (wt : Fin S.jetData.rank → Fin r →₀ ℕ)
    (hT : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.ContainsDiagonalTorus k (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q) S.jetData.rank r (fun i D => (wt i D : ℤ))
      (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.separablePart k (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.groupoidIdeal))
    (κ : Type u) [Field κ] [Algebra k κ] (hκ : IsAlgClosed κ) (P P' : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)) (t : _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)
    (l : Fin r → (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)ˣ)
    (hP : S.IsGoodPoint P t) (hP' : S.IsGoodPoint P' t) (hσ : S.sectionAt P' = S.sectionAt P)
    (hw : ∀ j, S.jetVectorAt P' j = ((∏ D, l D ^ (wt j D) : (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)ˣ) : _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) * S.jetVectorAt P j)
    (i₀ : ι) (y : Ach i₀ →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (i₁ : ι) (y' : Ach i₁ →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)
    (hy : ∀ v (hv : S.ambientCoordinate v ∈ Ach i₀), y ⟨_, hv⟩ = S.basePointCoordinates P t v)
    (hy' : ∀ v (hv : S.ambientCoordinate v ∈ Ach i₁), y' ⟨_, hv⟩ = S.basePointCoordinates P' t v) :
    _root_.Desingularization.FunctorialResolution.setNorm y {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ _root_.Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} =
      _root_.Desingularization.FunctorialResolution.setNorm y' {a : Ach i₁ | (a : S.AmbientFunctionField) ∈ _root_.Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₁)} := by
  classical
  let d : Fin S.jetData.rank → _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ := fun j => ((∏ D, (l D)⁻¹ ^ (wt j D) : (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)ˣ) : _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)
  let M : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) := Matrix.diagonal d
  have hM : IsUnit M.det := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one (fun i _ => Units.isUnit _)
  let ε : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.FrameGroupoidRing k (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q) S.jetData.rank →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.mkGroupoidPoint (k := k) (S.sectionAt P) M hM
  have hsrc : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointSource ε = S.sectionAt P := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.source_mkGroupoidPoint _ _ _
  have htgt : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointTarget ε = S.sectionAt P := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.target_mkGroupoidPoint _ _ _
  have hmat : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointMatrix ε = M := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.frameMatrix_mkGroupoidPoint _ _ _
  have hE : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.IsPointOf (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.separablePart k (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.groupoidIdeal) ε := by
    refine hT (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (fun D => (l D)⁻¹) ε (by rw [hsrc, htgt]) ?_
    rw [hmat]
    simp only [M, d, zpow_natCast]
  have hab : ∀ j, ((∏ D, l D ^ (wt j D) : (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)ˣ) : _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) * d j = 1 := by
    intro j
    simp only [d]
    rw [← Units.val_mul, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one (fun D _ => by rw [← mul_pow, mul_inv_cancel, one_pow]), Units.val_one]
  refine hPsi κ hκ P P' t ε hP hP' hE hsrc (by rw [htgt]; exact hP.2.2.1) (fun c => ?_) (fun j => ?_)
    i₀ y i₁ y' hy hy'
  · rw [htgt, hσ, sub_self]; exact zero_mem _
  · have hsum : ∑ s, S.jetVectorAt P' s * _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointMatrix ε s j = S.jetVectorAt P' j * d j := by
      rw [hmat]
      simp [M, Matrix.diagonal_apply]
    have h0 : S.jetVectorAt P j - ∑ s, S.jetVectorAt P' s * _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointMatrix ε s j = 0 := by
      rw [hsum, hw j]
      linear_combination (-(S.jetVectorAt P j)) * hab j
    rw [h0]; exact zero_mem _

end

end

end Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.TorusTwistNorms
