import Desingularization.LogResolution.IsometricExtensions.HomogeneousFiberSystem
import Desingularization.LogResolution.IsometricExtensions.ResidueFieldCardinalityIsometry
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem

lemma coe_algebraMap_subalgebra {P : Type u} [NormedField P] {m : ℕ}
    (O : Subalgebra P (MvPowerSeries (Fin m) P)) (c : P) :
    ((algebraMap P O c : O) : MvPowerSeries (Fin m) P) = C c := by
  rw [Subalgebra.coe_algebraMap, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply]

lemma supNorm_eq_of_isContractingPolydisc {k : Type u} [Field k] {L P : Type u} [Field L] [Algebra k L]
    [NormedField P] [IsUltrametricDist P] [Algebra k P] {m : ℕ} {B : IntermediateField k L} {η : L →ₐ[k] P}
    {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} (hΨ : IsContractingPolydisc B η Ψ) (h : L) : Desingularization.NonarchimedeanAnalysis.supNorm (Ψ h) = ‖η h‖ := by
  refine le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (hΨ.contr h)) ?_
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_isContractingPolydisc hΨ h) 0
  rwa [coeff_zero_eq_constantCoeff_apply, hΨ.const] at this

lemma supNorm_eq_norm_constantCoeff_of_hasConstantNorm {j : ℕ} {P : Type u} [NormedField P] {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm f) :
    Desingularization.NonarchimedeanAnalysis.supNorm f = ‖constantCoeff f‖ := by
  refine le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) hf.2) ?_
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm ⟨_, hf.2⟩ 0
  rwa [coeff_zero_eq_constantCoeff_apply] at this

theorem genericTaylorFiberSystem_of_baseChangeAndVolume {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (hV : FiberSystemBaseChangeAndVolume k p)
    (hL : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u}) : GenericTaylorFiberSystem k p := by
  intro L P _ _ _ _ _ m B y η Ψ hP hsep hF hSm O hO hΨ hX E _ _ ψ m' z' T hψ hPB hT
  have : IsAlgClosed P := hP.ac
  have : CompleteSpace P := completeSpace_of_sphericallyComplete hP.sph
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP E p :=
    charP_of_injective_ringHom (((ψ.comp (algebraMap P O)).comp (algebraMap k P)).injective) p
  refine ⟨fun f => varsSubset_range_inl_isTaylorMap p hO hX ψ z' hT f, fun h => ?_, ?_⟩
  · rw [hψ]; exact supNorm_eq_of_isContractingPolydisc hF.ctr h
  intro Q _ _ _ ξ i g hQ hξ hg hξi hgη
  have hi : IsIsometric i := fun c => by
    rw [← hξi, hξ, hψ, coe_algebraMap_subalgebra, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]
  let i' : P →ₐ[k] Q := (g : Q →ₐ[k] Q).comp i
  have hi' : IsIsometric i' := fun c => by
    show ‖g (i c)‖ = ‖c‖; rw [hg, hi]
  obtain ⟨Ψ'', hΨ'', hfib''⟩ := (hV L P m B y η Ψ hP hsep hF hSm).1 Q i' hi'
  let ΨO : L →+* O := (Ψ : L →+* MvPowerSeries (Fin m) P).codRestrict O.toSubsemiring hΨ
  let R : L →+* MvPowerSeries (Fin m) Q := (map ξ).comp
    (((killCompl (R := E) (Function.Embedding.inl (α := Fin m) (β := Fin m'))).toRingHom).comp
      (T.comp (ψ.comp ΨO)))
  have hR : ∀ h, R h = map ξ (killCompl Function.Embedding.inl (T (ψ ⟨Ψ h, hΨ h⟩))) :=
    fun h => rfl
  have hcomm : ∀ c : k, (⟨Ψ (algebraMap k L c), hΨ _⟩ : O) = algebraMap P O (algebraMap k P c) :=
    fun c => Subtype.ext (by
      rw [coe_algebraMap_subalgebra]; show Ψ (algebraMap k L c) = _; rw [AlgHom.commutes, algebraMap_mvPowerSeries_apply])
  let Ψ₁ : L →ₐ[k] MvPowerSeries (Fin m) Q :=
    { R with
      commutes' := fun c => by
        show R (algebraMap k L c) = _
        rw [hR, hcomm c, isTaylorMap_apply_algebraMap p ψ hT, killCompl_C, map_C, hξi, AlgHom.commutes,
          algebraMap_mvPowerSeries_apply] }
  have hΨ₁ : ∀ h, Ψ₁ h = map ξ (killCompl Function.Embedding.inl (T (ψ ⟨Ψ h, hΨ h⟩))) :=
    fun h => rfl
  have hctr : IsContractingPolydisc B (i'.comp η) Ψ₁ :=
    { const := fun h => by
        show constantCoeff (Ψ₁ h) = g (i (η h))
        rw [hΨ₁, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_killCompl,
          Finsupp.embDomain_zero, coeff_zero_eq_constantCoeff_apply, hT.const, hgη]
      contr := fun h I => by
        show ‖coeff I (Ψ₁ h)‖ ≤ ‖g (i (η h))‖
        rw [hΨ₁, coeff_map, hξ, coeff_killCompl, hgη, hξ]
        exact hT.le _ _
      cst := fun b hb => by
        show Ψ₁ b = C (g (i (η b)))
        have hb' : (⟨Ψ b, hΨ b⟩ : O) = algebraMap P O (η b) :=
          Subtype.ext (by rw [coe_algebraMap_subalgebra]; exact hF.ctr.cst b hb)
        rw [hΨ₁, hb', isTaylorMap_apply_algebraMap p ψ hT, killCompl_C, map_C, hgη, hb'] }
  have hjO : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun a => Ψ (y a)) ∈ O := (hO _).2 (hasBoundedCoeffs_jacobian fun x => hasBoundedCoeffs_of_isContractingPolydisc hF.ctr _)
  let M : Matrix (Fin m) (Fin m) O := Matrix.of fun a b => pderivAddHom hO b ⟨Ψ (y a), hΨ _⟩
  have hj : (⟨Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun a => Ψ (y a)), hjO⟩ : O) = M.det := by
    apply Subtype.ext
    show _ = (O.val : O →+* MvPowerSeries (Fin m) P) M.det
    rw [RingHom.map_det]; rfl
  have hlin1 : (jacobianAtOrigin fun a => Ψ₁ (y a)) = ξ (ψ ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun a => Ψ (y a)), hjO⟩) := by
    rw [hj, ← RingHom.comp_apply, RingHom.map_det]
    unfold jacobianAtOrigin
    congr 1
    ext a b
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, M, RingHom.comp_apply]
    rw [hΨ₁, coeff_map, coeff_killCompl, Finsupp.embDomain_single]
    congr 1
    exact coeff_single_inl_isTaylorMap_eq_pderivAddHom p hO hX ψ z' hT b _
  have hC := (fiberSystemHomogeneous_of_baseChangeAndVolume hV hL L P m B y η Ψ hP hsep hF hSm).1
  have hnorm : ‖jacobianAtOrigin fun a => Ψ₁ (y a)‖ = ‖jacobianAtOrigin fun a => Ψ (y a)‖ := by
    rw [hlin1, hξ, hψ]
    show Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun a => Ψ (y a)) = _
    rw [supNorm_eq_norm_constantCoeff_of_hasConstantNorm hC, constantCoeff_jacobian]
  have hnorm'' : ‖jacobianAtOrigin fun a => Ψ'' (y a)‖ = ‖jacobianAtOrigin fun a => Ψ (y a)‖ := by
    simp only [hΨ'']; rw [jacobianAtOrigin_map]; exact hi' _
  refine ⟨i'.comp η, Ψ₁, fun h => hgη h, fun h I => ?_, ?_⟩
  · rw [hΨ₁, coeff_map, coeff_killCompl, Finsupp.embDomain_eq_mapDomain]; rfl
  · exact ((hV L Q m B y (i'.comp η) Ψ'' hQ hsep hfib''
      (Desingularization.LogResolution.FiberSystems.ResidueFieldCardIsometry.cardLtResidueField_range_comp_of_isometry η i' hi' hSm)).2.2.1 Ψ₁ hctr).2
      (by rw [hnorm, hnorm''])

end Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem
