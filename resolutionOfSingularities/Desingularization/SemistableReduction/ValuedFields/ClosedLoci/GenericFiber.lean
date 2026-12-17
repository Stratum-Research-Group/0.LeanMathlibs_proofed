import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.FiberHomeomorphism
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberHomeomorphism

lemma coe_algebraMap_integers {P : Type u} [NormedField P] {m : ℕ}
    (O : Subalgebra P (MvPowerSeries (Fin m) P)) (c : P) :
    ((algebraMap P O c : O) : MvPowerSeries (Fin m) P) = C c := by
  rw [Subalgebra.coe_algebraMap, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply]

lemma supNorm_eq_of_center {k : Type u} [Field k] {L P : Type u} [Field L] [Algebra k L]
    [NormedField P] [IsUltrametricDist P] [Algebra k P] {m : ℕ} {B : IntermediateField k L} {η : L →ₐ[k] P}
    {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} (hΨ : IsContraction B η Ψ) (h : L) : supNorm (Ψ h) = ‖η h‖ := by
  refine le_antisymm (supNorm_le (norm_nonneg _) (hΨ.contr h)) ?_
  have := norm_coeff_le_supNorm (hasBoundedCoeffs_of_center hΨ h) 0
  rwa [coeff_zero_eq_constantCoeff_apply, hΨ.const] at this

lemma supNorm_eq_of_constant_norm {j : ℕ} {P : Type u} [NormedField P] {f : GlobalFrames.series j P} (hf : GlobalFrames.IsLocallyConstant f) :
    supNorm f = ‖constantCoeff f‖ := by
  refine le_antisymm (supNorm_le (norm_nonneg _) hf.2) ?_
  have := norm_coeff_le_supNorm ⟨_, hf.2⟩ 0
  rwa [coeff_zero_eq_constantCoeff_apply] at this

theorem exists_generic_fiber {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (hV : fiberVolume k p)
    (hL : Desingularization.SemistableReduction.RegularModels.GeometricFields.DenseOrbitProperty.{u}) : genericFiber k p := by
  intro L P _ _ _ _ _ m B y η Ψ hP hsep hF O hO hΨ hX E _ _ ψ m' z' T hψ hPB hT
  have : IsAlgClosed P := hP.ac
  have : CompleteSpace P := isComplete_of_sphericallyComplete hP.sph
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP E p :=
    charP_of_injective_ringHom (((ψ.comp (algebraMap P O)).comp (algebraMap k P)).injective) p
  refine ⟨fun f => support_subset_singleton p hO hX ψ z' hT f, fun h => ?_, ?_⟩
  · rw [hψ]; exact supNorm_eq_of_center hF.ctr h
  intro Q _ _ _ ξ i g hQ hξ hg hξi hgη
  have hi : iso i := fun c => by
    rw [← hξi, hξ, hψ, coe_algebraMap_integers, supNorm_C]
  let i' : P →ₐ[k] Q := (g : Q →ₐ[k] Q).comp i
  have hi' : iso i' := fun c => by
    show ‖g (i c)‖ = ‖c‖; rw [hg, hi]
  obtain ⟨Ψ'', hΨ'', hfib''⟩ := (hV L P m B y η Ψ hP hsep hF).1 Q i' hi'
  let ΨO : L →+* O := (Ψ : L →+* MvPowerSeries (Fin m) P).codRestrict O.toSubsemiring hΨ
  let R : L →+* MvPowerSeries (Fin m) Q := (map ξ).comp
    (((killCompl (R := E) (Function.Embedding.inl (α := Fin m) (β := Fin m'))).toRingHom).comp
      (T.comp (ψ.comp ΨO)))
  have hR : ∀ h, R h = map ξ (killCompl Function.Embedding.inl (T (ψ ⟨Ψ h, hΨ h⟩))) :=
    fun h => rfl
  have hcomm : ∀ c : k, (⟨Ψ (algebraMap k L c), hΨ _⟩ : O) = algebraMap P O (algebraMap k P c) :=
    fun c => Subtype.ext (by
      rw [coe_algebraMap_integers]; show Ψ (algebraMap k L c) = _; rw [AlgHom.commutes, algebraMap_powerSeries_field])
  let Ψ₁ : L →ₐ[k] MvPowerSeries (Fin m) Q :=
    { R with
      commutes' := fun c => by
        show R (algebraMap k L c) = _
        rw [hR, hcomm c, translate_C p ψ hT, killCompl_C, map_C, hξi, AlgHom.commutes,
          algebraMap_powerSeries_field] }
  have hΨ₁ : ∀ h, Ψ₁ h = map ξ (killCompl Function.Embedding.inl (T (ψ ⟨Ψ h, hΨ h⟩))) :=
    fun h => rfl
  have hctr : IsContraction B (i'.comp η) Ψ₁ :=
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
          Subtype.ext (by rw [coe_algebraMap_integers]; exact hF.ctr.cst b hb)
        rw [hΨ₁, hb', translate_C p ψ hT, killCompl_C, map_C, hgη, hb'] }
  have hjO : GlobalFrames.jacobian (fun a => Ψ (y a)) ∈ O := (hO _).2 (hasBoundedCoeffs_jacobian fun x => hasBoundedCoeffs_of_center hF.ctr _)
  let M : Matrix (Fin m) (Fin m) O := Matrix.of fun a b => pairingOnRing hO b ⟨Ψ (y a), hΨ _⟩
  have hj : (⟨GlobalFrames.jacobian (fun a => Ψ (y a)), hjO⟩ : O) = M.det := by
    apply Subtype.ext
    show _ = (O.val : O →+* MvPowerSeries (Fin m) P) M.det
    rw [RingHom.map_det]; rfl
  have hlin1 : (linearPart fun a => Ψ₁ (y a)) = ξ (ψ ⟨GlobalFrames.jacobian (fun a => Ψ (y a)), hjO⟩) := by
    rw [hj, ← RingHom.comp_apply, RingHom.map_det]
    unfold linearPart
    congr 1
    ext a b
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, M, RingHom.comp_apply]
    rw [hΨ₁, coeff_map, coeff_killCompl, Finsupp.embDomain_single]
    congr 1
    exact coeff_translate_partialDeriv p hO hX ψ z' hT b _
  have hC := (exists_homeomorph_fiber hV hL L P m B y η Ψ hP hsep hF).1
  have hnorm : ‖linearPart fun a => Ψ₁ (y a)‖ = ‖linearPart fun a => Ψ (y a)‖ := by
    rw [hlin1, hξ, hψ]
    show supNorm (GlobalFrames.jacobian fun a => Ψ (y a)) = _
    rw [supNorm_eq_of_constant_norm hC, constantCoeff_jacobian]
  have hnorm'' : ‖linearPart fun a => Ψ'' (y a)‖ = ‖linearPart fun a => Ψ (y a)‖ := by
    simp only [hΨ'']; rw [linearPart_map]; exact hi' _
  refine ⟨i'.comp η, Ψ₁, fun h => hgη h, fun h I => ?_, ?_⟩
  · rw [hΨ₁, coeff_map, coeff_killCompl, Finsupp.embDomain_eq_mapDomain]; rfl
  · exact ((hV L Q m B y (i'.comp η) Ψ'' hQ hsep hfib'').2.2.1 Ψ₁ hctr).2
      (by rw [hnorm, hnorm''])

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberHomeomorphism
