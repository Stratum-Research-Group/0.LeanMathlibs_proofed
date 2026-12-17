import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.AttachedSystemMoves
open Set

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ResidueIntermediateField
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.LogResolution.AdditiveWords.FixingPairSubgroup Desingularization.AbsorbingWords.FixingPairSubgroups

section
variable {k g K κ : Type*} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K]
  [Algebra k K] [Algebra k κ] {ι₀ : g →ₐ[k] κ} {v : AbsoluteValue K ℝ}
  {I : Type*} {N : ℕ} {E : I → Type*} [∀ i, NormedField (E i)] [∀ i, Algebra k (E i)]
  [∀ i, IsUltrametricDist (E i)] [IsAlgClosed κ] {n : ℕ}
  {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N}
  {hlink : ∀ i (c : g), ‖(T i).Φ ((T i).ι (algebraMap g K c)) - (T i).ι (algebraMap g K c)‖ < 1}
  {hN : NiceBasePoints ι₀ v} {hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite univ} {t : Fin n → K}
  {hfib : ∀ Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v → Desingularization.LogResolution.ThickLocalUniformization.HasCountableNearbyFiber t Q}
  {y₀ : PointClassOver K v ι₀} {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ v} {hPg : HasResidueMap ι₀ P}

def fiberEquivSameGradedClasses (h : gradedClass (pointClass v P hP hPg) = gradedClass y₀) : (attachedSystem T hlink hN hinf hfib).Fiber y₀ ≃ Desingularization.AbsorbingWords.sameGradedClasses P where
  toFun y := ⟨y.1.1.1, by
    obtain ⟨y, hy⟩ := y
    obtain ⟨Q, hQ, hQg, rfl⟩ := exists_eq_pointClass y
    exact ⟨Q, (residueClass_eq_iff_sameGraded hP hQ).1 (congrArg Subtype.val (h.trans hy.symm)), rfl⟩⟩
  invFun z := ⟨⟨⟨z.1, by
      obtain ⟨Q, hQ, e⟩ := z.2
      exact ⟨Q, fun f => (hQ.norm_eq f).trans (hP f), e⟩⟩, by
      obtain ⟨Q, hQ, e⟩ := z.2
      exact ⟨Q, fun f => (hQ.norm_eq f).trans (hP f), Subtype.ext e, ResidueMap.of_sameGraded hPg hQ⟩⟩, by
    obtain ⟨_, Q, hQ, rfl⟩ := z
    exact Subtype.ext (((residueClass_eq_iff_sameGraded hP fun f => (hQ.norm_eq f).trans (hP f)).2 hQ).symm.trans
      (congrArg Subtype.val h))⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def finiteRankSupportSubgroupToEquivariantPerm (h : gradedClass (pointClass v P hP hPg) = gradedClass y₀) :
    (attachedSystem T hlink hN hinf hfib).finiteRankSupportSubgroup y₀ →* Desingularization.AbsorbingWords.equivariantPerm P where
  toFun γ := ⟨(fiberEquivSameGradedClasses h).permCongr γ.1, fun σ hσ z => Subtype.ext
    (congrArg (fun y : PointClassOver K v ι₀ => y.1.1) (γ.2.1 ⟨σ.1, mem_isometriesFixingResidue_of_mem_grTrivialAut hσ⟩ hσ ((fiberEquivSameGradedClasses h).symm z)
      ((fiberEquivSameGradedClasses h).symm (σ • z)) rfl))⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem fiberGroupEmbedding_injective (h : gradedClass (pointClass v P hP hPg) = gradedClass y₀) :
    Function.Injective (finiteRankSupportSubgroupToEquivariantPerm (T := T) (hlink := hlink) (hN := hN) (hinf := hinf) (hfib := hfib) h) :=
  fun _ _ e => Subtype.ext ((fiberEquivSameGradedClasses h).permCongr.injective (congrArg Subtype.val e))

theorem fiberGroupEmbedding_smul (h : gradedClass (pointClass v P hP hPg) = gradedClass y₀) {ρ : isometriesFixingResidue k κ ι₀.fieldRange}
    (hρ : ((ρ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (s : Desingularization.AbsorbingWords.isometricAutStabilizer P)
    (hs1 : (s : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) ∈ isometriesFixingResidue k κ ι₀.fieldRange) (hs : (ρ⁻¹ * ⟨s.1, hs1⟩ * ρ) • y₀ = y₀)
    (g' : (attachedSystem T hlink hN hinf hfib).Stabilizer y₀) (hg : residueAction ι₀ g'.val = residueAction ι₀ ⟨s.1, hs1⟩)
    (γ : (attachedSystem T hlink hN hinf hfib).finiteRankSupportSubgroup y₀) : finiteRankSupportSubgroupToEquivariantPerm h (g' • γ) = s • finiteRankSupportSubgroupToEquivariantPerm h γ := by
  let g'' : (attachedSystem T hlink hN hinf hfib).Stabilizer y₀ := Desingularization.AbsorbingWords.MoveSystem.Stabilizer.ofSmulEq _ _ hs
  have h1 : g' • γ = g'' • γ := by
    rw [← inv_smul_eq_iff, ← mul_smul]
    obtain ⟨D, -, hD⟩ := γ.2.2
    refine Subtype.ext (Equiv.ext fun y => ?_)
    rw [Desingularization.AbsorbingWords.MoveSystem.finiteRankSupportSubgroup.smul_apply, ← hD, smul_inv_smul]
    intro c _
    change residueAction ι₀ ((ρ⁻¹ * ⟨s.1, hs1⟩ * ρ)⁻¹ * g'.val) c = c
    rw [map_mul, map_inv, residueAction_conj hρ, hg, inv_mul_cancel]
    rfl
  let r : Desingularization.AbsorbingWords.isometricAutStabilizer P := ⟨ρ.1, Desingularization.AbsorbingWords.mem_isometricAutStabilizer_of_mem_grTrivialAut P hρ⟩
  have h2 : finiteRankSupportSubgroupToEquivariantPerm h (g'' • γ) = (r⁻¹ * s * r) • finiteRankSupportSubgroupToEquivariantPerm h γ := rfl
  have h3 : ∀ u : Desingularization.AbsorbingWords.isometricAutStabilizer P, (u.1 : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ) → ∀ δ : Desingularization.AbsorbingWords.equivariantPerm P, u • δ = δ :=
    fun u hu δ => Subtype.ext (Equiv.ext fun z => by
      rw [Desingularization.AbsorbingWords.equivariantPerm.smul_apply, ← δ.2 u hu, smul_inv_smul])
  rw [h1, h2, mul_smul, mul_smul, h3 r hρ, h3 r⁻¹ (inv_mem hρ)]

end

section
variable {k g K κ : Type*} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K]
  [Algebra k K] [Algebra k κ] {ι₀ : g →ₐ[k] κ} {v : AbsoluteValue K ℝ}
  {I : Type*} {N : ℕ} {E : I → Type*} [∀ i, NormedField (E i)] [∀ i, Algebra k (E i)]
  [∀ i, IsUltrametricDist (E i)] [IsAlgClosed κ] {n : ℕ}

theorem attachedSystem_connectedNilpotent (p : ℕ) [Fact p.Prime] [CharP k p] (T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N)
    (hlink : ∀ i (c : g), ‖(T i).Φ ((T i).ι (algebraMap g K c)) - (T i).ι (algebraMap g K c)‖ < 1)
    (hN : NiceBasePoints ι₀ v) (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite univ) {t : Fin n → K}
    (hfib : ∀ Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v → Desingularization.LogResolution.ThickLocalUniformization.HasCountableNearbyFiber t Q) :
    (attachedSystem T hlink hN hinf hfib).ConnectedNilpotent := by
  rintro y₀ _ ⟨A, g₀, hA, rfl⟩
  obtain ⟨ρ, P, hP, hPg, D, hρ, hD, e, hc⟩ := exists_conj_pointClass_coeff_mem_closureField hN y₀ (residueIntermediateField (gradedClass y₀))
  have h : gradedClass (pointClass v P hP hPg) = gradedClass y₀ := Subtype.ext (by
    show residueClass (pointClass v P hP hPg).1 = residueClass y₀.1
    rw [← e, PointClassOver.coe_smul, residueClass_smul, smul_eq_of_mem_grTrivialAut hρ])
  have hDRkFinite : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid (residueIntermediateField (gradedClass y₀)) κ).IsRkFinite D := Matroid.isRkFinite_of_finite _ hD
  have hB := Desingularization.AbsorbingWords.isFiniteRankFlat_closure (hDRkFinite.union hA.2)
  set B := (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid (residueIntermediateField (gradedClass y₀)) κ).closure (D ∪ A) with hBdef
  obtain ⟨⟨x, hx⟩, -, -, h4, -⟩ := (Desingularization.AbsorbingWords.connectedHullGenericProperties κ _ _ ((attachedSystem T hlink hN hinf hfib).isHomogeneousMatroidAction_stabilizer hinf y₀)
    _ n ((attachedSystem T hlink hN hinf hfib).hasBoundedRankSupport_finiteRankSupportSubgroup y₀) A g₀ hA).2 B hB (Desingularization.AbsorbingWords.subset_closure_of_subset rfl subset_union_right)
  rw [← h4 x hx]
  let : MulDistribMulAction (κ ≃ₐ[Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField (residueIntermediateField (gradedClass y₀)) D] κ) (Desingularization.AbsorbingWords.equivariantPerm P) :=
    MulDistribMulAction.compHom (Desingularization.AbsorbingWords.equivariantPerm P) (Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHomToStabilizer P hc)
  have hDB : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid (residueIntermediateField (gradedClass y₀)) κ).closure D ⊆ B :=
    (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid (residueIntermediateField (gradedClass y₀)) κ).closure_subset_closure subset_union_left
  have hU : D ∪ B = B := union_eq_self_of_subset_left (Desingularization.AbsorbingWords.subset_closure_of_subset rfl subset_union_left)
  have hB' : Desingularization.AbsorbingWords.IsFiniteRankFlat (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField (residueIntermediateField (gradedClass y₀)) D) κ) B :=
    ⟨Matroid.isFlat_iff_closure_eq.2 (by rw [Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closure_closureField, hU, hB.closure_eq]),
      (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.isRkFinite_closureField_iff hDRkFinite).2 (hDRkFinite.union hB.2)⟩
  have h5 := ((Desingularization.LogResolution.ThickLocalUniformization.finiteSupportAndNilpotentOfFibers k K (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField (residueIntermediateField (gradedClass y₀)) D) κ p n t (fun h' => hinf
    ((Desingularization.AbsorbingWords.isRkFinite_intermediateField_iff (isRkFinite_residueIntermediateField hN _)).1 (((Desingularization.AbsorbingWords.AlgebraicClosureMatroid.isRkFinite_closureField_iff hDRkFinite).1 h').subset subset_union_right))) P hc
    (fun Q hQ => hfib Q fun f => (hQ f).trans (hP f))).2 _ ⟨B, finiteRankSupportSubgroupToEquivariantPerm h x, hB', rfl⟩).1
  have hsI : ∀ σ : κ ≃ₐ[Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField (residueIntermediateField (gradedClass y₀)) D] κ, Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHom k σ ∈ isometriesFixingResidue k κ ι₀.fieldRange :=
    fun σ c hc' => by
      have hcL : c ∈ residueIntermediateField (gradedClass y₀) := (residueIntermediateField (gradedClass y₀)).algebraMap_mem ⟨c, hc'⟩
      have hcM : c ∈ Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField (residueIntermediateField (gradedClass y₀)) D := (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField (residueIntermediateField (gradedClass y₀)) D).algebraMap_mem ⟨c, hcL⟩
      rw [Desingularization.AbsorbingWords.GaussPointIsometries.residueAut_coeffAutHom]
      exact σ.commutes ⟨c, hcM⟩
  have hs : ∀ σ : κ ≃ₐ[Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField (residueIntermediateField (gradedClass y₀)) D] κ,
      (ρ⁻¹ * ⟨Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHom k σ, hsI σ⟩ * ρ) • y₀ = y₀ := fun σ =>
    conj_smul_eq_iff.2 (by
      rw [e]
      exact Subtype.ext (Subtype.ext (congrArg Desingularization.AbsorbingWords.embeddingClass (Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHom_comp_of_coeff_mem_range P hc σ))))
  have h6 : ∀ z ∈ Desingularization.AbsorbingWords.fixingOrbit ((attachedSystem T hlink hN hinf hfib).Stabilizer y₀) B x,
      finiteRankSupportSubgroupToEquivariantPerm h z ∈ Desingularization.AbsorbingWords.fixingOrbit (κ ≃ₐ[Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField (residueIntermediateField (gradedClass y₀)) D] κ) B (finiteRankSupportSubgroupToEquivariantPerm h x) := by
    rintro _ ⟨g', hg, rfl⟩
    let σ : κ ≃ₐ[Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField (residueIntermediateField (gradedClass y₀)) D] κ := AlgEquiv.ofRingEquiv
      (f := (residueAction ι₀ g'.val).toRingEquiv) fun c => Desingularization.AbsorbingWords.mem_fixingSubgroup_iff.1 hg c (hDB ((Desingularization.AbsorbingWords.AlgebraicClosureMatroid.coe_closureField D).le c.2))
    exact ⟨σ, Desingularization.AbsorbingWords.mem_fixingSubgroup_iff.2 ((Desingularization.AbsorbingWords.mem_fixingSubgroup_iff (σ := g')).1 hg), (fiberGroupEmbedding_smul h hρ (Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHomToStabilizer P hc σ) (hsI σ) (hs σ) g'
      (AlgEquiv.ext fun c => (Desingularization.AbsorbingWords.GaussPointIsometries.residueAut_coeffAutHom (k := k) σ c).symm) x).symm⟩
  have h7 : Desingularization.AbsorbingWords.typeRatioSubgroup ((attachedSystem T hlink hN hinf hfib).Stabilizer y₀) B x ≤
      (Desingularization.AbsorbingWords.typeRatioSubgroup (κ ≃ₐ[Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField (residueIntermediateField (gradedClass y₀)) D] κ) B (finiteRankSupportSubgroupToEquivariantPerm h x)).comap (finiteRankSupportSubgroupToEquivariantPerm h) :=
    Desingularization.AbsorbingWords.typeRatioSubgroup_le fun a ha b hb => by
      rw [Subgroup.mem_comap, map_mul, map_inv]
      exact Desingularization.AbsorbingWords.mul_inv_mem_typeRatioSubgroup (h6 a ha) (h6 b hb)
  refine Subgroup.isNilpotent_of_ker_le_center
    (((finiteRankSupportSubgroupToEquivariantPerm h).comp (Subgroup.subtype _)).codRestrict
      (Desingularization.AbsorbingWords.typeRatioSubgroup (κ ≃ₐ[Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField (residueIntermediateField (gradedClass y₀)) D] κ) B (finiteRankSupportSubgroupToEquivariantPerm h x)) fun z => h7 z.2) fun z hz => ?_
  have : z = 1 := Subtype.ext (fiberGroupEmbedding_injective h ((congrArg Subtype.val hz).trans (map_one _).symm))
  rw [this]
  exact one_mem _

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ResidueIntermediateField
