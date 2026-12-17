import Desingularization.SemistableReduction.EquivariantFamilies.PointClassResidueField
import Desingularization.SemistableReduction.EquivariantFamilies.SystemOfFamilies
import Desingularization.SemistableReduction.EquivariantFamilies.ConnectedSubgroupNilpotent
import Desingularization.HahnEmbedding.TypeStabilizer
open Set

namespace Desingularization.SemistableReduction.EquivariantActions.PointClassResidueField
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid

variable {k K κ : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ] {n N : ℕ}
  {v : AbsoluteValue K ℝ} {I : Type*} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] (T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N)

def IsMove (l : I × Bool) (a : Fin N → κ) (y y' : Desingularization.AbsorbingWords.PointClassOver k κ v) : Prop :=
  ∃ (a' : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ), (T l.1).IsTransformedEmbedding l.2 a' Q Q' ∧
    (∀ j, (a' j).coeff 0 = a j) ∧ y.1 = Desingularization.AbsorbingWords.embeddingClass Q ∧ y'.1 = Desingularization.AbsorbingWords.embeddingClass Q'

open Classical in
noncomputable def moveClass (l : I × Bool) (a : Fin N → κ) (y : Desingularization.AbsorbingWords.PointClassOver k κ v) : Desingularization.AbsorbingWords.PointClassOver k κ v :=
  if h : ∃ y', IsMove T l a y y' then h.choose else y

variable {T} {l : I × Bool} {a : Fin N → κ} {y y' y'' : Desingularization.AbsorbingWords.PointClassOver k κ v}

theorem IsMove.unique (h : IsMove T l a y y') (h' : IsMove T l a y y'') : y' = y'' := by
  obtain ⟨a₁, Q, Q', h1, h2, h3, h4⟩ := h
  obtain ⟨a₂, P, P', g1, g2, g3, g4⟩ := h'
  refine Subtype.ext (h4.trans ((Desingularization.AbsorbingWords.embeddingClass_eq_iff.2 ?_).trans g4.symm))
  exact Desingularization.AbsorbingWords.GaussPointIsometries.isNear_of_isTransformedEmbedding h1 g1 (Desingularization.AbsorbingWords.embeddingClass_eq_iff.1 (h3.symm.trans g3)) fun i => (g2 i).trans (h2 i).symm

theorem IsMove.moveClass_eq (h : IsMove T l a y y') : moveClass T l a y = y' := by
  have h' : ∃ y', IsMove T l a y y' := ⟨y', h⟩
  rw [moveClass, dif_pos h']
  exact h'.choose_spec.unique h

theorem IsMove.smul (h : IsMove T l a y y') (g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) :
    IsMove T l (fun j => Desingularization.AbsorbingWords.GaussPointIsometries.residueAut g (a j)) (g • y) (g • y') := by
  obtain ⟨a', Q, Q', h1, h2, h3, h4⟩ := h
  exact ⟨_, _, _, Desingularization.AbsorbingWords.GaussPointIsometries.isTransformedEmbedding_comp_isometricAut h1 g,
    fun j => (Desingularization.AbsorbingWords.GaussPointIsometries.residueAut_coeff_zero g ((Desingularization.AbsorbingWords.GaussPointIsometries.isGaussPoint_of_isTransformedEmbedding h1).1 j)).symm.trans (congrArg (Desingularization.AbsorbingWords.GaussPointIsometries.residueAut g) (h2 j)),
    by rw [coe_smul, h3, Desingularization.AbsorbingWords.smul_embeddingClass], by rw [coe_smul, h4, Desingularization.AbsorbingWords.smul_embeddingClass]⟩

theorem IsMove.symm {i : I} {b : Bool} (h : IsMove T (i, b) a y y') : IsMove T (i, !b) a y' y :=
  let ⟨a', Q, Q', h1, h2, h3, h4⟩ := h
  ⟨a', Q', Q, Desingularization.AbsorbingWords.GaussPointIsometries.isTransformedEmbedding_symm h1, h2, h4, h3⟩

theorem IsMove.elim (h : IsMove T l a y y') : ∃ (a' : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ),
    (T l.1).IsTransformedEmbedding l.2 a' Q Q' ∧ (fun j => (a' j).coeff 0) = a ∧ residueFieldOfClass (pointClass y) = Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField Q ∧
      residueFieldOfClass (pointClass y') = Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField Q' := by
  obtain ⟨a', Q, Q', h1, h2, h3, h4⟩ := h
  refine ⟨a', Q, Q', h1, funext h2, ?_, ?_⟩
  · rw [← residueFieldOfClass_pointClass_mkPointClassOver Q (Desingularization.AbsorbingWords.GaussPointIsometries.mem_pointsOver_of_isTransformedEmbedding (Desingularization.AbsorbingWords.GaussPointIsometries.isTransformedEmbedding_symm h1))]
    exact congrArg (fun y => residueFieldOfClass (pointClass y)) (Subtype.ext h3)
  · rw [← residueFieldOfClass_pointClass_mkPointClassOver Q' (Desingularization.AbsorbingWords.GaussPointIsometries.mem_pointsOver_of_isTransformedEmbedding h1)]
    exact congrArg (fun y => residueFieldOfClass (pointClass y)) (Subtype.ext h4)

variable [∀ i, IsUltrametricDist (E i)]

theorem isMove_moveClass_of_algebraicIndependent (l : I × Bool) (h : AlgebraicIndependent (residueFieldOfClass (pointClass y)) a) :
    IsMove T l a y (moveClass T l a y) := by
  obtain ⟨Q, hQ, rfl⟩ := exists_eq_mkPointClassOver y
  rw [residueFieldOfClass_pointClass_mkPointClassOver] at h
  obtain ⟨Q', h'⟩ := Desingularization.AbsorbingWords.GaussPointIsometries.exists_isTransformedEmbedding (T l.1) l.2 hQ (Desingularization.AbsorbingWords.GaussPointIsometries.isGaussPoint_of_algebraicIndependent (a := fun j => Desingularization.AbsorbingWords.RealHahnSeries.C (a j))
    (fun j => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _) (by simpa using h))
  have : IsMove T l a (Desingularization.AbsorbingWords.mkPointClassOver Q hQ) (Desingularization.AbsorbingWords.mkPointClassOver Q' (Desingularization.AbsorbingWords.GaussPointIsometries.mem_pointsOver_of_isTransformedEmbedding h')) :=
    ⟨_, Q, Q', h', fun j => Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero _, rfl, rfl⟩
  rwa [this.moveClass_eq]

end Desingularization.SemistableReduction.EquivariantActions.PointClassResidueField

namespace Desingularization.SemistableReduction.EquivariantActions
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.SemistableReduction.EquivariantActions.PointClassResidueField Desingularization.AbsorbingWords.GaussPointIsometries

section
variable {k K κ : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ] {n N : ℕ}
  {v : AbsoluteValue K ℝ} {I : Type*} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] [∀ i, IsUltrametricDist (E i)] [IsAlgClosed κ]

noncomputable def legalMoveSystem (T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N) (hn : Algebra.trdeg k K ≤ n)
    (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ) :
    Desingularization.AbsorbingWords.MoveSystem k κ (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.PointClassOver k κ v) (Desingularization.AbsorbingWords.GradedEmbedding k κ v) I N n where
  res := Desingularization.AbsorbingWords.GaussPointIsometries.residueAut
  xi := pointClass
  L := residueFieldOfClass
  Gp := (Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)).subgroupOf (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ))
  mv := moveClass T
  xi_smul := pointClass_smul
  L_smul := residueAut_mem_residueFieldOfClass_smul
  L_fin := residueFieldOfClass_isRkFinite hn
  res_eq_self_of_smul_eq_self := residueAut_apply_of_mem_residueFieldOfClass
  Gp_normal := Desingularization.AbsorbingWords.instNormalGradedTrivialAut
  Gp_res _ hg := Desingularization.AbsorbingWords.GaussPointIsometries.residueAut_eq_one_of_mem_grTrivialAut hg
  Gp_xi _ hg := smul_eq_of_mem_grTrivialAut hg
  Gp_trans y y' h := by
    obtain ⟨P, hP, rfl⟩ := exists_eq_mkPointClassOver y
    obtain ⟨Q, hQ, rfl⟩ := exists_eq_mkPointClassOver y'
    obtain ⟨g, h1, h2⟩ := Desingularization.AbsorbingWords.GaussPointIsometries.exists_grTrivialAut_smul_embeddingClass_eq ((pointClass_mkPointClassOver_eq_iff hP hQ).1 h)
    exact ⟨g, h1, Subtype.ext h2⟩
  trans := PointClassResidueField.exists_smul_eq hn
  lift := PointClassResidueField.exists_smul_eq_self_residueAut_eq
  mv_smul g l _ _ h := ((isMove_moveClass_of_algebraicIndependent l h).smul g).moveClass_eq.symm
  legal_mv l a y h := by
    obtain ⟨a', Q, Q', h1, rfl, -, h3⟩ := (isMove_moveClass_of_algebraicIndependent (T := T) l h).elim
    rw [h3]
    exact Desingularization.AbsorbingWords.GaussPointIsometries.algebraicIndependent_of_isGaussPoint (Desingularization.AbsorbingWords.GaussPointIsometries.isGaussPoint_of_isTransformedEmbedding (Desingularization.AbsorbingWords.GaussPointIsometries.isTransformedEmbedding_symm h1))
  L_mv l a y h := by
    obtain ⟨a', Q, Q', h1, rfl, h2, h3⟩ := (isMove_moveClass_of_algebraicIndependent (T := T) l h).elim
    rw [h2, h3]
    exact Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField_le_of_isTransformedEmbedding h1
  mv_inv i b _ _ h := (isMove_moveClass_of_algebraicIndependent (i, b) h).symm.moveClass_eq
  bound := exists_isFlat_eRk_le_trdeg_fixing hn hinf

namespace PointClassResidueField
variable {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N} {hn : Algebra.trdeg k K ≤ n}
  {hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ} {y₀ : Desingularization.AbsorbingWords.PointClassOver k κ v}
  {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ v}

def fiberEquiv (h : pointClass (Desingularization.AbsorbingWords.mkPointClassOver P hP) = pointClass y₀) : (legalMoveSystem T hn hinf).Fiber y₀ ≃ Desingularization.AbsorbingWords.sameGradedClasses P where
  toFun y := ⟨y.1.1, by
    obtain ⟨y, hy⟩ := y
    obtain ⟨Q, hQ, rfl⟩ := exists_eq_mkPointClassOver y
    exact ⟨Q, (pointClass_mkPointClassOver_eq_iff hP hQ).1 (h.trans hy.symm), rfl⟩⟩
  invFun z := ⟨⟨z.1, by
    obtain ⟨Q, hQ, e⟩ := z.2
    exact ⟨Q, fun f => (hQ.norm_eq f).trans (hP f), e⟩⟩, by
    obtain ⟨_, Q, hQ, rfl⟩ := z
    exact ((pointClass_mkPointClassOver_eq_iff hP fun f => (hQ.norm_eq f).trans (hP f)).2 hQ).symm.trans h⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def fiberGroupEmbedding (h : pointClass (Desingularization.AbsorbingWords.mkPointClassOver P hP) = pointClass y₀) : (legalMoveSystem T hn hinf).finiteRankSupportSubgroup y₀ →* Desingularization.AbsorbingWords.equivariantPerm P where
  toFun γ := ⟨(fiberEquiv h).permCongr γ.1, fun g hg z => Subtype.ext (congrArg (fun y : Desingularization.AbsorbingWords.PointClassOver k κ v => y.1)
    (γ.2.1 g.1 hg ((fiberEquiv h).symm z) ((fiberEquiv h).symm (g • z)) rfl))⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem fiberGroupEmbedding_injective (h : pointClass (Desingularization.AbsorbingWords.mkPointClassOver P hP) = pointClass y₀) :
    Function.Injective (fiberGroupEmbedding (T := T) (hn := hn) (hinf := hinf) h) := fun _ _ e =>
  Subtype.ext ((fiberEquiv h).permCongr.injective (congrArg Subtype.val e))

theorem fiberGroupEmbedding_smul (h : pointClass (Desingularization.AbsorbingWords.mkPointClassOver P hP) = pointClass y₀) {ρ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)}
    (hρ : (ρ : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (s : Desingularization.AbsorbingWords.isometricAutStabilizer P) (hs : (ρ⁻¹ * s.1 * ρ) • y₀ = y₀)
    (g : (legalMoveSystem T hn hinf).Stabilizer y₀) (hg : Desingularization.AbsorbingWords.GaussPointIsometries.residueAut g.val = Desingularization.AbsorbingWords.GaussPointIsometries.residueAut s.1) (γ : (legalMoveSystem T hn hinf).finiteRankSupportSubgroup y₀) :
    fiberGroupEmbedding h (g • γ) = s • fiberGroupEmbedding h γ := by
  let g' : (legalMoveSystem T hn hinf).Stabilizer y₀ := Desingularization.AbsorbingWords.MoveSystem.Stabilizer.ofSmulEq _ _ hs
  have h1 : g • γ = g' • γ := by
    rw [← inv_smul_eq_iff, ← mul_smul]
    obtain ⟨D, -, hD⟩ := γ.2.2
    refine Subtype.ext (Equiv.ext fun y => ?_)
    rw [Desingularization.AbsorbingWords.MoveSystem.finiteRankSupportSubgroup.smul_apply, ← hD, smul_inv_smul]
    intro c _
    change Desingularization.AbsorbingWords.GaussPointIsometries.residueAut ((ρ⁻¹ * s.1 * ρ)⁻¹ * g.val) c = c
    rw [map_mul, map_inv, residueAut_conj hρ, hg, inv_mul_cancel]
    rfl
  let r : Desingularization.AbsorbingWords.isometricAutStabilizer P := ⟨ρ, Desingularization.AbsorbingWords.mem_isometricAutStabilizer_of_mem_grTrivialAut P hρ⟩
  have h2 : fiberGroupEmbedding h (g' • γ) = (r⁻¹ * s * r) • fiberGroupEmbedding h γ := rfl
  have h3 : ∀ u : Desingularization.AbsorbingWords.isometricAutStabilizer P, (u.1 : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ) → ∀ δ : Desingularization.AbsorbingWords.equivariantPerm P, u • δ = δ :=
    fun u hu δ => Subtype.ext (Equiv.ext fun z => by
      rw [Desingularization.AbsorbingWords.equivariantPerm.smul_apply, ← δ.2 u hu, smul_inv_smul])
  rw [h1, h2, mul_smul, mul_smul, h3 r hρ, h3 r⁻¹ (inv_mem hρ)]

end PointClassResidueField

theorem legalMoveSystem_connectedNilpotent [Algebra.EssFiniteType k K] (p : ℕ) [Fact p.Prime] [CharP k p]
    (T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N) (hn : Algebra.trdeg k K ≤ n)
    (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ) : (legalMoveSystem T hn hinf).ConnectedNilpotent := by
  rintro y₀ _ ⟨A, g₀, hA, rfl⟩
  obtain ⟨ρ, P, hP, D, hρ, hD, e, hc⟩ := exists_grTrivialAut_smul_eq_coeff_mem_closureField hn y₀ (residueFieldOfClass (pointClass y₀))
  have h : pointClass (Desingularization.AbsorbingWords.mkPointClassOver P hP) = pointClass y₀ := by rw [← e, pointClass_smul, smul_eq_of_mem_grTrivialAut hρ]
  have hDRkFinite : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid (residueFieldOfClass (pointClass y₀)) κ).IsRkFinite D := Matroid.isRkFinite_of_finite _ hD
  have hB := Desingularization.AbsorbingWords.isFiniteRankFlat_closure (hDRkFinite.union hA.2)
  set B := (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid (residueFieldOfClass (pointClass y₀)) κ).closure (D ∪ A) with hBdef
  obtain ⟨⟨x, hx⟩, -, -, h4, -⟩ := (Desingularization.AbsorbingWords.connectedHullGenericProperties κ _ _ ((legalMoveSystem T hn hinf).isHomogeneousMatroidAction_stabilizer hinf y₀) _ n
    ((legalMoveSystem T hn hinf).hasBoundedRankSupport_finiteRankSupportSubgroup y₀) A g₀ hA).2 B hB (Desingularization.AbsorbingWords.subset_closure_of_subset rfl subset_union_right)
  rw [← h4 x hx]
  let : MulDistribMulAction (κ ≃ₐ[Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField (residueFieldOfClass (pointClass y₀)) D] κ) (Desingularization.AbsorbingWords.equivariantPerm P) :=
    MulDistribMulAction.compHom (Desingularization.AbsorbingWords.equivariantPerm P) (Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHomToStabilizer P hc)
  have hDB : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid (residueFieldOfClass (pointClass y₀)) κ).closure D ⊆ B :=
    (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid (residueFieldOfClass (pointClass y₀)) κ).closure_subset_closure subset_union_left
  have hU : D ∪ B = B := union_eq_self_of_subset_left (Desingularization.AbsorbingWords.subset_closure_of_subset rfl subset_union_left)
  have hB' : Desingularization.AbsorbingWords.IsFiniteRankFlat (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField (residueFieldOfClass (pointClass y₀)) D) κ) B :=
    ⟨Matroid.isFlat_iff_closure_eq.2 (by rw [Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closure_closureField, hU, hB.closure_eq]),
      (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.isRkFinite_closureField_iff hDRkFinite).2 (hDRkFinite.union hB.2)⟩
  have h5 := ((connected_subgroup_nilpotent_exponent k K (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField (residueFieldOfClass (pointClass y₀)) D) κ p n hn (fun h => hinf
    ((Desingularization.AbsorbingWords.isRkFinite_intermediateField_iff (residueFieldOfClass_isRkFinite hn _)).1 (((Desingularization.AbsorbingWords.AlgebraicClosureMatroid.isRkFinite_closureField_iff hDRkFinite).1 h).subset subset_union_right))) P hc).2
    _ ⟨B, fiberGroupEmbedding h x, hB', rfl⟩).1
  have hs : ∀ σ : κ ≃ₐ[Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField (residueFieldOfClass (pointClass y₀)) D] κ, (ρ⁻¹ * Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHom k σ * ρ) • y₀ = y₀ := fun σ =>
    conj_smul_eq_iff.2 (by
      rw [e]
      exact Subtype.ext (congrArg Desingularization.AbsorbingWords.embeddingClass (Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHom_comp_of_coeff_mem_range P hc σ)))
  have h6 : ∀ z ∈ Desingularization.AbsorbingWords.fixingOrbit ((legalMoveSystem T hn hinf).Stabilizer y₀) B x,
      fiberGroupEmbedding h z ∈ Desingularization.AbsorbingWords.fixingOrbit (κ ≃ₐ[Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField (residueFieldOfClass (pointClass y₀)) D] κ) B (fiberGroupEmbedding h x) := by
    rintro _ ⟨g, hg, rfl⟩
    let σ : κ ≃ₐ[Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField (residueFieldOfClass (pointClass y₀)) D] κ := AlgEquiv.ofRingEquiv (f := (Desingularization.AbsorbingWords.GaussPointIsometries.residueAut g.val).toRingEquiv)
      fun c => Desingularization.AbsorbingWords.mem_fixingSubgroup_iff.1 hg c (hDB ((Desingularization.AbsorbingWords.AlgebraicClosureMatroid.coe_closureField D).le c.2))
    exact ⟨σ, Desingularization.AbsorbingWords.mem_fixingSubgroup_iff.2 ((Desingularization.AbsorbingWords.mem_fixingSubgroup_iff (σ := g)).1 hg), (fiberGroupEmbedding_smul h hρ (Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHomToStabilizer P hc σ) (hs σ) g
      (AlgEquiv.ext fun c => (Desingularization.AbsorbingWords.GaussPointIsometries.residueAut_coeffAutHom σ c).symm) x).symm⟩
  have h7 : Desingularization.AbsorbingWords.typeRatioSubgroup ((legalMoveSystem T hn hinf).Stabilizer y₀) B x ≤
      (Desingularization.AbsorbingWords.typeRatioSubgroup (κ ≃ₐ[Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField (residueFieldOfClass (pointClass y₀)) D] κ) B (fiberGroupEmbedding h x)).comap (fiberGroupEmbedding h) :=
    Desingularization.AbsorbingWords.typeRatioSubgroup_le fun a ha b hb => by
      rw [Subgroup.mem_comap, map_mul, map_inv]
      exact Desingularization.AbsorbingWords.mul_inv_mem_typeRatioSubgroup (h6 a ha) (h6 b hb)
  refine Subgroup.isNilpotent_of_ker_le_center
    (((fiberGroupEmbedding h).comp (Subgroup.subtype _)).codRestrict
      (Desingularization.AbsorbingWords.typeRatioSubgroup (κ ≃ₐ[Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField (residueFieldOfClass (pointClass y₀)) D] κ) B (fiberGroupEmbedding h x)) fun z => h7 z.2) fun z hz => ?_
  have : z = 1 := Subtype.ext (fiberGroupEmbedding_injective h ((congrArg Subtype.val hz).trans (map_one _).symm))
  rw [this]
  exact one_mem _

end

universe u v w x y

theorem exists_system_of_families : ExistsSystemOfFamilies.{u, v, w, x, y} := by
  intro k K κ _ _ _ _ _ _ _ p _ _ n hn hinf v I N E _ _ _ T
  refine ⟨legalMoveSystem T hn hinf, pointClass_mkPointClassOver, fun Q hQ => congrArg SetLike.coe (residueFieldOfClass_pointClass_mkPointClassOver Q hQ),
    fun _ => Iff.rfl, fun g z hz => Desingularization.AbsorbingWords.GaussPointIsometries.residueAut_coeff_zero g hz, fun i b Q hQ a' ha h => ?_, legalMoveSystem_connectedNilpotent p T hn hinf⟩
  have h' : AlgebraicIndependent (residueFieldOfClass (pointClass (Desingularization.AbsorbingWords.mkPointClassOver Q hQ))) fun j => (a' j).coeff 0 := h
  rw [residueFieldOfClass_pointClass_mkPointClassOver] at h'
  obtain ⟨Q', h1⟩ := Desingularization.AbsorbingWords.GaussPointIsometries.exists_isTransformedEmbedding (T i) b hQ (Desingularization.AbsorbingWords.GaussPointIsometries.isGaussPoint_of_algebraicIndependent ha h')
  exact ⟨Q', Desingularization.AbsorbingWords.GaussPointIsometries.mem_pointsOver_of_isTransformedEmbedding h1, h1, IsMove.moveClass_eq (l := (i, b)) ⟨a', Q, Q', h1, fun _ => rfl, rfl, rfl⟩⟩

end Desingularization.SemistableReduction.EquivariantActions
