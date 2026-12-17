import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.ResidueFieldRankBound
import Desingularization.LogResolution.ThickLocalUniformization.FiniteSupportNilpotent
open Set

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ResidueIntermediateField
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.LogResolution.AdditiveWords.FixingPairSubgroup Desingularization.AbsorbingWords.FixingPairSubgroups

section
variable {k g K κ : Type*} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K]
  [Algebra k K] [Algebra k κ] {ι₀ : g →ₐ[k] κ} {v : AbsoluteValue K ℝ}
  {I : Type*} {N : ℕ} {E : I → Type*} [∀ i, NormedField (E i)] [∀ i, Algebra k (E i)]
  {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N}

variable (T) in
open Classical in
noncomputable def move (l : I × Bool) (a : Fin N → κ) (y : PointClassOver K v ι₀) : PointClassOver K v ι₀ :=
  if h : ∃ y' : PointClassOver K v ι₀, MovesToClass T l a y.1 y'.1 then h.choose else y

theorem move_eq_of_movesToClass {l : I × Bool} {a : Fin N → κ} {y y' : PointClassOver K v ι₀} (h : MovesToClass T l a y.1 y'.1) :
    move T l a y = y' := by
  have h' : ∃ y' : PointClassOver K v ι₀, MovesToClass T l a y.1 y'.1 := ⟨y', h⟩
  rw [move, dif_pos h']
  exact Subtype.ext (h'.choose_spec.unique h)

theorem ResidueMap.of_sameGraded {P Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h : HasResidueMap ι₀ P) (hs : Desingularization.AbsorbingWords.SameGraded P Q) : HasResidueMap ι₀ Q := fun c =>
  ⟨by rw [hs.norm_eq]; exact (h c).1, by rw [Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_eq_of_sameGraded hs (h c).1, (h c).2]⟩

variable [∀ i, IsUltrametricDist (E i)]

theorem movesToClass_move
    (hlink : ∀ i (c : g), ‖(T i).Φ ((T i).ι (algebraMap g K c)) - (T i).ι (algebraMap g K c)‖ < 1)
    (l : I × Bool) {a : Fin N → κ} {y : PointClassOver K v ι₀} (h : AlgebraicIndependent (residueFieldOfClass (residueClass y.1)) a) :
    MovesToClass T l a y.1 (move T l a y).1 := by
  obtain ⟨Q, hQ, hg, rfl⟩ := exists_eq_pointClass y
  change AlgebraicIndependent (residueFieldOfClass (residueClass (Desingularization.AbsorbingWords.mkPointClassOver Q hQ))) a at h
  rw [residueFieldOfClass_residueClass_mkPointClassOver] at h
  obtain ⟨Q', h'⟩ := Desingularization.AbsorbingWords.GaussPointIsometries.exists_isTransformedEmbedding (T l.1) l.2 hQ (Desingularization.AbsorbingWords.GaussPointIsometries.isGaussPoint_of_algebraicIndependent (a := fun j => Desingularization.AbsorbingWords.RealHahnSeries.C (a j))
    (fun j => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _) (by simpa using h))
  have : MovesToClass T l a (pointClass v Q hQ hg).1 (pointClass v Q' (Desingularization.AbsorbingWords.GaussPointIsometries.mem_pointsOver_of_isTransformedEmbedding h') (hasResidueMap_of_isTransformedEmbedding (hlink l.1) h' hg)).1 :=
    ⟨_, Q, Q', h', fun j => Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero _, rfl, rfl⟩
  rwa [move_eq_of_movesToClass this]

theorem residueAction_conj {ρ : isometriesFixingResidue k κ ι₀.fieldRange} (hρ : ((ρ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (σ : isometriesFixingResidue k κ ι₀.fieldRange) : residueAction ι₀ (ρ⁻¹ * σ * ρ) = residueAction ι₀ σ := AlgEquiv.ext fun c => by
  rw [residueAction_apply, residueAction_apply, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, residueAut_conj hρ]

theorem algebraicIndependent_residueFieldOfClass_of_field {y : PointClassOver K v ι₀} {N : ℕ} {a : Fin N → κ} (h : AlgebraicIndependent (residueIntermediateField (gradedClass y)) a) :
    AlgebraicIndependent (residueFieldOfClass (residueClass y.1)) a := by
  rw [← coe_gradedClass y]
  exact algebraicIndependent_residueIntermediateField_iff.1 h

theorem algebraicIndependent_residueIntermediateField_of_class {y : PointClassOver K v ι₀} {N : ℕ} {a : Fin N → κ} (h : AlgebraicIndependent (residueFieldOfClass (residueClass y.1)) a) :
    AlgebraicIndependent (residueIntermediateField (gradedClass y)) a := by
  rw [← coe_gradedClass y] at h
  exact algebraicIndependent_residueIntermediateField_iff.2 h

variable (hlink : ∀ i (c : g), ‖(T i).Φ ((T i).ι (algebraMap g K c)) - (T i).ι (algebraMap g K c)‖ < 1)
include hlink

theorem smul_move (σ : isometriesFixingResidue k κ ι₀.fieldRange) (l : I × Bool) (a : Fin N → κ) (y : PointClassOver K v ι₀)
    (h : AlgebraicIndependent (residueIntermediateField (gradedClass y)) a) :
    σ • move T l a y = move T l (fun j => residueAction ι₀ σ (a j)) (σ • y) := by
  have h1 := (movesToClass_move hlink l (algebraicIndependent_residueFieldOfClass_of_field h)).smul (σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ))
  have h2 : MovesToClass T l (fun j => residueAction ι₀ σ (a j)) (σ • y).1 (σ • move T l a y).1 := h1
  exact (move_eq_of_movesToClass h2).symm

theorem algebraicIndependent_move (l : I × Bool) (a : Fin N → κ) (y : PointClassOver K v ι₀)
    (h : AlgebraicIndependent (residueIntermediateField (gradedClass y)) a) : AlgebraicIndependent (residueIntermediateField (gradedClass (move T l a y))) a := by
  obtain ⟨a', Q, Q', h1, rfl, -, h3⟩ := (movesToClass_move hlink l (algebraicIndependent_residueFieldOfClass_of_field h)).elim
  apply algebraicIndependent_residueIntermediateField_of_class
  rw [h3]
  exact Desingularization.AbsorbingWords.GaussPointIsometries.algebraicIndependent_of_isGaussPoint (Desingularization.AbsorbingWords.GaussPointIsometries.isGaussPoint_of_isTransformedEmbedding (Desingularization.AbsorbingWords.GaussPointIsometries.isTransformedEmbedding_symm h1))

theorem residueIntermediateField_move_le (l : I × Bool) (a : Fin N → κ) (y : PointClassOver K v ι₀)
    (h : AlgebraicIndependent (residueIntermediateField (gradedClass y)) a) :
    residueIntermediateField (gradedClass (move T l a y)) ≤ residueIntermediateField (gradedClass y) ⊔ IntermediateField.adjoin ι₀.fieldRange (range a) := by
  obtain ⟨a', Q, Q', h1, rfl, h2, h3⟩ := (movesToClass_move hlink l (algebraicIndependent_residueFieldOfClass_of_field h)).elim
  intro c hc
  have hc' : c ∈ residueFieldOfClass (residueClass (move T l (fun j => (a' j).coeff 0) y).1) := hc
  rw [h3] at hc'
  have h4 := Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField_le_of_isTransformedEmbedding h1 hc'
  rw [← h2] at h4
  have h5 : residueFieldOfClass (residueClass y.1) ⊔ IntermediateField.adjoin k (range fun j => (a' j).coeff 0) ≤
      (residueIntermediateField (gradedClass y) ⊔ IntermediateField.adjoin ι₀.fieldRange
        (range fun j => (a' j).coeff 0)).restrictScalars k :=
    sup_le (fun x hx => (le_sup_left : residueIntermediateField (gradedClass y) ≤ _) hx)
      (IntermediateField.adjoin_le_iff.2 fun x hx =>
        (le_sup_right : IntermediateField.adjoin ι₀.fieldRange _ ≤ _)
          (IntermediateField.subset_adjoin _ _ hx))
  exact h5 h4

theorem move_move_not (i : I) (b : Bool) (a : Fin N → κ) (y : PointClassOver K v ι₀)
    (h : AlgebraicIndependent (residueIntermediateField (gradedClass y)) a) : move T (i, !b) a (move T (i, b) a y) = y := by
  have h1 : MovesToClass T (i, b) a y.1 (move T (i, b) a y).1 := movesToClass_move hlink (i, b) (algebraicIndependent_residueFieldOfClass_of_field h)
  have h2 : MovesToClass T (i, !b) a (move T (i, b) a y).1 y.1 := h1.symm
  exact move_eq_of_movesToClass h2

omit hlink

variable [IsAlgClosed κ]

variable (T) in
noncomputable def attachedSystem {n : ℕ}
    (hlink : ∀ i (c : g), ‖(T i).Φ ((T i).ι (algebraMap g K c)) - (T i).ι (algebraMap g K c)‖ < 1)
    (hN : NiceBasePoints ι₀ v) (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite univ) {t : Fin n → K}
    (hfib : ∀ Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v → Desingularization.LogResolution.ThickLocalUniformization.HasCountableNearbyFiber t Q) :
    Desingularization.AbsorbingWords.MoveSystem ι₀.fieldRange κ (isometriesFixingResidue k κ ι₀.fieldRange) (PointClassOver K v ι₀) (GradedClassOver K v ι₀) I N n where
  res := residueAction ι₀
  xi := gradedClass
  L := residueIntermediateField
  Gp := gpSubgroup ι₀
  mv := move T
  xi_smul σ y := Subtype.ext (residueClass_smul (σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) y.1)
  L_smul σ x c hc := residueAut_mem_residueFieldOfClass_smul (σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) x.1 c hc
  L_fin := isRkFinite_residueIntermediateField hN
  res_eq_self_of_smul_eq_self σ x h c hc := residueAut_apply_eq_of_mem_residueFieldOfClass (σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) x.1 (congrArg Subtype.val h) c hc
  Gp_normal := gpSubgroup_normal
  Gp_res σ hσ := AlgEquiv.ext fun c => by rw [residueAction_apply, Desingularization.AbsorbingWords.GaussPointIsometries.residueAut_eq_one_of_mem_grTrivialAut hσ]; rfl
  Gp_xi σ hσ x := Subtype.ext (smul_eq_of_mem_grTrivialAut hσ x.1)
  Gp_trans y y' h := by
    obtain ⟨P, hP, hPg, rfl⟩ := exists_eq_pointClass y
    obtain ⟨Q, hQ, hQg, rfl⟩ := exists_eq_pointClass y'
    obtain ⟨σ, h1, h2⟩ := Desingularization.AbsorbingWords.GaussPointIsometries.exists_grTrivialAut_smul_embeddingClass_eq ((residueClass_eq_iff_sameGraded hP hQ).1 (congrArg Subtype.val h))
    exact ⟨⟨σ, mem_isometriesFixingResidue_of_mem_grTrivialAut h1⟩, h1, Subtype.ext (Subtype.ext h2)⟩
  trans := exists_smul_eq fun _ hQ hg => isRkFinite_residueIntermediateField_of_pointsOver hN hQ hg
  lift := exists_smul_eq_self_residueAction_eq
  mv_smul := smul_move hlink
  legal_mv := algebraicIndependent_move hlink
  L_mv := residueIntermediateField_move_le hlink
  mv_inv := move_move_not hlink
  bound := exists_isFlat_eRk_le_of_countableNearbyFiber hN hinf hfib

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ResidueIntermediateField
