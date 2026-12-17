import Desingularization.HahnEmbedding.TransformedEmbedding
import Desingularization.HahnEmbedding.FiberGroupAction
import Desingularization.SemistableReduction.EquivariantFamilies.SupportRankBound
open Set

open Pointwise

namespace Desingularization.SemistableReduction.EquivariantActions.PointClassResidueField
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid

variable {k K κ : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ] {n : ℕ}

instance instIsScalarTowerIntermediateField (L : IntermediateField k κ) (M : IntermediateField L κ) : IsScalarTower k M κ :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem exists_isFlat_eRk_le_of_mulAction [IsAlgClosed κ] {𝒜 Y : Type*} [Group 𝒜] [MulAction 𝒜 Y]
    (r : 𝒜 →* (κ ≃ₐ[k] κ)) (L : IntermediateField k κ) (y₀ : Y)
    (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).IsRkFinite univ) (hfix : ∀ g : 𝒜, g • y₀ = y₀ → ∀ c ∈ L, r g c = c)
    (hlift : ∀ τ : κ ≃ₐ[L] κ, ∃ g : 𝒜, g • y₀ = y₀ ∧ ∀ c, r g c = τ c)
    {D : Set κ} (hDRkFinite : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).IsRkFinite D)
    (hkey : ∀ y : Y, (∀ g : 𝒜, g • y₀ = y₀ → (∀ c, r g c = c) → g • y = y) →
      ∃ A, (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField L D) κ).IsFlat A ∧ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField L D) κ).eRk A ≤ n ∧
        ∀ g : 𝒜, g • y₀ = y₀ → (∀ c ∈ A, r g c = c) → g • y = y)
    (y : Y) (S : Set κ) (fS : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).IsRkFinite S)
    (hS : ∀ g : 𝒜, g • y₀ = y₀ → (∀ c ∈ S, r g c = c) → g • y = y) :
    ∃ S' : Set κ, (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).IsFlat S' ∧ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk S' ≤ n ∧
      ∀ g : 𝒜, g • y₀ = y₀ → (∀ c ∈ S', r g c = c) → g • y = y := by
  let Γ := MulAction.stabilizer 𝒜 y₀
  let : MulAction Γ κ := MulAction.compHom κ (r.comp (MulAction.stabilizer 𝒜 y₀).subtype)
  let rL : Γ → κ ≃ₐ[L] κ := fun g =>
    AlgEquiv.ofRingEquiv (f := (r g).toRingEquiv) fun x => hfix g g.2 x x.2
  have hl : ∀ τ : κ ≃ₐ[L] κ, ∃ g : Γ, ∀ c, g • c = τ c := fun τ =>
    let ⟨g, h1, h2⟩ := hlift τ
    ⟨⟨g, h1⟩, h2⟩
  have hG := Desingularization.AbsorbingWords.algebraicMatroidGeometry L κ hinf
  have hΓ : Desingularization.AbsorbingWords.IsHomogeneousMatroidAction Γ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ) := by
    refine ⟨rfl, fun g T => hG.eRk_smul (rL g) T, fun g T => hG.closure_smul (rL g) T,
      fun A B C fA fB fC => ?_, fun A B C σ hA fB fC hσ i1 i2 => ?_, hG.canon⟩
    · obtain ⟨τ, h1, h2⟩ := hG.free A B C fA fB fC
      obtain ⟨g, hg⟩ := hl τ
      refine ⟨g, Desingularization.AbsorbingWords.mem_fixingSubgroup_iff.2 fun a ha => (hg a).trans (Desingularization.AbsorbingWords.mem_fixingSubgroup_iff.1 h1 a ha), ?_⟩
      have : g • C = τ • C := image_congr fun c _ => hg c
      rwa [this]
    · obtain ⟨τ, h1, h2⟩ := hG.stat A B C (rL σ) hA fB fC
        (Desingularization.AbsorbingWords.mem_fixingSubgroup_iff.2 ((Desingularization.AbsorbingWords.mem_fixingSubgroup_iff (σ := σ)).1 hσ)) i1 i2
      obtain ⟨g, hg⟩ := hl τ
      exact ⟨g, Desingularization.AbsorbingWords.mem_fixingSubgroup_iff.2 fun a ha => (hg a).trans (Desingularization.AbsorbingWords.mem_fixingSubgroup_iff.1 h1 a ha),
        fun x hx => (hg x).trans (h2 x hx)⟩
  obtain ⟨h1, h2, -⟩ := Desingularization.AbsorbingWords.LeastSupportStabilizer.leastSupport_spec hΓ (y := y) ⟨_, Desingularization.AbsorbingWords.isFiniteRankFlat_closure fS, fun g hg =>
    hS g g.2 fun c hc => hg ((Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).subset_closure S (subset_univ _) hc)⟩
  refine ⟨_, h1.1, ?_, fun g hg hc => h2 ⟨g, hg⟩ fun c h => hc c h⟩
  obtain ⟨σ, -, hσ⟩ := hΓ.free ∅ D _ (Matroid.isRkFinite_of_finite _ finite_empty) hDRkFinite h1.2
  have h3 := Desingularization.AbsorbingWords.supports_smul σ h2
  obtain ⟨A, hA1, hA2, hA3⟩ := hkey (σ • y) fun g hg hc => h3 ⟨g, hg⟩ fun c _ => hc c
  have hA4 := Desingularization.AbsorbingWords.AlgebraicClosureMatroid.eRk_union_eq_add_eRk_closureField (κ₀ := L) D A
  have fA : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).IsRkFinite (D ∪ A) :=
    (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.isRkFinite_closureField_iff hDRkFinite).1 (Matroid.eRk_lt_top_iff.1 (hA2.trans_lt (ENat.natCast_lt_top n)))
  have h4 := (Desingularization.AbsorbingWords.LeastSupportStabilizer.leastSupport_spec hΓ (y := σ • y) ⟨_, hΓ.isFiniteRankFlat_smul σ h1, h3⟩).2.2 (D ∪ A) fA
    fun g hg => hA3 g g.2 fun c hc => hg (Or.inr hc)
  rw [hΓ.leastSupport_smul] at h4
  have h5 : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk (σ • Desingularization.AbsorbingWords.leastSupport Γ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ) y ∪ D) ≤ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk (D ∪ A) := by
    rw [← (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk_closure_eq (D ∪ A)]
    exact (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk_mono (union_subset h4 (Desingularization.AbsorbingWords.subset_closure_of_subset rfl subset_union_left))
  simp only [Desingularization.AbsorbingWords.IndepOver, union_empty, empty_union, Matroid.eRk_empty, add_zero] at hσ
  rw [hσ, hA4, hΓ.eRk_smul, add_comm] at h5
  exact ((ENat.add_le_add_iff_left hDRkFinite.eRk_lt_top.ne).1 h5).trans hA2

variable {v : AbsoluteValue K ℝ}

theorem exists_eq_mkPointClassOver (y : Desingularization.AbsorbingWords.PointClassOver k κ v) : ∃ Q hQ, y = Desingularization.AbsorbingWords.mkPointClassOver Q hQ :=
  let ⟨Q, hQ, e⟩ := y.2
  ⟨Q, hQ, Subtype.ext e⟩

theorem comp_mem_pointsOver (g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) :
    ((g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v :=
  fun f => (Desingularization.AbsorbingWords.isometricAut.norm_apply g (Q f)).trans (hQ f)

theorem smul_mkPointClassOver (g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) :
    g • Desingularization.AbsorbingWords.mkPointClassOver Q hQ = Desingularization.AbsorbingWords.mkPointClassOver _ (comp_mem_pointsOver g hQ) := rfl

theorem coe_smul (g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (y : Desingularization.AbsorbingWords.PointClassOver k κ v) : (g • y).1 = g • y.1 := rfl

noncomputable def pointClass (y : Desingularization.AbsorbingWords.PointClassOver k κ v) : Desingularization.AbsorbingWords.GradedEmbedding k κ v :=
  Quotient.mk (Desingularization.AbsorbingWords.sameGradedSetoid k κ v) ⟨y.2.choose, y.2.choose_spec.1⟩

theorem pointClass_mkPointClassOver (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) :
    pointClass (Desingularization.AbsorbingWords.mkPointClassOver Q hQ) = Quotient.mk (Desingularization.AbsorbingWords.sameGradedSetoid k κ v) ⟨Q, hQ⟩ :=
  Quotient.sound (Desingularization.AbsorbingWords.embeddingClass_eq_iff.1 (Desingularization.AbsorbingWords.mkPointClassOver Q hQ).2.choose_spec.2.symm).sameGraded

theorem pointClass_mkPointClassOver_eq_iff {P Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) :
    pointClass (Desingularization.AbsorbingWords.mkPointClassOver P hP) = pointClass (Desingularization.AbsorbingWords.mkPointClassOver Q hQ) ↔ Desingularization.AbsorbingWords.SameGraded P Q := by
  rw [pointClass_mkPointClassOver, pointClass_mkPointClassOver]
  exact Quotient.eq

noncomputable def residueFieldOfClass : Desingularization.AbsorbingWords.GradedEmbedding k κ v → IntermediateField k κ :=
  Quotient.lift (fun Q : Desingularization.AbsorbingWords.pointsOver k κ v => Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField Q.1) fun _ _ h => Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField_eq_of_sameGraded h

theorem residueFieldOfClass_pointClass_mkPointClassOver (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) : residueFieldOfClass (pointClass (Desingularization.AbsorbingWords.mkPointClassOver Q hQ)) = Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField Q := by
  rw [pointClass_mkPointClassOver]
  rfl

theorem pointClass_smul (g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (y : Desingularization.AbsorbingWords.PointClassOver k κ v) : pointClass (g • y) = g • pointClass y := by
  obtain ⟨Q, hQ, rfl⟩ := exists_eq_mkPointClassOver y
  rw [smul_mkPointClassOver, pointClass_mkPointClassOver, pointClass_mkPointClassOver]
  rfl

theorem residueAut_mem_residueFieldOfClass_smul (g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (x : Desingularization.AbsorbingWords.GradedEmbedding k κ v) (c : κ) : c ∈ residueFieldOfClass x → Desingularization.AbsorbingWords.GaussPointIsometries.residueAut g c ∈ residueFieldOfClass (g • x) :=
  Quotient.inductionOn x fun Q => by
    rintro ⟨f, hf, rfl⟩
    exact ⟨f, (Desingularization.AbsorbingWords.isometricAut.norm_apply g _).trans_le hf, Desingularization.AbsorbingWords.GaussPointIsometries.residueAut_coeff_zero g hf⟩

theorem residueAut_apply_of_mem_residueFieldOfClass (g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (x : Desingularization.AbsorbingWords.GradedEmbedding k κ v) : g • x = x → ∀ c ∈ residueFieldOfClass x, Desingularization.AbsorbingWords.GaussPointIsometries.residueAut g c = c :=
  Quotient.inductionOn x fun Q h => by
    rintro _ ⟨f, hf, rfl⟩
    exact (Desingularization.AbsorbingWords.GaussPointIsometries.residueAut_coeff_zero g hf).trans (Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_eq_of_sameGraded (Quotient.exact h.symm) hf)

theorem residueFieldOfClass_isRkFinite [IsAlgClosed κ] (hn : Algebra.trdeg k K ≤ n) (x : Desingularization.AbsorbingWords.GradedEmbedding k κ v) :
    (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite (residueFieldOfClass x) := Quotient.inductionOn x fun Q => Desingularization.AbsorbingWords.GaussPointIsometries.isRkFinite_residueIntermediateField hn Q.1

theorem smul_eq_of_mem_grTrivialAut {g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)} (hg : (g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (x : Desingularization.AbsorbingWords.GradedEmbedding k κ v) :
    g • x = x := Quotient.inductionOn x fun Q =>
  Quotient.sound (Desingularization.AbsorbingWords.sameGraded_comp_of_mem_grTrivialAut Q.1 hg).symm

theorem exists_smul_eq_self_residueAut_eq [IsAlgClosed κ] (y : Desingularization.AbsorbingWords.PointClassOver k κ v) (τ : κ ≃ₐ[k] κ) (h : ∀ c ∈ residueFieldOfClass (pointClass y), τ c = c) :
    ∃ g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ), g • y = y ∧ Desingularization.AbsorbingWords.GaussPointIsometries.residueAut g = τ := by
  obtain ⟨Q, hQ, rfl⟩ := exists_eq_mkPointClassOver y
  rw [residueFieldOfClass_pointClass_mkPointClassOver] at h
  obtain ⟨g, h1, h2⟩ := Desingularization.AbsorbingWords.GaussPointIsometries.exists_isometricAut_smul_embeddingClass_eq (P := Q) (Q := Q) (fun _ => rfl) τ
    fun f hf => (h _ ⟨f, hf, rfl⟩).symm
  exact ⟨g, Subtype.ext h1, h2⟩

theorem exists_smul_eq [IsAlgClosed κ] (hn : Algebra.trdeg k K ≤ n) (y y' : Desingularization.AbsorbingWords.PointClassOver k κ v) :
    ∃ g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ), g • y = y' := by
  obtain ⟨P, hP, rfl⟩ := exists_eq_mkPointClassOver y
  obtain ⟨Q, hQ, rfl⟩ := exists_eq_mkPointClassOver y'
  have h : ∀ f, ‖Q f‖ = ‖P f‖ := fun f => (hQ f).trans (hP f).symm
  obtain ⟨τ, hτ⟩ := Desingularization.AbsorbingWords.GaussPointIsometries.exists_algEquiv_coeff_zero_eq h (Desingularization.AbsorbingWords.GaussPointIsometries.isRkFinite_residueIntermediateField hn P)
  obtain ⟨g, h1, -⟩ := Desingularization.AbsorbingWords.GaussPointIsometries.exists_isometricAut_smul_embeddingClass_eq h τ hτ
  exact ⟨g, Subtype.ext h1⟩

theorem exists_grTrivialAut_smul_eq_coeff_mem_closureField [IsAlgClosed κ] (hn : Algebra.trdeg k K ≤ n) (y₀ : Desingularization.AbsorbingWords.PointClassOver k κ v)
    (L : IntermediateField k κ) :
    ∃ (ρ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (D : Set κ),
      (ρ : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ) ∧ D.Finite ∧ ρ • y₀ = Desingularization.AbsorbingWords.mkPointClassOver P hP ∧
      ∀ f γ, (P f).coeff γ ∈ range (algebraMap (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField L D) κ) := by
  obtain ⟨Q, hQ, rfl⟩ := exists_eq_mkPointClassOver y₀
  obtain ⟨ρ, hρ, D, hD, h⟩ := Desingularization.AbsorbingWords.GaussPointIsometries.exists_grTrivialAut_coeff_mem_closure_finite hn Q
  refine ⟨⟨ρ, Desingularization.AbsorbingWords.grTrivialAut_le_isometricAut hρ⟩, _, comp_mem_pointsOver _ hQ, D, hρ, hD, rfl, fun f γ => ?_⟩
  rw [Desingularization.AbsorbingWords.AlgebraicClosureMatroid.range_algebraMap_closureField, Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closure_eq_closure_union_range_algebraMap (K := k)]
  exact (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).closure_subset_closure subset_union_right (h f γ)

theorem residueAut_conj {ρ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)} (hρ : (ρ : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) : Desingularization.AbsorbingWords.GaussPointIsometries.residueAut (ρ⁻¹ * g * ρ) = Desingularization.AbsorbingWords.GaussPointIsometries.residueAut g := by
  rw [map_mul, map_mul, map_inv, Desingularization.AbsorbingWords.GaussPointIsometries.residueAut_eq_one_of_mem_grTrivialAut hρ, inv_one, one_mul, mul_one]

theorem conj_smul_eq_iff {G Y : Type*} [Group G] [MulAction G Y] {ρ g : G} {y : Y} :
    (ρ⁻¹ * g * ρ) • y = y ↔ g • ρ • y = ρ • y := by
  rw [mul_smul, mul_smul, inv_smul_eq_iff]

theorem exists_isFlat_eRk_le_trdeg_fixing [IsAlgClosed κ] (hn : Algebra.trdeg k K ≤ n) (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite univ)
    (y₀ y : Desingularization.AbsorbingWords.PointClassOver k κ v) (S : Set κ) (fS : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite S)
    (hS : ∀ g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ), g • y₀ = y₀ → (∀ c ∈ S, Desingularization.AbsorbingWords.GaussPointIsometries.residueAut g c = c) → g • y = y) :
    ∃ S' : Set κ, (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid (residueFieldOfClass (pointClass y₀)) κ).IsFlat S' ∧ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid (residueFieldOfClass (pointClass y₀)) κ).eRk S' ≤ n ∧
      ∀ g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ), g • y₀ = y₀ → (∀ c ∈ S', Desingularization.AbsorbingWords.GaussPointIsometries.residueAut g c = c) → g • y = y := by
  obtain ⟨ρ, P, hP, D, hρ, hD, e, hc⟩ := exists_grTrivialAut_smul_eq_coeff_mem_closureField hn y₀ (residueFieldOfClass (pointClass y₀))
  refine exists_isFlat_eRk_le_of_mulAction Desingularization.AbsorbingWords.GaussPointIsometries.residueAut _ y₀ (fun h => hinf ((Desingularization.AbsorbingWords.isRkFinite_intermediateField_iff (residueFieldOfClass_isRkFinite hn _)).1 h))
    (fun g hg => residueAut_apply_of_mem_residueFieldOfClass g _ (by rw [← pointClass_smul, hg])) (fun τ => ?_)
    (Matroid.isRkFinite_of_finite _ hD) (fun y hy => ?_) y S
    ((Desingularization.AbsorbingWords.isRkFinite_intermediateField_iff (residueFieldOfClass_isRkFinite hn _)).2 fS) hS
  · obtain ⟨g, h1, h2⟩ := exists_smul_eq_self_residueAut_eq y₀ (τ.restrictScalars k) fun c hc => τ.commutes ⟨c, hc⟩
    exact ⟨g, h1, fun c => by rw [h2]; rfl⟩
  obtain ⟨A, h1, h2, h3⟩ := exists_support_rank_le_trdeg k K (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField (residueFieldOfClass (pointClass y₀)) D) κ n hn P hc (ρ • y).1
    fun g hg hf => congrArg Subtype.val ((conj_smul_eq_iff (y := y) (g := g) (ρ := ρ)).1 (hy (ρ⁻¹ * g * ρ) (conj_smul_eq_iff.2 (by
      rw [e]
      exact Subtype.ext (congrArg Desingularization.AbsorbingWords.embeddingClass (AlgHom.ext hf)))) fun c => by
        rw [residueAut_conj hρ, Desingularization.AbsorbingWords.GaussPointIsometries.residueAut_eq_one_of_mem_grTrivialAut hg]; rfl))
  refine ⟨A, h1, h2, fun g hg hA => ?_⟩
  let σ : κ ≃ₐ[Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField (residueFieldOfClass (pointClass y₀)) D] κ := AlgEquiv.ofRingEquiv (f := (Desingularization.AbsorbingWords.GaussPointIsometries.residueAut g).toRingEquiv)
    fun x => hA _ (h1.closure ▸ Desingularization.AbsorbingWords.FixingPairSubgroups.algebraMap_mem_algebraicMatroid_closure A x)
  have h4 : (ρ⁻¹ * Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHom k σ * ρ) • y = y := conj_smul_eq_iff.2 (Subtype.ext (h3 σ hA))
  have h5 : (ρ⁻¹ * Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHom k σ * ρ) • y₀ = y₀ := conj_smul_eq_iff.2 (by
    rw [e]
    exact Subtype.ext (congrArg Desingularization.AbsorbingWords.embeddingClass (Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHom_comp_of_coeff_mem_range P hc σ)))
  have h6 : Desingularization.AbsorbingWords.GaussPointIsometries.residueAut (ρ⁻¹ * Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHom k σ * ρ) = Desingularization.AbsorbingWords.GaussPointIsometries.residueAut g := by
    rw [residueAut_conj hρ]
    exact AlgEquiv.ext (Desingularization.AbsorbingWords.GaussPointIsometries.residueAut_coeffAutHom σ)
  have h7 := hy ((ρ⁻¹ * Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHom k σ * ρ)⁻¹ * g) (by rw [mul_smul, hg, inv_smul_eq_iff, h5])
    fun c => by rw [map_mul, map_inv, h6, inv_mul_cancel]; rfl
  rwa [mul_smul, inv_smul_eq_iff, h4] at h7

end Desingularization.SemistableReduction.EquivariantActions.PointClassResidueField
