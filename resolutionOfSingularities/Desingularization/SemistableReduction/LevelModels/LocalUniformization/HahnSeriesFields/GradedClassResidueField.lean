import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussPointMoves
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.FiberGroupAction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AlgebraicCoefficientClosure
open Set

open Pointwise

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid

section
variable {k K κ : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ] {n : ℕ}

instance instIsScalarTowerIntermediateField (L : IntermediateField k κ) (M : IntermediateField L κ) : IsScalarTower k M κ :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem exists_isFlat_eRk_le_stabilizing_of_lift [IsAlgClosed κ] {𝒜 Y : Type*} [Group 𝒜] [MulAction 𝒜 Y]
    (r : 𝒜 →* (κ ≃ₐ[k] κ)) (L : IntermediateField k κ) (y₀ : Y)
    (hinf : ¬ (algebraicMatroid L κ).IsRkFinite univ) (hfix : ∀ g : 𝒜, g • y₀ = y₀ → ∀ c ∈ L, r g c = c)
    (hlift : ∀ τ : κ ≃ₐ[L] κ, ∃ g : 𝒜, g • y₀ = y₀ ∧ ∀ c, r g c = τ c)
    {D : Set κ} (hDRkFinite : (algebraicMatroid L κ).IsRkFinite D)
    (hkey : ∀ y : Y, (∀ g : 𝒜, g • y₀ = y₀ → (∀ c, r g c = c) → g • y = y) →
      ∃ A, (algebraicMatroid (matroidClosureField L D) κ).IsFlat A ∧ (algebraicMatroid (matroidClosureField L D) κ).eRk A ≤ n ∧
        ∀ g : 𝒜, g • y₀ = y₀ → (∀ c ∈ A, r g c = c) → g • y = y)
    (y : Y) (S : Set κ) (fS : (algebraicMatroid L κ).IsRkFinite S)
    (hS : ∀ g : 𝒜, g • y₀ = y₀ → (∀ c ∈ S, r g c = c) → g • y = y) :
    ∃ S' : Set κ, (algebraicMatroid L κ).IsFlat S' ∧ (algebraicMatroid L κ).eRk S' ≤ n ∧
      ∀ g : 𝒜, g • y₀ = y₀ → (∀ c ∈ S', r g c = c) → g • y = y := by
  let Γ := MulAction.stabilizer 𝒜 y₀
  let : MulAction Γ κ := MulAction.compHom κ (r.comp (MulAction.stabilizer 𝒜 y₀).subtype)
  let rL : Γ → κ ≃ₐ[L] κ := fun g =>
    AlgEquiv.ofRingEquiv (f := (r g).toRingEquiv) fun x => hfix g g.2 x x.2
  have hl : ∀ τ : κ ≃ₐ[L] κ, ∃ g : Γ, ∀ c, g • c = τ c := fun τ =>
    let ⟨g, h1, h2⟩ := hlift τ
    ⟨⟨g, h1⟩, h2⟩
  have hG := algebraicMatroidIsHomogeneous L κ hinf
  have hΓ : IsHomogeneousMatroidAction Γ (algebraicMatroid L κ) := by
    refine ⟨rfl, fun g T => hG.eRk_smul (rL g) T, fun g T => hG.closure_smul (rL g) T,
      fun A B C fA fB fC => ?_, fun A B C σ hA fB fC hσ i1 i2 => ?_, hG.canon⟩
    · obtain ⟨τ, h1, h2⟩ := hG.free A B C fA fB fC
      obtain ⟨g, hg⟩ := hl τ
      refine ⟨g, mem_fixingSubgroup_iff.2 fun a ha => (hg a).trans (mem_fixingSubgroup_iff.1 h1 a ha), ?_⟩
      have : g • C = τ • C := image_congr fun c _ => hg c
      rwa [this]
    · obtain ⟨τ, h1, h2⟩ := hG.stat A B C (rL σ) hA fB fC
        (mem_fixingSubgroup_iff.2 ((mem_fixingSubgroup_iff (σ := σ)).1 hσ)) i1 i2
      obtain ⟨g, hg⟩ := hl τ
      exact ⟨g, mem_fixingSubgroup_iff.2 fun a ha => (hg a).trans (mem_fixingSubgroup_iff.1 h1 a ha),
        fun x hx => (hg x).trans (h2 x hx)⟩
  obtain ⟨h1, h2, -⟩ := TypeStabilizer.leastSupport_spec hΓ (y := y) ⟨_, isFiniteRankFlat_closure fS, fun g hg =>
    hS g g.2 fun c hc => hg ((algebraicMatroid L κ).subset_closure S (subset_univ _) hc)⟩
  refine ⟨_, h1.1, ?_, fun g hg hc => h2 ⟨g, hg⟩ fun c h => hc c h⟩
  obtain ⟨σ, -, hσ⟩ := hΓ.free ∅ D _ (Matroid.isRkFinite_of_finite _ finite_empty) hDRkFinite h1.2
  have h3 := supports_smul σ h2
  obtain ⟨A, hA1, hA2, hA3⟩ := hkey (σ • y) fun g hg hc => h3 ⟨g, hg⟩ fun c _ => hc c
  have hA4 := eRk_union_eq_eRk_add_eRk_matroidClosureField (κ₀ := L) D A
  have fA : (algebraicMatroid L κ).IsRkFinite (D ∪ A) :=
    (isRkFinite_matroidClosureField_iff hDRkFinite).1 (Matroid.eRk_lt_top_iff.1 (hA2.trans_lt (ENat.natCast_lt_top n)))
  have h4 := (TypeStabilizer.leastSupport_spec hΓ (y := σ • y) ⟨_, hΓ.isFiniteRankFlat_smul σ h1, h3⟩).2.2 (D ∪ A) fA
    fun g hg => hA3 g g.2 fun c hc => hg (Or.inr hc)
  rw [hΓ.leastSupport_smul] at h4
  have h5 : (algebraicMatroid L κ).eRk (σ • leastSupport Γ (algebraicMatroid L κ) y ∪ D) ≤ (algebraicMatroid L κ).eRk (D ∪ A) := by
    rw [← (algebraicMatroid L κ).eRk_closure_eq (D ∪ A)]
    exact (algebraicMatroid L κ).eRk_mono (union_subset h4 (subset_closure_of_subset rfl subset_union_left))
  simp only [IsIndepOver, union_empty, empty_union, Matroid.eRk_empty, add_zero] at hσ
  rw [hσ, hA4, hΓ.eRk_smul, add_comm] at h5
  exact ((ENat.add_le_add_iff_left hDRkFinite.eRk_lt_top.ne).1 h5).trans hA2

end

section
variable {k K κ : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k (RealHahnSeriesField κ)] {n : ℕ}
variable {v : AbsoluteValue K ℝ}

theorem exists_eq_pointClass (y : PointClass k κ v) : ∃ Q hQ, y = pointClass Q hQ :=
  let ⟨Q, hQ, e⟩ := y.2
  ⟨Q, hQ, Subtype.ext e⟩

theorem comp_mem_pointsOverValuation (g : isometries k (RealHahnSeriesField κ)) {Q : K →ₐ[k] RealHahnSeriesField κ} (hQ : Q ∈ pointsOverValuation k κ v) :
    ((g : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) : RealHahnSeriesField κ →ₐ[k] RealHahnSeriesField κ).comp Q ∈ pointsOverValuation k κ v :=
  fun f => (isometries.norm_apply g (Q f)).trans (hQ f)

theorem smul_pointClass (g : isometries k (RealHahnSeriesField κ)) {Q : K →ₐ[k] RealHahnSeriesField κ} (hQ : Q ∈ pointsOverValuation k κ v) :
    g • pointClass Q hQ = pointClass _ (comp_mem_pointsOverValuation g hQ) := rfl

theorem coe_smul (g : isometries k (RealHahnSeriesField κ)) (y : PointClass k κ v) : (g • y).1 = g • y.1 := rfl

noncomputable def gradedClass (y : PointClass k κ v) : GradedEmbedding k κ v :=
  Quotient.mk (sameGradedSetoid k κ v) ⟨y.2.choose, y.2.choose_spec.1⟩

theorem gradedClass_pointClass (Q : K →ₐ[k] RealHahnSeriesField κ) (hQ : Q ∈ pointsOverValuation k κ v) :
    gradedClass (pointClass Q hQ) = Quotient.mk (sameGradedSetoid k κ v) ⟨Q, hQ⟩ :=
  Quotient.sound (toNearQuotient_eq_iff.1 (pointClass Q hQ).2.choose_spec.2.symm).hasSameLeadingTerms

theorem gradedClass_pointClass_eq_iff {P Q : K →ₐ[k] RealHahnSeriesField κ} (hP : P ∈ pointsOverValuation k κ v) (hQ : Q ∈ pointsOverValuation k κ v) :
    gradedClass (pointClass P hP) = gradedClass (pointClass Q hQ) ↔ HasSameLeadingTerms P Q := by
  rw [gradedClass_pointClass, gradedClass_pointClass]
  exact Quotient.eq

theorem gradedClass_smul (g : isometries k (RealHahnSeriesField κ)) (y : PointClass k κ v) : gradedClass (g • y) = g • gradedClass y := by
  obtain ⟨Q, hQ, rfl⟩ := exists_eq_pointClass y
  rw [smul_pointClass, gradedClass_pointClass, gradedClass_pointClass]
  rfl

theorem smul_eq_of_mem_gradedTrivial {g : isometries k (RealHahnSeriesField κ)} (hg : (g : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) ∈ gradedTrivial k (RealHahnSeriesField κ)) (x : GradedEmbedding k κ v) :
    g • x = x := Quotient.inductionOn x fun Q =>
  Quotient.sound (hasSameLeadingTerms_comp_of_mem_gradedTrivial Q.1 hg).symm

end

section
variable {k K κ : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ] {n : ℕ}
variable {v : AbsoluteValue K ℝ}

theorem conj_smul_eq_iff {G Y : Type*} [Group G] [MulAction G Y] {ρ g : G} {y : Y} :
    (ρ⁻¹ * g * ρ) • y = y ↔ g • ρ • y = ρ • y := by
  rw [mul_smul, mul_smul, inv_smul_eq_iff]

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass
