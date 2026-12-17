import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.SpecializationSubring
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GradedEmbeddingStabilization
open Set MvPolynomial

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure

open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid

theorem not_isRkFinite_matroidClosureField {k κ : Type*} [Field k] [Field κ] [Algebra k κ] {L : IntermediateField k κ}
    (hL : (algebraicMatroid k κ).IsRkFinite L) (hinf : ¬ (algebraicMatroid k κ).IsRkFinite univ) {D : Set κ}
    (hD : D.Finite) : ¬ (algebraicMatroid (matroidClosureField L D) κ).IsRkFinite univ := by
  intro h
  apply hinf
  refine (isRkFinite_intermediateField_iff hL).1 ?_
  have e := eRk_union_eq_eRk_add_eRk_matroidClosureField (κ₀ := L) D univ
  rw [union_univ] at e
  rw [← Matroid.eRk_lt_top_iff, e]
  exact WithTop.add_lt_top.2 ⟨Matroid.eRk_lt_top_iff.2 (Matroid.isRkFinite_of_finite _ hD),
    Matroid.eRk_lt_top_iff.2 h⟩

section
universe uk
variable {k₀ k : Type uk} [Field k₀] {K κ I : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k₀ κ] [Algebra k₀ k] [Algebra k (RealHahnSeriesField κ)] [hT : CoeffsInBaseField k₀ k κ]
  {v : AbsoluteValue K ℝ} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, GaussPointFamily k (E i) v N}
  {S : MoveSystem k₀ κ (isometries k (RealHahnSeriesField κ)) (PointClass k κ v) (GradedEmbedding k κ v) I N nS} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  (hc : IsAttachedSystem T S) (St : WordBaseData S R sh) {ι : Type}

namespace WordBaseData

theorem composeClassMaps_smul_of_residueAction_eq_one (Λ : List (LetterParams ι (M * N))) (x : ι → κ) (y : PointClass k κ v)
    (hu : ∀ l ∈ Λ, aeval (x ∘ l.1) (St.reducedDenominator hc y) ≠ 0) (ρ : isometries k (RealHahnSeriesField κ)) (hρ : S.res ρ = 1) :
    St.composeClassMaps hc Λ x (ρ • y) = ρ • St.composeClassMaps hc Λ x y := by
  have := St.composeClassMaps_smul hc Λ x y hu ρ
  rw [hρ] at this
  exact this

theorem composeClassMaps_eq_of_specializes [IsAlgClosed κ] (hinf : ¬ (algebraicMatroid k₀ κ).IsRkFinite univ) {n0 : ℕ}
    (hn : Algebra.trdeg k K ≤ n0) [Finite ι] (y : PointClass k κ v) (Λ₁ Λ₂ : List (LetterParams ι (M * N)))
    (x x' : ι → κ) (hsp : ∀ f : MvPolynomial ι (S.L (S.xi y)), aeval x f = 0 → aeval x' f = 0)
    (hu : ∀ l ∈ Λ₁ ++ Λ₂, aeval (x ∘ l.1) (St.reducedDenominator hc y) ≠ 0)
    (hu' : ∀ l ∈ Λ₁ ++ Λ₂, aeval (x' ∘ l.1) (St.reducedDenominator hc y) ≠ 0)
    (heq : St.composeClassMaps hc Λ₁ x y = St.composeClassMaps hc Λ₂ x y) :
    St.composeClassMaps hc Λ₁ x' y = St.composeClassMaps hc Λ₂ x' y := by
  classical
  set L := S.L (S.xi y)
  obtain ⟨ρ, P, hP, D, hρ, hD, hρy, hcoef⟩ := CoeffsInBaseField.exists_gradedTrivial_smul_eq_pointClass_coeff_mem hn y L
  have hρS : ρ ∈ S.Gp := (hc.2.2.1 ρ).2 hρ
  have hres1 : S.res ρ = 1 := S.Gp_res ρ hρS
  have hxi1 : S.xi (pointClass P hP) = S.xi y := by
    rw [← hρy, S.xi_smul, S.Gp_xi ρ hρS]
  have hu1 : ∀ l ∈ Λ₁ ++ Λ₂, aeval (x ∘ l.1) (St.reducedDenominator hc (pointClass P hP)) ≠ 0 := fun l hl => by
    rw [St.aeval_reducedDenominator_of_grade_eq hc hxi1]; exact hu l hl
  have hu1' : ∀ l ∈ Λ₁ ++ Λ₂, aeval (x' ∘ l.1) (St.reducedDenominator hc (pointClass P hP)) ≠ 0 := fun l hl => by
    rw [St.aeval_reducedDenominator_of_grade_eq hc hxi1]; exact hu' l hl
  have sub₁ : ∀ l ∈ Λ₁, l ∈ Λ₁ ++ Λ₂ := fun l hl => List.mem_append_left _ hl
  have sub₂ : ∀ l ∈ Λ₂, l ∈ Λ₁ ++ Λ₂ := fun l hl => List.mem_append_right _ hl
  suffices H1 : St.composeClassMaps hc Λ₁ x' (pointClass P hP) = St.composeClassMaps hc Λ₂ x' (pointClass P hP) by
    rw [← hρy, St.composeClassMaps_smul_of_residueAction_eq_one hc Λ₁ x' y (fun l hl => hu' l (sub₁ l hl)) ρ hres1,
      St.composeClassMaps_smul_of_residueAction_eq_one hc Λ₂ x' y (fun l hl => hu' l (sub₂ l hl)) ρ hres1] at H1
    exact smul_left_cancel ρ H1
  have heq1 : St.composeClassMaps hc Λ₁ x (pointClass P hP) = St.composeClassMaps hc Λ₂ x (pointClass P hP) := by
    rw [← hρy, St.composeClassMaps_smul_of_residueAction_eq_one hc Λ₁ x y (fun l hl => hu l (sub₁ l hl)) ρ hres1,
      St.composeClassMaps_smul_of_residueAction_eq_one hc Λ₂ x y (fun l hl => hu l (sub₂ l hl)) ρ hres1, heq]
  set κ₀ := matroidClosureField L D
  have hinf₀ : ¬ (algebraicMatroid κ₀ κ).IsRkFinite univ := not_isRkFinite_matroidClosureField (S.L_fin _) hinf hD
  obtain ⟨τ, hτ⟩ := exists_algEquiv_specialization κ₀ hinf₀ x x' hsp
  let τk : κ ≃ₐ[k₀] κ := τ.restrictScalars k₀
  have hfix : ∀ c ∈ S.L (S.xi (pointClass P hP)), τk c = c := fun c hc' => by
    rw [hxi1] at hc'
    exact τ.commutes ⟨c, hc'⟩
  obtain ⟨g, hgy, hgres⟩ := S.lift (pointClass P hP) τk hfix
  have hτx : ∀ Λ : List (LetterParams ι (M * N)), (∀ l ∈ Λ, l ∈ Λ₁ ++ Λ₂) →
      St.composeClassMaps hc Λ (fun i => τ (x i)) (pointClass P hP) = g • St.composeClassMaps hc Λ x (pointClass P hP) := fun Λ hΛ => by
    have := St.composeClassMaps_smul hc Λ x (pointClass P hP) (fun l hl => hu1 l (hΛ l hl)) g
    rw [hgy, hgres] at this
    exact this
  have heqτ : St.composeClassMaps hc Λ₁ (fun i => τ (x i)) (pointClass P hP) =
      St.composeClassMaps hc Λ₂ (fun i => τ (x i)) (pointClass P hP) := by
    rw [hτx Λ₁ sub₁, hτx Λ₂ sub₂, heq1]
  let Gl : LetterParams ι (M * N) → MvPolynomial ι κ₀ := fun l =>
    rename l.1 (MvPolynomial.map (algebraMap L κ₀) (St.reducedDenominator hc y))
  have hGl : ∀ (z : ι → κ) (l : LetterParams ι (M * N)), aeval z (Gl l) = aeval (z ∘ l.1) (St.reducedDenominator hc y) :=
    fun z l => by
    simp only [Gl, aeval_rename, aeval_map_algebraMap]
  have hτa : ∀ l : LetterParams ι (M * N), aeval ((fun i => τ (x i)) ∘ l.1) (St.reducedDenominator hc y) = τ (aeval (x ∘ l.1) (St.reducedDenominator hc y)) :=
    fun l => (MvPolynomial.comp_aeval_apply (f := x ∘ l.1) τ.toAlgHom (St.reducedDenominator hc y)).symm
  let G : Set (MvPolynomial ι κ₀) := {q | ∃ l ∈ Λ₁ ++ Λ₂, q = Gl l}
  have hG : ∀ q ∈ G, aeval (fun i => τ (x i)) q ≠ 0 ∧ aeval x' q ≠ 0 := by
    rintro _ ⟨l, hl, rfl⟩
    rw [hGl, hGl, hτa]
    exact ⟨(map_ne_zero _).2 (hu l hl), hu' l hl⟩
  obtain ⟨Rs, φ, hφc, hφz, hφG⟩ := exists_subring_ringHom_of_specializes (fun i => τ (x i)) x' hτ G hG
  have hφk : ∀ a : k₀, ∃ hm : algebraMap k₀ κ a ∈ Rs, φ ⟨_, hm⟩ = algebraMap k₀ κ a := fun a => by
    obtain ⟨h1, h2⟩ := hφc (algebraMap L κ₀ (algebraMap k₀ L a))
    have e : algebraMap κ₀ κ (algebraMap L κ₀ (algebraMap k₀ L a)) = algebraMap k₀ κ a := by
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    refine ⟨e ▸ h1, ?_⟩
    have : (⟨algebraMap k₀ κ a, e ▸ h1⟩ : Rs) = ⟨_, h1⟩ := Subtype.ext e.symm
    rw [this, h2, e]
  have hPR : ∀ f γ, (P f).coeff γ ∈ Rs := fun f γ => by
    obtain ⟨c, hc'⟩ := hcoef f γ
    rw [← hc']; exact (hφc c).1
  have hPφ : ∀ f γ (h : (P f).coeff γ ∈ Rs), φ ⟨_, h⟩ = (P f).coeff γ := fun f γ h => by
    obtain ⟨c, hc'⟩ := hcoef f γ
    obtain ⟨h', e⟩ := hφc c
    have : (⟨(P f).coeff γ, h⟩ : Rs) = ⟨algebraMap κ₀ κ c, h'⟩ := Subtype.ext hc'.symm
    rw [this, e, hc']
  have hPlc : ∀ f : K, f ≠ 0 → ∃ d ∈ Rs, d * (P f).coeff (P f).order = 1 := fun f hf => by
    obtain ⟨c, hc'⟩ := hcoef f (P f).order
    have hP0 : P f ≠ 0 := by rw [← norm_ne_zero_iff, hP f]; simpa using hf
    have hc0 : c ≠ 0 := by
      rintro rfl; rw [map_zero] at hc'; exact RealHahnSeriesField.coeff_order_ne_zero hP0 hc'.symm
    refine ⟨algebraMap κ₀ κ c⁻¹, (hφc c⁻¹).1, ?_⟩
    rw [← hc', ← map_mul, inv_mul_cancel₀ hc0, map_one]
  have hxR : ∀ i, τ (x i) ∈ Rs := fun i => (hφz i).1
  have hxφ : ∀ i, φ ⟨τ (x i), hxR i⟩ = x' i := fun i => (hφz i).2
  have hue : ∀ Λ : List (LetterParams ι (M * N)), (∀ l ∈ Λ, l ∈ Λ₁ ++ Λ₂) →
      ∀ l ∈ Λ, ∃ e ∈ Rs, e * aeval ((fun i => τ (x i)) ∘ l.1) (St.reducedDenominator hc (pointClass P hP)) = 1 :=
    fun Λ hΛ l hl => by
      obtain ⟨e, he, he1⟩ := hφG (Gl l) ⟨l, hΛ l hl, rfl⟩
      refine ⟨e, he, ?_⟩
      rw [St.aeval_reducedDenominator_of_grade_eq hc hxi1, ← hGl]; exact he1
  obtain ⟨hm₁, -, hφ₁⟩ := St.mapCoeffComp_wordPoint hc Rs φ hφk hP rfl hPR hPφ hPlc _ x' hxR hxφ Λ₁
    (hue Λ₁ sub₁) (fun l hl => hu1' l (sub₁ l hl))
  obtain ⟨hm₂, -, hφ₂⟩ := St.mapCoeffComp_wordPoint hc Rs φ hφk hP rfl hPR hPφ hPlc _ x' hxR hxφ Λ₂
    (hue Λ₂ sub₂) (fun l hl => hu1' l (sub₂ l hl))
  have huτ : ∀ l ∈ Λ₁ ++ Λ₂, aeval ((fun i => τ (x i)) ∘ l.1) (St.reducedDenominator hc (pointClass P hP)) ≠ 0 :=
    fun l hl => by
      rw [St.aeval_reducedDenominator_of_grade_eq hc hxi1, hτa]; exact (map_ne_zero _).2 (hu l hl)
  rw [St.composeClassMaps_eq_pointClass_wordPoint hc Λ₁ _ (fun l hl => huτ l (sub₁ l hl)) hP rfl,
    St.composeClassMaps_eq_pointClass_wordPoint hc Λ₂ _ (fun l hl => huτ l (sub₂ l hl)) hP rfl] at heqτ
  rw [St.composeClassMaps_eq_pointClass_wordPoint hc Λ₁ _ (fun l hl => hu1' l (sub₁ l hl)) hP rfl,
    St.composeClassMaps_eq_pointClass_wordPoint hc Λ₂ _ (fun l hl => hu1' l (sub₂ l hl)) hP rfl]
  have hnear : IsNear (St.wordPoint Λ₁ (fun i => τ (x i)) P) (St.wordPoint Λ₂ (fun i => τ (x i)) P) :=
    toNearQuotient_eq_iff.1 (congrArg Subtype.val heqτ)
  have hn' := isNear_mapCoeffComp Rs φ hφk (St.wordPoint_mem Λ₁ _ hP) (St.wordPoint_mem Λ₂ _ hP) hm₁ hm₂ hnear
    (by rw [hφ₁]; exact St.wordPoint_mem Λ₁ x' hP)
  rw [hφ₁, hφ₂] at hn'
  exact Subtype.ext (toNearQuotient_eq_iff.2 hn')

end WordBaseData

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure
