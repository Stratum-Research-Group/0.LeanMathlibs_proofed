import Desingularization.SemistableReduction.GoodOpenLoci.FoldrFlow
import Desingularization.SemistableReduction.EquivariantFamilies.WordActionFold
open Set
open scoped NNReal

namespace Desingularization.SemistableReduction.OneParameterFlows.TransformedEmbeddingFlows
open Desingularization.SemistableReduction.EquivariantActions Desingularization.AbsorbingWords Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.SemistableReduction.EquivariantActions.PointClassResidueField Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid
universe u
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ] {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {N : ℕ}
variable {I : Type*} {E : I → Type*} [∀ i, NormedField (E i)] [∀ i, IsUltrametricDist (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) (normAbsoluteValue K) N} {n : ℕ}
  {S : Desingularization.AbsorbingWords.MoveSystem k κ (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.PointClassOver k κ (normAbsoluteValue K)) (Desingularization.AbsorbingWords.GradedEmbedding k κ (normAbsoluteValue K)) I N n}

section
variable [CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ)] [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)] {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀}
  {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  {u : ∀ y₀ : Desingularization.AbsorbingWords.PointClassOver k κ (normAbsoluteValue K), MvPolynomial (Fin (M * N)) (S.L (S.xi y₀))}
  {h : ∀ y₀ : Desingularization.AbsorbingWords.PointClassOver k κ (normAbsoluteValue K), (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀} (hExt : ExtendsEquivariantly S R sh u h)
  {e : ℕ} (A : Desingularization.AbsorbingWords.GradedEmbedding k κ (normAbsoluteValue K) → Fin e → Fin (M * N) → κ)
  (hα : ∀ y₀ j, MvPolynomial.aeval (A (S.xi y₀) j) (u y₀) ≠ 0)
  (Θb : (Fin e → κ) → Desingularization.AbsorbingWords.PointClassOver k κ (normAbsoluteValue K) → Desingularization.AbsorbingWords.PointClassOver k κ (normAbsoluteValue K))
  (hΘ : ∀ y₀ s (y : S.Fiber y₀), Θb s y.1 = ((Desingularization.AbsorbingWords.valueWord (h y₀) (fun _ => 1) (A (S.xi y₀)) s).1 y).1)
  (ℓ : Fin e → HenselianPointAction k (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
  (hstep : ∀ j P hP (s : Desingularization.AbsorbingWords.RealHahnSeries κ), ‖s‖ ≤ 1 → ∃ hQ,
    ((h (Desingularization.AbsorbingWords.mkPointClassOver P hP) (A (S.xi (Desingularization.AbsorbingWords.mkPointClassOver P hP)) j) (s.coeff 0)).1 ⟨Desingularization.AbsorbingWords.mkPointClassOver P hP, rfl⟩).1 =
      Desingularization.AbsorbingWords.mkPointClassOver ((ℓ j).act P ![s]) hQ)
include hExt hα hΘ hstep

theorem mkPointClassOver_foldr_act_eq {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) (s : Fin e → Desingularization.AbsorbingWords.RealHahnSeries κ)
    (hs : ∀ i, ‖s i‖ ≤ 1) :
    Desingularization.AbsorbingWords.mkPointClassOver ((List.finRange e).foldr (fun i Q => (ℓ i).act Q ![s i]) P) (foldr_act_mem_pointsOver ℓ s hs _ hP) =
      Θb (fun i => (s i).coeff 0) (Desingularization.AbsorbingWords.mkPointClassOver P hP) := by
  let X := {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ // Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)}
  let act : Fin e → X → X := fun j x =>
    ⟨(ℓ j).act x.1 ![s j], act_mem_pointsOver (ℓ j) x.2 fun i => by fin_cases i; exact hs j⟩
  have hfold : ∀ (l : List (Fin e)) (x : X),
      (l.foldr act x).1 = l.foldr (fun i Q => (ℓ i).act Q ![s i]) x.1 := by
    intro l x
    induction l with
    | nil => rfl
    | cons j l ih => simp only [List.foldr_cons, act, ih]
  have key := map_foldr_finRange_eq_flow hExt A hα Θb hΘ (fun i => (s i).coeff 0)
    (fun x : X => Desingularization.AbsorbingWords.mkPointClassOver x.1 x.2) act (fun j x => by
      obtain ⟨hQ, he⟩ := hstep j x.1 x.2 (s j) (hs j)
      exact he.symm) ⟨P, hP⟩
  rw [← key]
  exact mkPointClassOver_congr _ _ (hfold (List.finRange e) ⟨P, hP⟩).symm

variable (Θ : HenselianPointAction k (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) e)
  (hfold : ∀ P s, IsPointOverValuation (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) P → (∀ i, ‖s i‖ ≤ 1) →
    Θ.act P s = (List.finRange e).foldr (fun i Q => (ℓ i).act Q ![s i]) P)
include hfold

theorem exists_mkPointClassOver_act_eq {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) (s : Fin e → Desingularization.AbsorbingWords.RealHahnSeries κ)
    (hs : ∀ i, ‖s i‖ ≤ 1) : ∃ hQ, Desingularization.AbsorbingWords.mkPointClassOver (Θ.act P s) hQ = Θb (fun i => (s i).coeff 0) (Desingularization.AbsorbingWords.mkPointClassOver P hP) := by
  rw [hfold P s (isPointOverValuation_of_mem_pointsOver hP) hs]
  exact ⟨_, mkPointClassOver_foldr_act_eq hExt A hα Θb hΘ ℓ hstep hP s hs⟩

theorem isNear_act_act_add (hadd : ∀ s t y, Θb (s + t) y = Θb s (Θb t y)) {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) (s c : Fin e → Desingularization.AbsorbingWords.RealHahnSeries κ) (hs : ∀ i, ‖s i‖ ≤ 1) (hc : ∀ i, ‖c i‖ ≤ 1) :
    Desingularization.SemistableReduction.FormalFlows.IsNear (Θ.act (Θ.act P s) c) (Θ.act P (s + c)) := by
  obtain ⟨h1, e1⟩ := exists_mkPointClassOver_act_eq hExt A hα Θb hΘ ℓ hstep Θ hfold hP s hs
  obtain ⟨h2, e2⟩ := exists_mkPointClassOver_act_eq hExt A hα Θb hΘ ℓ hstep Θ hfold h1 c hc
  have hsc : ∀ i, ‖(s + c) i‖ ≤ 1 := fun i => norm_add_le_one (hs i) (hc i)
  obtain ⟨h3, e3⟩ := exists_mkPointClassOver_act_eq hExt A hα Θb hΘ ℓ hstep Θ hfold hP (s + c) hsc
  refine isNear_iff.2 (isNear_of_mkPointClassOver_eq (hP := h2) (hQ := h3) ?_)
  rw [e2, e1, e3, ← hadd]
  congr 1
  funext i
  simp only [Pi.add_apply, Desingularization.AbsorbingWords.RealHahnSeries.coeff_add]
  ring

theorem exists_not_isNear_act (hne : ∀ y, ∃ s, Θb s y ≠ y) {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) :
    ∃ s : Fin e → Desingularization.AbsorbingWords.RealHahnSeries κ, (∀ i, ‖s i‖ ≤ 1) ∧ ¬ Desingularization.SemistableReduction.FormalFlows.IsNear P (Θ.act P s) := by
  obtain ⟨sb, hsb⟩ := hne (Desingularization.AbsorbingWords.mkPointClassOver P hP)
  refine ⟨fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (sb i), fun i => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _, fun hn => hsb ?_⟩
  obtain ⟨h1, e1⟩ := exists_mkPointClassOver_act_eq hExt A hα Θb hΘ ℓ hstep Θ hfold hP _ fun i => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one (sb i)
  have e2 : (fun i => (Desingularization.AbsorbingWords.RealHahnSeries.C (sb i)).coeff 0) = sb := funext fun i => Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero _
  rw [e2] at e1
  rw [← e1]
  exact (mkPointClassOver_eq_of_isNear hP h1 (isNear_iff.1 hn)).symm

theorem isNear_act_of_isTransformedEmbedding_of_movePreservesIndex (hC : IsAttachedSystem T S) (t : I) (hgt : S.MovePreservesIndex t)
    (hcomm : ∀ i b s y, S.MovePreservesIndex i → S.IsLegal y b →
      Θb s (S.mv (i, true) b y) = S.mv (i, true) b (Θb s y))
    {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) {a' : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {s : Fin e → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hs : ∀ i, ‖s i‖ ≤ 1) {Q₁ Q₂ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h1 : (T t).IsTransformedEmbedding true a' Q Q₁)
    (h2 : (T t).IsTransformedEmbedding true a' (Θ.act Q s) Q₂) : Desingularization.SemistableReduction.FormalFlows.IsNear (Θ.act Q₁ s) Q₂ := by
  have hQ₁ := Desingularization.AbsorbingWords.GaussPointIsometries.mem_pointsOver_of_isTransformedEmbedding h1
  obtain ⟨hΘQ, eΘQ⟩ := exists_mkPointClassOver_act_eq hExt A hα Θb hΘ ℓ hstep Θ hfold hQ s hs
  obtain ⟨hΘQ₁, eΘQ₁⟩ := exists_mkPointClassOver_act_eq hExt A hα Θb hΘ ℓ hstep Θ hfold hQ₁ s hs
  have m1 := move_mkPointClassOver_of_isTransformedEmbedding hC hQ h1
  have m2 := move_mkPointClassOver_of_isTransformedEmbedding hC hΘQ h2
  refine isNear_iff.2 (isNear_of_mkPointClassOver_eq (hP := hΘQ₁) (hQ := Desingularization.AbsorbingWords.GaussPointIsometries.mem_pointsOver_of_isTransformedEmbedding h2) ?_)
  rw [eΘQ₁, ← m1, hcomm t _ _ _ hgt (isLegal_of_isTransformedEmbedding hC hQ h1), ← eΘQ, m2]

theorem isNear_act_of_isTransformedEmbedding_of_comm (hC : IsAttachedSystem T S) (t : I) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K))
    {a' : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {s s' : Fin e → Desingularization.AbsorbingWords.RealHahnSeries κ} (hs : ∀ i, ‖s i‖ ≤ 1) (hs' : ∀ i, ‖s' i‖ ≤ 1)
    (hcm : Θb (fun i => (s i).coeff 0) (S.mv (t, true) (fun j => (a' j).coeff 0) (Desingularization.AbsorbingWords.mkPointClassOver Q hQ)) =
      S.mv (t, true) (fun j => (a' j).coeff 0) (Θb (fun i => (s' i).coeff 0) (Desingularization.AbsorbingWords.mkPointClassOver Q hQ)))
    {Q₁ Q₂ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h1 : (T t).IsTransformedEmbedding true a' Q Q₁)
    (h2 : (T t).IsTransformedEmbedding true a' (Θ.act Q s') Q₂) : Desingularization.SemistableReduction.FormalFlows.IsNear (Θ.act Q₁ s) Q₂ := by
  have hQ₁ := Desingularization.AbsorbingWords.GaussPointIsometries.mem_pointsOver_of_isTransformedEmbedding h1
  obtain ⟨hΘQ, eΘQ⟩ := exists_mkPointClassOver_act_eq hExt A hα Θb hΘ ℓ hstep Θ hfold hQ s' hs'
  obtain ⟨hΘQ₁, eΘQ₁⟩ := exists_mkPointClassOver_act_eq hExt A hα Θb hΘ ℓ hstep Θ hfold hQ₁ s hs
  have m1 := move_mkPointClassOver_of_isTransformedEmbedding hC hQ h1
  have m2 := move_mkPointClassOver_of_isTransformedEmbedding hC hΘQ h2
  refine isNear_iff.2 (isNear_of_mkPointClassOver_eq (hP := hΘQ₁) (hQ := Desingularization.AbsorbingWords.GaussPointIsometries.mem_pointsOver_of_isTransformedEmbedding h2) ?_)
  rw [eΘQ₁, ← m1, hcm, ← eΘQ, m2]

end

end Desingularization.SemistableReduction.OneParameterFlows.TransformedEmbeddingFlows
