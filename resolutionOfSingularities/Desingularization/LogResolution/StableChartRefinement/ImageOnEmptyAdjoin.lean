import Desingularization.LogResolution.StableChartRefinement.ContractionBound
import Desingularization.LogResolution.StableChartRefinement.LogNormalizer
import Desingularization.LogResolution.StableChartRefinement.LeadingPartsEmbedding
import Desingularization.LogResolution.StableChartRefinement.EvaluationOnAdjoin
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GroupLaw
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem adjoinTuple_empty_le (K : IntermediateField k Ω) (u : Ω) : adjoinTuple (adjoinTuple K ![u]) (![] : Fin 0 → Ω) ≤ adjoinTuple K ![u] := by
  intro x hx
  have h : IntermediateField.adjoin k (Set.range (![] : Fin 0 → Ω)) = ⊥ := by
    rw [Set.range_eq_empty, IntermediateField.adjoin_empty]
  have : adjoinTuple (adjoinTuple K ![u]) (![] : Fin 0 → Ω) = adjoinTuple K ![u] := by
    show adjoinTuple K ![u] ⊔ IntermediateField.adjoin k (Set.range (![] : Fin 0 → Ω)) = _
    rw [h, sup_bot_eq]
  rw [this] at hx
  exact hx

noncomputable def imageOnEmptyAdjoin (Y : PushedValuation X) : adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω) →ₐ[k] Ω :=
  Y.Q.comp (IntermediateField.inclusion (adjoinTuple_empty_le K Y.u))

theorem imageOnEmptyAdjoin_apply (Y : PushedValuation X) (f' : adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω)) :
    imageOnEmptyAdjoin Y f' = Y.Q (IntermediateField.inclusion (adjoinTuple_empty_le K Y.u) f') := rfl

theorem imageOnEmptyAdjoin_eq_embedding (Y : PushedValuation X) : ∀ (f : adjoinTuple K ![Y.u]) (f' : adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω)),
    (f : Ω) = f' → imageOnEmptyAdjoin Y f' = Y.Q f := by
  intro f f' e
  rw [imageOnEmptyAdjoin_apply]
  congr 1
  apply Subtype.ext
  rw [IntermediateField.coe_inclusion]
  exact e.symm

theorem fieldRange_imageOnEmptyAdjoin (Y : PushedValuation X) : (imageOnEmptyAdjoin Y).fieldRange = Y.Q.fieldRange := by
  ext z
  simp only [AlgHom.mem_fieldRange]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨⟨y, (le_sup_left : adjoinTuple K ![Y.u] ≤ _) y.2⟩, imageOnEmptyAdjoin_eq_embedding Y y _ rfl⟩

theorem movedGround_imageOnEmptyAdjoin (Y : PushedValuation X) : movedGround κg (imageOnEmptyAdjoin Y) = Y.pushedGround :=
  movedGround_congr (fun c hc => (le_sup_left : K ≤ _) (X.mem_of_mem_ground c hc))
    (fun c hc => (le_sup_left : adjoinTuple K ![Y.u] ≤ _) ((le_sup_left : K ≤ _) (X.mem_of_mem_ground c hc)))
    fun f f' _ e => imageOnEmptyAdjoin_eq_embedding Y f f' e

theorem isGaussTuple_empty {L : IntermediateField k Ω} (φ : L →ₐ[k] Ω) (r : Fin 0 → ℝ≥0) :
    IsGaussTuple (normValuation Ω) φ (![] : Fin 0 → Ω) r := by
  refine ⟨fun i => Fin.elim0 i, fun p d => ?_⟩
  have hd : d = 0 := Subsingleton.elim _ _
  subst hd
  conv_rhs => rw [MvPolynomial.eq_C_of_isEmpty p]
  simp

theorem norm_gaussVariable_le_one (Y : PushedValuation X) : ‖Y.u‖ ≤ 1 := by
  have h := Y.gauss.1 (Fin.castAdd (X.e + X.e) 0)
  rw [Fin.append_left, Fin.append_left] at h
  simp only [Matrix.cons_val_zero] at h
  have : ‖Y.u‖₊ = Y.ru := h
  have h2 : ‖Y.u‖₊ ≤ 1 := by rw [this]; exact Y.ru_lt.le
  exact_mod_cast h2

theorem isAffineModel_map_imageOnEmptyAdjoin (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) (Y : PushedValuation X) (hY : PushedHasSmallerCorank Y)
    (A₁ : Subalgebra k Ω) (hA₁ : IsAffineModel κg (normValuation Ω) K A₁) (hA₁R : (X.C₁.R : Set Ω) = centerLocalization (normValuation Ω) A₁) :
    IsAffineModel Y.pushedGround (normValuation Ω) (imageOnEmptyAdjoin Y).fieldRange (((A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range (![] : Fin 0 → Ω)))).comap
      (adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω)).val).map (imageOnEmptyAdjoin Y)) := by
  have hins : insert Y.u (Set.range (![] : Fin 0 → Ω)) = (({Y.u} : Finset Ω) : Set Ω) := by simp
  rw [hins]
  have hu1 : ∀ z ∈ ({Y.u} : Finset Ω), normValuation Ω z ≤ 1 := fun z hz => by
    rw [Finset.mem_singleton] at hz
    subst hz
    change ‖Y.u‖₊ ≤ 1
    exact_mod_cast norm_gaussVariable_le_one Y
  have hB₀ := hA₁.sup_adjoin hw {Y.u} hu1
  have hLeq : adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω) = K ⊔ IntermediateField.adjoin k (({Y.u} : Finset Ω) : Set Ω) := by
    apply le_antisymm
    · refine sup_le (sup_le le_sup_left ?_) ?_
      · rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        exact (le_sup_right : IntermediateField.adjoin k _ ≤ _) (IntermediateField.subset_adjoin k _ (by simp))
      · rw [IntermediateField.adjoin_le_iff]
        rintro x ⟨i, -⟩
        exact Fin.elim0 i
    · refine sup_le (le_sup_left.trans le_sup_left) ?_
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx
      subst hx
      exact (le_sup_left : adjoinTuple K ![Y.u] ≤ _) ((le_sup_right : IntermediateField.adjoin k _ ≤ adjoinTuple K ![Y.u])
        (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩))
  rw [← hLeq] at hB₀
  set L₀ := adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω) with hL₀
  set B₀ := A₁ ⊔ Algebra.adjoin k (({Y.u} : Finset Ω) : Set Ω) with hB₀def
  have hBL : ∀ x ∈ B₀, x ∈ L₀ := fun x hx => (hB₀.2.2 x).2 ⟨x, hx, 1, one_mem _, by simp⟩
  let T : Subalgebra k Ω :=
    { carrier := {x | ∃ h : x ∈ L₀, ‖imageOnEmptyAdjoin Y ⟨x, h⟩‖ ≤ 1}
      mul_mem' := by
        rintro x y ⟨hx, nx⟩ ⟨hy, ny⟩
        refine ⟨L₀.mul_mem hx hy, ?_⟩
        show ‖imageOnEmptyAdjoin Y (⟨x, hx⟩ * ⟨y, hy⟩)‖ ≤ 1
        rw [map_mul, norm_mul]
        exact mul_le_one₀ nx (norm_nonneg _) ny
      add_mem' := by
        rintro x y ⟨hx, nx⟩ ⟨hy, ny⟩
        refine ⟨L₀.add_mem hx hy, ?_⟩
        show ‖imageOnEmptyAdjoin Y (⟨x, hx⟩ + ⟨y, hy⟩)‖ ≤ 1
        rw [map_add]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le nx ny)
      algebraMap_mem' := fun c => by
        refine ⟨L₀.algebraMap_mem c, ?_⟩
        show ‖imageOnEmptyAdjoin Y (algebraMap k L₀ c)‖ ≤ 1
        rw [AlgHom.commutes]
        by_cases hc : c = 0
        · simp [hc]
        · exact (norm_eq_one_of_normValuation_eq_one (hw c hc)).le }
  have hBT : B₀ ≤ T := by
    refine sup_le (fun x hx => ?_) (Algebra.adjoin_le ?_)
    · have hxR : x ∈ X.C₁.R := by
        rw [← SetLike.mem_coe, hA₁R]
        exact ⟨x, hx, 1, one_mem _, by simp, by simp⟩
      have hxK : x ∈ K := mem_of_mem_centerRing X.C₁ hxR
      refine ⟨hBL x ((le_sup_left : A₁ ≤ B₀) hx), ?_⟩
      rw [imageOnEmptyAdjoin_eq_embedding Y (IntermediateField.inclusion le_sup_left ⟨x, hxK⟩) _ rfl]
      exact (hY.1 _ (MonomialElements.firstChart_centerRing_le_thirdChart X hxR)).1
    · intro x hx
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx
      subst hx
      have hu : Y.u ∈ adjoinTuple K ![Y.u] := (le_sup_right : IntermediateField.adjoin k _ ≤ adjoinTuple K ![Y.u])
        (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩)
      refine ⟨(le_sup_left : adjoinTuple K ![Y.u] ≤ L₀) hu, ?_⟩
      rw [imageOnEmptyAdjoin_eq_embedding Y ⟨Y.u, hu⟩ _ rfl, Y.Q_u ⟨Y.u, hu⟩ rfl]
      exact norm_gaussVariable_le_one Y
  rw [← movedGround_imageOnEmptyAdjoin Y]
  exact isAffineModel_map (imageOnEmptyAdjoin Y) hB₀ fun f hf => (hBT hf).2

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GroupLaw
