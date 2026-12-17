import Desingularization.SemistableReduction.PolydiscInvariance.PullbackSubalgebraIsPoint
import Desingularization.SemistableReduction.PolydiscInvariance.ImageDirectionDefs
open scoped NNReal
namespace Desingularization.SemistableReduction.CubeTranslations.GaussTupleEmbedding
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
universe u

variable {k K Ω : Type u} [Field k] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {η : Desingularization.LogRegularModels.SeminormPoint k K} {P : K →ₐ[k] Ω}

theorem normValuation_eq_nnnorm (z : Ω) : normValuation Ω z = ‖z‖₊ := rfl

theorem radiusPow_eq_prod {j : ℕ} (ρ : Fin j → ℝ) (d : Fin j →₀ ℕ) : radiusPow ρ d = ∏ i, ρ i ^ d i := by
  unfold radiusPow
  exact Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

theorem finite_trdeg_of_essFiniteType (hK : Algebra.EssFiniteType k K) : Algebra.trdeg k K < Cardinal.aleph0 := by
  have : Algebra.IsAlgebraic (Algebra.EssFiniteType.subalgebra k K) K :=
    IsLocalization.isAlgebraic K (Algebra.EssFiniteType.submonoid k K)
  have := Algebra.IsAlgebraic.trdeg_le_cardinalMk (R := k) (A := K)
    (s := (Algebra.EssFiniteType.finset k K : Set K))
  exact lt_of_le_of_lt (by simpa using this) Cardinal.natCast_lt_aleph0

theorem isGaussTuple_map_of_isIsometricEmbedding {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (hP : IsIsometricEmbedding η P)
    (hG : ∀ (F : MvPolynomial (Fin j) K₀) (d : Fin j →₀ ℕ),
      η.v ((F.coeff d : K₀) : K) * radiusPow (fun i => η.v (χ i)) d ≤ η.v (MvPolynomial.eval₂ (K₀.val : K₀ →+* K) χ F)) :
    IsGaussTuple (normValuation Ω) (K₀.map P).val (fun i => P (χ i)) (fun i => ‖P (χ i)‖₊) := by
  refine ⟨fun i => rfl, fun p d => ?_⟩
  set e : K₀ ≃ₐ[k] K₀.map P := IntermediateField.equivMap K₀ P
  have he : ∀ x : K₀.map P, P ((e.symm x : K₀) : K) = (x : Ω) := fun x => by
    have h1 : ((e (e.symm x) : K₀.map P) : Ω) = P ((e.symm x : K₀) : K) := rfl
    rw [← h1, e.apply_symm_apply]
  have hF := hG (p.map (e.symm : K₀.map P →+* K₀)) d
  rw [MvPolynomial.coeff_map, radiusPow_eq_prod] at hF
  have hcomp : (P : K →+* Ω).comp ((K₀.val : K₀ →+* K).comp (e.symm : K₀.map P →+* K₀)) =
      ((K₀.map P).val : K₀.map P →+* Ω) := by
    ext x; exact he x
  have hev : P (MvPolynomial.eval₂ (K₀.val : K₀ →+* K) χ (p.map (e.symm : K₀.map P →+* K₀))) =
      MvPolynomial.eval₂ ((K₀.map P).val : K₀.map P →+* Ω) (fun i => P (χ i)) p := by
    rw [MvPolynomial.eval₂_map]
    have := MvPolynomial.eval₂_comp_left (P : K →+* Ω) ((K₀.val : K₀ →+* K).comp (e.symm : K₀.map P →+* K₀)) χ p
    rw [hcomp] at this
    exact this
  simp only [← hP.2] at hF
  rw [hev] at hF
  change ‖P ((e.symm (p.coeff d) : K₀) : K)‖ * _ ≤ _ at hF
  rw [he] at hF
  rw [← NNReal.coe_le_coe]
  push_cast
  exact hF

theorem isImageField_adjoinTuple_map {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (hV : IsPureTranscendentalExtension K₀.val χ) :
    IsImageField P (adjoinTuple (K₀.map P) (fun i => P (χ i))) := by
  intro z
  constructor
  · intro hz
    have hle : adjoinTuple (K₀.map P) (fun i => P (χ i)) ≤ P.fieldRange := by
      refine sup_le ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩; exact ⟨x, rfl⟩
      · rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩; exact ⟨χ i, rfl⟩
    obtain ⟨f, hf⟩ := hle hz
    exact ⟨f, hf⟩
  · rintro ⟨f, rfl⟩
    have hf : f ∈ IntermediateField.adjoin k (Set.range K₀.val ∪ Set.range χ) := by
      rw [hV.2]; trivial
    have hmap : (IntermediateField.adjoin k (Set.range K₀.val ∪ Set.range χ)).map P ≤
        adjoinTuple (K₀.map P) (fun i => P (χ i)) := by
      rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
      rintro _ ⟨y, hy, rfl⟩
      rcases hy with ⟨x, rfl⟩ | ⟨i, rfl⟩
      · exact (le_sup_left : K₀.map P ≤ _) ⟨x, x.2, rfl⟩
      · exact (le_sup_right : _ ≤ adjoinTuple (K₀.map P) (fun i => P (χ i)))
          (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
    exact hmap ⟨f, hf, rfl⟩

theorem isAffineModel_map {L : IntermediateField k Ω} (hP : IsIsometricEmbedding η P) (hL : IsImageField P L) (A : Subalgebra k K)
    (hfg : A.FG) (hle : ∀ f ∈ A, η.v f ≤ 1) (hfr : SpansFractionField A) : IsAffineModel (normValuation Ω) L (A.map P) := by
  refine ⟨hfg.map P, ?_, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · rintro _ ⟨a, ha, rfl⟩
    have := hle a ha
    rw [PullbackChart.toFun_eq_normValuation_map hP] at this
    exact_mod_cast this
  · obtain ⟨f, rfl⟩ := (hL z).1 hz
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hfr f
    exact ⟨P a, ⟨a, ha, rfl⟩, P b, ⟨b, hb, rfl⟩, map_div₀ P a b⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact (hL _).2 ⟨a / b, map_div₀ P a b⟩

theorem algebraicIndependent_of_isGaussTuple {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {r : Fin j → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) K₀.val T r) (hr : ∀ i, r i ≠ 0) : AlgebraicIndependent K₀ T := by
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  intro p hp
  ext d
  have h := hG.2 p d
  have hp' : MvPolynomial.eval₂ (K₀.val : K₀ →+* Ω) T p = 0 := by
    rw [MvPolynomial.aeval_def] at hp; exact hp
  rw [hp', map_zero] at h
  have hprod : (∏ i, r i ^ d i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hr i)
  have h0 : normValuation Ω (K₀.val (p.coeff d)) = 0 := by
    rcases mul_eq_zero.1 (le_antisymm h zero_le) with h1 | h1
    · exact h1
    · exact absurd h1 hprod
  rw [map_eq_zero] at h0
  simpa using h0

end Desingularization.SemistableReduction.CubeTranslations.GaussTupleEmbedding
