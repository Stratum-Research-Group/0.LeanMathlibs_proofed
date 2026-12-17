import Desingularization.SemistableReduction.StableCharts.VariablesCloseOnGenericBall
open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
namespace GenericBallPoints

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem exists_preimage_mem_localizationAtCenter_of_mem_chart (Z : LaterGaussExtension Y) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))
    (hH₀ : (Z.R₁.R : Set Ω) = localizationSetAtCenter (normValuation Ω) (Algebra.adjoin k ((fun f => Z.Qb f) '' (H₀ : Set _))))
    (y : Ω) (hy : y ∈ Z.R₁.R) : ∃ g B' : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, Z.Qb g = y ∧ ‖Z.Qb B'‖ = 1 ∧
      ∀ ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω, ‖ϑ B'‖ = 1 →
        ϑ g ∈ localizationSetAtCenter (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (H₀ : Set _))) := by
  have hy' : y ∈ localizationSetAtCenter (normValuation Ω) (Algebra.adjoin k ((fun f => Z.Qb f) '' (H₀ : Set _))) := by
    rw [← hH₀]; exact hy
  obtain ⟨A, hA, B, hB, wB, rfl⟩ := hy'
  have hmap : ∀ φ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω,
      Algebra.adjoin k ((fun f => φ f) '' (H₀ : Set _)) = (Algebra.adjoin k (H₀ : Set _)).map φ :=
    fun φ => (AlgHom.map_adjoin φ _).symm
  rw [hmap] at hA hB
  obtain ⟨A', hA', rfl⟩ := Subalgebra.mem_map.mp hA
  obtain ⟨B', hB', rfl⟩ := Subalgebra.mem_map.mp hB
  have nB : ‖Z.Qb B'‖ = 1 := by
    change ‖Z.Qb B'‖₊ = 1 at wB
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) wB
    simpa using this
  refine ⟨A' / B', B', by rw [map_div₀], nB, fun ϑ hϑ => ?_⟩
  rw [map_div₀]
  refine ⟨ϑ A', ?_, ϑ B', ?_, ?_, rfl⟩
  · rw [hmap]; exact Subalgebra.mem_map.mpr ⟨A', hA', rfl⟩
  · rw [hmap]; exact Subalgebra.mem_map.mpr ⟨B', hB', rfl⟩
  · change ‖ϑ B'‖₊ = 1; exact NNReal.eq (by simpa using hϑ)

theorem variables_mem_adjoinTuple (Z : LaterGaussExtension Y) (l : Fin (Z.m + 1)) : parameterAndGaussVariables Z l ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := by
  refine Fin.cases ?_ (fun j => ?_) l
  · exact (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b)
      ((le_sup_right : IntermediateField.adjoin k _ ≤ adjoinTuple K ![Y.u])
        (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩))
  · exact (le_sup_right : IntermediateField.adjoin k _ ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b)
      (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩)

theorem extendedEmbedding_variables (Z : LaterGaussExtension Y) (l : Fin (Z.m + 1)) : Z.Qb ⟨parameterAndGaussVariables Z l, variables_mem_adjoinTuple Z l⟩ = parameterAndGaussVariables Z l := by
  refine Fin.cases ?_ (fun j => ?_) l
  · have hu : Y.u ∈ adjoinTuple K ![Y.u] :=
      (le_sup_right : IntermediateField.adjoin k _ ≤ adjoinTuple K ![Y.u])
        (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩)
    rw [Z.Qb_Q ⟨Y.u, hu⟩ _ rfl, Y.Q_u _ rfl]; rfl
  · exact Z.Qb_b j _ rfl

theorem isTrueForGenericSpecialization_norm_sub_variables_lt (Z : LaterGaussExtension Y) (j : Fin Z.m) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))
    (hH₀ : (Z.R₁.R : Set Ω) = localizationSetAtCenter (normValuation Ω) (Algebra.adjoin k ((fun f => Z.Qb f) '' (H₀ : Set _))))
    (l : Fin (Z.m + 1)) (hIF : Z.R₁.IsMultipleOfFullMonomial (parameterAndGaussVariables Z l)) :
    IsTrueForGenericSpecialization Z j H₀ fun _ _ C' S => ∀ Q ∈ ballPoints Z C' S, ‖Q.2 l - parameterAndGaussVariables Z l‖ < ‖parameterAndGaussVariables Z l‖ := by
  have huR : parameterAndGaussVariables Z l ∈ Z.R₁.R := mem_localRing_of_isMultipleOfFullMonomial Z.R₁ _ hIF
  obtain ⟨e, he, we, cc, hcu⟩ := isMonomial_variables Z l
  obtain ⟨gu, Bu, hgu, nBu, tu⟩ := exists_preimage_mem_localizationAtCenter_of_mem_chart Z H₀ hH₀ _ huR
  obtain ⟨ge, Be, hge, nBe, te⟩ := exists_preimage_mem_localizationAtCenter_of_mem_chart Z H₀ hH₀ _ he
  classical
  refine ⟨{Bu, Be, ge}, fun c ϑ C' S hG hn Q hQ => ?_⟩
  obtain ⟨hTh, hCR, ⟨hr, hx⟩, -, -, -, -, hS⟩ := hG
  have nB : ∀ h ∈ ({Bu, Be, ge} : Finset _), ‖ϑ h‖ = ‖Z.Qb h‖ := hn
  have inj : Function.Injective Z.Qb := Z.Qb.toRingHom.injective
  have gu_eq : gu = ⟨parameterAndGaussVariables Z l, variables_mem_adjoinTuple Z l⟩ := inj (by rw [hgu, extendedEmbedding_variables])
  have ϑu : ϑ ⟨parameterAndGaussVariables Z l, variables_mem_adjoinTuple Z l⟩ = parameterAndGaussVariables Z l := hTh.2 l _ rfl
  have hCRs : ∀ f, f ∈ localizationSetAtCenter (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (H₀ : Set _))) →
      f ∈ C'.R := by
    intro f hf; rw [← SetLike.mem_coe, hCR]; exact hf
  have uC : parameterAndGaussVariables Z l ∈ C'.R := by
    have := tu ϑ (by rw [nB Bu (by simp), nBu])
    rw [gu_eq, ϑu] at this
    exact hCRs _ this
  have eC : ϑ ge ∈ C'.R := hCRs _ (te ϑ (by rw [nB Be (by simp), nBe]))
  have eN : ‖ϑ ge‖ = 1 := by
    rw [nB ge (by simp), hge]
    change ‖e‖₊ = 1 at we
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) we
    simpa using this
  choose fx hfx using hx
  have hprod : ∀ φ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω, φ (ge * ∏ i, fx i ^ cc (Fin.cast hr i)) =
      φ ge * ∏ i, φ (fx i) ^ cc (Fin.cast hr i) := by
    intro φ; rw [map_mul, map_prod]; simp only [map_zpow₀]
  have hrel : ⟨parameterAndGaussVariables Z l, variables_mem_adjoinTuple Z l⟩ = ge * ∏ i, fx i ^ cc (Fin.cast hr i) := by
    apply inj
    rw [extendedEmbedding_variables, hprod, hge]
    refine hcu.trans ?_
    congr 1
    rw [← (finCongr hr).prod_comp fun j => Z.R₁.x j ^ cc j]
    exact Finset.prod_congr rfl fun i _ => by rw [(hfx i).1]; rfl
  have umono : C'.IsMonomial (parameterAndGaussVariables Z l) := by
    refine ⟨ϑ ge, eC, by change ‖ϑ ge‖₊ = 1; exact NNReal.eq (by simpa using eN),
      fun i => cc (Fin.cast hr i), ?_⟩
    calc parameterAndGaussVariables Z l = ϑ ⟨parameterAndGaussVariables Z l, variables_mem_adjoinTuple Z l⟩ := ϑu.symm
      _ = ϑ (ge * ∏ i, fx i ^ cc (Fin.cast hr i)) := by rw [hrel]
      _ = ϑ ge * ∏ i, C'.x i ^ cc (Fin.cast hr i) := by
        rw [hprod]; congr 1; exact Finset.prod_congr rfl fun i _ => by rw [(hfx i).2]
  obtain ⟨π, hπ, -, -, hv⟩ := hQ
  have hRS : C'.R ≤ S := fun f hf => by
    rw [← SetLike.mem_coe, hS]; exact StableToricRefinement.mem_localHenselization_of_mem _ _ f hf
  let z : S := ⟨parameterAndGaussVariables Z l, hRS uC⟩
  rw [hv l z rfl]
  have := norm_sub_lt_norm_of_isMonomial C' S hRS S.val π (fun f _ h1 => by
      have := hπ.1 f; simp only [Subalgebra.coe_val]; rw [h1]
      change ‖π f - f‖₊ < 1 at this; exact_mod_cast this)
    (fun i f hf => by
      have := hπ.2 i f hf; simp only [Subalgebra.coe_val]; rw [← hf] at this
      change ‖π f - f‖₊ < ‖(f : Ω)‖₊ at this; exact_mod_cast this) z umono
  simpa [z] using this

theorem varsCloseOnReadBall : VarsCloseOnReadBall (X := X) (Y := Y) := by
  intro Z j _ D H₀ hc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hIF, -, -, -, hH₀⟩ := hc
  classical
  choose H hH using fun l => isTrueForGenericSpecialization_norm_sub_variables_lt Z j H₀ hH₀ l (hIF l)
  refine ⟨Finset.univ.biUnion H, fun c ϑ C' S hG hn Q hQ l => ?_⟩
  exact hH l c ϑ C' S hG
    (fun h hh => hn h (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, hh⟩)) Q hQ

end GenericBallPoints
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
