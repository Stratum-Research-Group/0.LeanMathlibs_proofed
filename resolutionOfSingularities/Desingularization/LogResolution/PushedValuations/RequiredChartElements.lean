import Desingularization.LogResolution.PushedValuations.AffineModelExtension
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedRefinement
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
namespace GaussGroundField
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

open Classical in
noncomputable def extendByZero (Y : PushedValuationWithFamilies X) (z : Ω) : Ω := if h : z ∈ K then baseAlgHom Y ⟨z, h⟩ else 0

variable [Desingularization.LogResolution.IsPerfectPrimeField k]

noncomputable def affineModelGenerators (X : ChartTower p K a FF ℓA) : Finset Ω :=
  Classical.choose (Classical.choose_spec X.thirdChart_isCenterOfFiniteType).1.1.2.2

open Classical in
noncomputable def requiredChartElements (Y : PushedValuationWithFamilies X) : Finset Ω :=
  (affineModelGenerators X).image (extendByZero Y) ∪ Finset.univ.image (fun l => extendByZero Y (X.C₃.x l)) ∪
    Finset.univ.image (fun l => extendByZero Y (X.C₃.y l)) ∪ {extendByZero Y ((X.ν₃ : K) : Ω) / Y.u}

theorem extendByZero_eq_baseAlgHom (Y : PushedValuationWithFamilies X) {z : Ω} (h : z ∈ K) : extendByZero Y z = baseAlgHom Y ⟨z, h⟩ := by
  unfold extendByZero; rw [dif_pos h]

theorem extendByZero_mem_fieldRange (Y : PushedValuationWithFamilies X) (z : Ω) : extendByZero Y z ∈ Y.Q.fieldRange := by
  unfold extendByZero; split_ifs with h
  · exact baseAlgHom_mem_fieldRange Y _
  · exact zero_mem _

theorem gaussVariable_mem_fieldRange (Y : PushedValuationWithFamilies X) : Y.u ∈ Y.Q.fieldRange :=
  AlgHom.mem_fieldRange.2 ⟨⟨Y.u, gaussVariable_mem_adjoinTuple Y⟩, Y.Q_u _ rfl⟩

open Classical in
theorem mem_adjoinTuple_of_mem_requiredChartElements_union (Y : PushedValuationWithFamilies X) {m : ℕ} (b : Fin m → Ω) :
    ∀ ψ ∈ requiredChartElements Y ∪ insert Y.u (Finset.univ.image b), ψ ∈ adjoinTuple Y.Q.fieldRange b := by
  intro ψ hψ
  have hle : Y.Q.fieldRange ≤ adjoinTuple Y.Q.fieldRange b := le_sup_left
  simp only [requiredChartElements, Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_singleton] at hψ
  rcases hψ with (((⟨z, -, rfl⟩ | ⟨l, rfl⟩) | ⟨l, rfl⟩) | rfl) | (rfl | ⟨i, rfl⟩)
  · exact hle (extendByZero_mem_fieldRange Y z)
  · exact hle (extendByZero_mem_fieldRange Y _)
  · exact hle (extendByZero_mem_fieldRange Y _)
  · exact div_mem (hle (extendByZero_mem_fieldRange Y _)) (hle (gaussVariable_mem_fieldRange Y))
  · exact hle (gaussVariable_mem_fieldRange Y)
  · exact mem_adjoinTuple _ b i

section
variable {L' : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L')

theorem isMultipleOfFullMonomial_zero : C.IsMultipleOfFullMonomial 0 := by
  unfold ValuationChart.IsMultipleOfFullMonomial; rw [zero_div]; exact zero_mem _

theorem affineModelGenerators_spec (X : ChartTower p K a FF ℓA) :
    Classical.choose X.thirdChart_isCenterOfFiniteType = Algebra.adjoin k ((κg : Set Ω) ∪ (affineModelGenerators X : Set Ω)) :=
  Classical.choose_spec (Classical.choose_spec X.thirdChart_isCenterOfFiniteType).1.1.2.2

theorem extendByZero_mem_requiredChartElements_of_mem_affineModelGenerators (Y : PushedValuationWithFamilies X) {z : Ω} (hz : z ∈ affineModelGenerators X) : extendByZero Y z ∈ requiredChartElements Y := by
  classical
  unfold requiredChartElements
  exact Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz)))

theorem extendByZero_monomialCoords_mem_requiredChartElements (Y : PushedValuationWithFamilies X) (l : Fin X.C₃.r) : extendByZero Y (X.C₃.x l) ∈ requiredChartElements Y := by
  classical
  unfold requiredChartElements
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ l))))

theorem extendByZero_paramCoords_mem_requiredChartElements (Y : PushedValuationWithFamilies X) (l : Fin X.C₃.c) : extendByZero Y (X.C₃.y l) ∈ requiredChartElements Y := by
  classical
  unfold requiredChartElements
  exact Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ l)))

theorem extendByZero_thirdScale_div_mem_requiredChartElements (Y : PushedValuationWithFamilies X) : extendByZero Y ((X.ν₃ : K) : Ω) / Y.u ∈ requiredChartElements Y := by
  classical
  unfold requiredChartElements
  exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

theorem baseAlgHom_mem_centerRing_of_isAdaptedMonomial [CompleteSpace Ω] (Y : PushedValuationWithFamilies X) (hS : ∀ ψ ∈ requiredChartElements Y, ψ ≠ 0 → C.IsAdaptedMonomial ψ)
    (hκ : ∀ c ∈ Y.pushedGround, c ∈ C.R) :
    ∀ z : K, (z : Ω) ∈ X.C₃.R → baseAlgHom Y z ∈ C.R := by
  have hsp := Classical.choose_spec X.thirdChart_isCenterOfFiniteType
  set B := Classical.choose X.thirdChart_isCenterOfFiniteType with hBdef
  have hBR : ∀ z ∈ B, z ∈ X.C₃.R := fun z hz => by
    rw [← SetLike.mem_coe, hsp.2]; exact ⟨z, hz, 1, one_mem _, by simp, by simp⟩
  let T : Subalgebra k Ω := (C.R.comap (baseAlgHom Y)).map K.val
  have hBT : B ≤ T := by
    rw [hBdef, affineModelGenerators_spec X]
    refine Algebra.adjoin_le ?_
    rintro z (hz | hz)
    · have hzK : z ∈ K := X.mem_of_mem_ground z hz
      refine ⟨⟨z, hzK⟩, hκ _ ⟨inclusion le_sup_left ⟨z, hzK⟩, hz, rfl⟩, rfl⟩
    · have hzB : z ∈ B := by rw [hBdef, affineModelGenerators_spec X]; exact Algebra.subset_adjoin (Or.inr hz)
      have hzK : z ∈ K := mem_of_mem_centerRing_thirdChart (hBR z hzB)
      have hzR := hBR z hzB
      have hm := extendByZero_mem_requiredChartElements_of_mem_affineModelGenerators Y hz
      rw [extendByZero_eq_baseAlgHom Y hzK] at hm
      refine ⟨⟨z, hzK⟩, ?_, rfl⟩
      show baseAlgHom Y ⟨z, hzK⟩ ∈ C.R
      by_cases h0 : baseAlgHom Y ⟨z, hzK⟩ = 0
      · rw [h0]; exact zero_mem _
      · exact (hS _ hm h0).2.1 (norm_baseAlgHom_le_one Y ⟨z, hzK⟩ hzR)
  have hBq : ∀ z (hz : z ∈ B), baseAlgHom Y ⟨z, mem_of_mem_centerRing_thirdChart (hBR z hz)⟩ ∈ C.R := by
    intro z hz
    obtain ⟨y, hy, hyz⟩ := hBT hz
    have : y = ⟨z, mem_of_mem_centerRing_thirdChart (hBR z hz)⟩ := Subtype.ext hyz
    rw [← this]; exact hy
  intro f hf
  have hf' : (f : Ω) ∈ centerLocalization (normValuation Ω) B := by rw [← hsp.2]; exact hf
  obtain ⟨g, hg, h, hh, hh1, hfe⟩ := hf'
  have hgK := mem_of_mem_centerRing_thirdChart (hBR g hg)
  have hhK := mem_of_mem_centerRing_thirdChart (hBR h hh)
  have hfe' : f = ⟨g, hgK⟩ / ⟨h, hhK⟩ := Subtype.ext (by rw [hfe]; rfl)
  rw [hfe', map_div₀, div_eq_mul_inv]
  have h1 : ‖h‖ = 1 := by have := congrArg (fun x : ℝ≥0 => (x : ℝ)) hh1; simpa using this
  have hq1 : ‖baseAlgHom Y ⟨h, hhK⟩‖₊ = 1 := by
    have := norm_baseAlgHom_eq_one Y ⟨h, hhK⟩ (hBR h hh) h1
    exact Subtype.ext this
  exact C.R.mul_mem (hBq g hg) (MonomialElements.inv_mem_centerRing_of_nnnorm_eq_one C (hBq h hh) hq1)

theorem isMultipleOfFullMonomial_and_isMonomial_baseAlgHom_monomialCoords [CompleteSpace Ω] (Y : PushedValuationWithFamilies X) (hS : ∀ ψ ∈ requiredChartElements Y, ψ ≠ 0 → C.IsAdaptedMonomial ψ)
    (l : Fin X.C₃.r) :
    C.IsMultipleOfFullMonomial (baseAlgHom Y ⟨X.C₃.x l, monomialCoords_thirdChart_mem l⟩) ∧ C.IsMonomial (baseAlgHom Y ⟨X.C₃.x l, monomialCoords_thirdChart_mem l⟩) := by
  have hm := extendByZero_monomialCoords_mem_requiredChartElements Y l
  rw [extendByZero_eq_baseAlgHom Y (monomialCoords_thirdChart_mem l)] at hm
  have h0 : baseAlgHom Y ⟨X.C₃.x l, monomialCoords_thirdChart_mem l⟩ ≠ 0 := baseAlgHom_ne_zero Y _ (X.C₃.valIndep.1 l)
  have hlt : ‖X.C₃.x l‖ < 1 := by
    have := (X.C₃.x_mem l).2
    have h2 : ‖X.C₃.x l‖₊ < 1 := this
    exact_mod_cast h2
  refine ⟨(hS _ hm h0).2.2 ?_, (hS _ hm h0).1⟩
  have := norm_baseAlgHom_lt_one Y ⟨X.C₃.x l, monomialCoords_thirdChart_mem l⟩ (X.C₃.x_mem l).1 hlt
  show ‖baseAlgHom Y ⟨X.C₃.x l, monomialCoords_thirdChart_mem l⟩‖₊ < 1
  exact_mod_cast this

theorem isMultipleOfFullMonomial_baseAlgHom_paramCoords [CompleteSpace Ω] (Y : PushedValuationWithFamilies X) (hS : ∀ ψ ∈ requiredChartElements Y, ψ ≠ 0 → C.IsAdaptedMonomial ψ)
    (l : Fin X.C₃.c) :
    C.IsMultipleOfFullMonomial (baseAlgHom Y ⟨X.C₃.y l, paramCoords_thirdChart_mem l⟩) := by
  have hm := extendByZero_paramCoords_mem_requiredChartElements Y l
  rw [extendByZero_eq_baseAlgHom Y (paramCoords_thirdChart_mem l)] at hm
  by_cases h0 : baseAlgHom Y ⟨X.C₃.y l, paramCoords_thirdChart_mem l⟩ = 0
  · rw [h0]; exact isMultipleOfFullMonomial_zero C
  have hlt : ‖X.C₃.y l‖ < 1 := by
    have := (X.C₃.y_mem l).2
    have h2 : ‖X.C₃.y l‖₊ < 1 := this
    exact_mod_cast h2
  refine (hS _ hm h0).2.2 ?_
  have := norm_baseAlgHom_lt_one Y ⟨X.C₃.y l, paramCoords_thirdChart_mem l⟩ (X.C₃.y_mem l).1 hlt
  show ‖baseAlgHom Y ⟨X.C₃.y l, paramCoords_thirdChart_mem l⟩‖₊ < 1
  exact_mod_cast this

end

theorem extension_mem_centerRing_and_thirdScale_div_isMultiple [CompleteSpace Ω] (Y : PushedValuationWithFamilies X) {m : ℕ} {bZ : Fin m → Ω}
    (Qb : adjoinTuple (adjoinTuple K ![Y.u]) bZ →ₐ[k] Ω)
    (hQ : ∀ (f : adjoinTuple K ![Y.u]) (f' : adjoinTuple (adjoinTuple K ![Y.u]) bZ), (f : Ω) = f' → Qb f' = Y.Q f)
    {L' : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L') (hS : ∀ ψ ∈ requiredChartElements Y, ψ ≠ 0 → C.IsAdaptedMonomial ψ)
    (hκ : ∀ c ∈ Y.pushedGround, c ∈ C.R) :
    (∀ f : adjoinTuple (adjoinTuple K ![Y.u]) bZ, (f : Ω) ∈ X.C₃.R → Qb f ∈ C.R ∧ (‖(f : Ω)‖ < 1 → C.IsMultipleOfFullMonomial (Qb f)) ∧
      (X.C₃.IsMonomial (f : Ω) → C.IsMonomial (Qb f))) ∧
    (∀ f : adjoinTuple (adjoinTuple K ![Y.u]) bZ, (f : Ω) = ((X.ν₃ : K) : Ω) / Y.u → C.IsMultipleOfFullMonomial (Qb f)) := by
  have hR := baseAlgHom_mem_centerRing_of_isAdaptedMonomial C Y hS hκ
  have hx := isMultipleOfFullMonomial_and_isMonomial_baseAlgHom_monomialCoords C Y hS
  have hy := isMultipleOfFullMonomial_baseAlgHom_paramCoords C Y hS
  have hQK : ∀ (z : K) (f : adjoinTuple (adjoinTuple K ![Y.u]) bZ), (f : Ω) = z → Qb f = baseAlgHom Y z := by
    intro z f hf
    rw [baseAlgHom_apply]
    exact hQ _ _ (by rw [IntermediateField.coe_inclusion]; exact hf.symm)
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · have hfK := mem_of_mem_centerRing_thirdChart hf
    rw [hQK ⟨f, hfK⟩ f rfl]
    exact ⟨hR _ hf, fun h1 => isMultipleOfFullMonomial_baseAlgHom_of_norm_lt_one C Y hR (fun l => (hx l).1) hy _ hf h1,
      fun hm => isMonomial_baseAlgHom C Y hR (fun l => (hx l).2) _ hm⟩
  · set ν : Ω := ((X.ν₃ : K) : Ω) with hνdef
    have hνK : ν ∈ K := (X.ν₃ : K).2
    have hνR : ν ∈ X.C₃.R := X.ν₃.2
    have hν' : ν ∈ adjoinTuple (adjoinTuple K ![Y.u]) bZ :=
      (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) bZ) ((le_sup_left : K ≤ adjoinTuple K ![Y.u]) hνK)
    have hu' : Y.u ∈ adjoinTuple (adjoinTuple K ![Y.u]) bZ :=
      (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) bZ) (gaussVariable_mem_adjoinTuple Y)
    have hfe : f = ⟨ν, hν'⟩ / ⟨Y.u, hu'⟩ := Subtype.ext (by rw [hf]; rfl)
    have e1 : Qb ⟨ν, hν'⟩ = baseAlgHom Y ⟨ν, hνK⟩ := hQK ⟨ν, hνK⟩ _ rfl
    have e2 : Qb ⟨Y.u, hu'⟩ = Y.u := by
      rw [hQ ⟨Y.u, gaussVariable_mem_adjoinTuple Y⟩ _ rfl]; exact Y.Q_u _ rfl
    have e3 : Qb f = extendByZero Y ν / Y.u := by
      rw [hfe, map_div₀, e1, e2, extendByZero_eq_baseAlgHom Y hνK]
    rw [e3]
    by_cases h0 : extendByZero Y ν / Y.u = 0
    · rw [h0]; exact isMultipleOfFullMonomial_zero C
    refine (hS _ (extendByZero_thirdScale_div_mem_requiredChartElements Y) h0).2.2 ?_
    have hmono : X.C₃.IsMonomial ν := (X.h₃ true).mono
    have hn : ‖baseAlgHom Y ⟨ν, hνK⟩‖ = ‖ν‖ := norm_baseAlgHom_eq_of_isMonomial Y ⟨ν, hνK⟩ hνR hmono
    have hn' : ‖baseAlgHom Y ⟨ν, hνK⟩‖₊ = ‖ν‖₊ := Subtype.ext hn
    have hu := (MonomialElements.nnnorm_gaussVariable_and_scaledParams Y).1
    have hlt : ‖ν‖₊ < Y.ru := by
      have h1 : X.ρ * ‖ν‖₊ ≤ 1 := X.ν_le.2.1
      have h2 : 1 < X.ρ * Y.ru := Y.ru_gt
      exact lt_of_mul_lt_mul_left (h1.trans_lt h2) (zero_le : (0 : ℝ≥0) ≤ X.ρ)
    show ‖extendByZero Y ν / Y.u‖₊ < 1
    rw [nnnorm_div, extendByZero_eq_baseAlgHom Y hνK, hn', hu]
    exact (div_lt_one Y.ru_pos).2 hlt

end GaussGroundField
end Desingularization.LogResolution.PushedBall.PushedRefinement
