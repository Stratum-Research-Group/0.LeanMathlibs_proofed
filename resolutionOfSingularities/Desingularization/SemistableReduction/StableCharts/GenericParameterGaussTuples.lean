import Desingularization.SemistableReduction.StableCharts.IsometricGaussTuples
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace CompatibleAutomorphisms
open Desingularization.SemistableReduction.FormalFlows.TowerExtensions.GenericShiftDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem isGaussTuple_append_extendedEmbedding (Z : LaterGaussExtension Y) : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val (Fin.append a Y.c) 1 := by
  have hle : adjoinTuple Y.Q.fieldRange (Fin.append a Y.c) ≤
      adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange := by
    refine sup_le le_sup_right ?_
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      have h1 : a i ∈ adjoinTuple K a :=
        (le_sup_right : _ ≤ adjoinTuple K a) (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
      exact (le_sup_left : _ ≤ adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange)
        ((le_sup_left : adjoinTuple K a ≤ adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c))) h1)
    | right i =>
      rw [Fin.append_right]
      have h1 : Y.c i ∈ adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) :=
        (le_sup_right : _ ≤ adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)))
          (IntermediateField.subset_adjoin k _
            ⟨Fin.natAdd 1 (Fin.natAdd X.e i), by rw [Fin.append_right, Fin.append_right]⟩)
      exact (le_sup_left : _ ≤ adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange) h1
  exact MonomialElements.isGaussTuple_of_le (MonomialElements.fieldRange_le_adjoinTuple Z.Qb Y.Q Z.Qb_Q Z.Qb_b)
    (MonomialElements.isGaussTuple_adjoinTuple_swap Y.gauss₁ (MonomialElements.isGaussTuple_of_le hle Z.gauss))

variable {Z : LaterGaussExtension Y}

theorem adjoinTuple_map_le_adjoin_evalThroughPoint (j : Ω ≃ₐ[k] Ω) (hja : ∀ i, j (a i) = a i) (P : Point Z)
    (hP : LiesOver Z ((j : Ω →ₐ[k] Ω).comp (productChartRing Z.R₁ a).val) P) :
    adjoinTuple (Z.Qb.fieldRange.map (j : Ω →ₐ[k] Ω)) a ≤
      IntermediateField.adjoin k (Set.range (MonomialElements.evalThroughPoint P.1 P.2)) := by
  set Mf := IntermediateField.adjoin k (Set.range (MonomialElements.evalThroughPoint P.1 P.2)) with hMf
  have memC : ∀ f : productChartRing X.C₁ a, P.1 f ∈ Mf := fun f =>
    IntermediateField.subset_adjoin k _ ⟨MvPolynomial.C f, by simp [MonomialElements.evalThroughPoint_apply]⟩
  have memX : ∀ i, P.2 i ∈ Mf := fun i =>
    IntermediateField.subset_adjoin k _ ⟨MvPolynomial.X i, by simp [MonomialElements.evalThroughPoint_apply]⟩
  have hvars : ∀ i, j (parameterAndGaussVariables Z i) = P.2 i := fun i => hP.2 i ⟨parameterAndGaussVariables Z i, variables_mem_productChartRing Z i⟩ rfl
  have jQ : ∀ g (hgR : g ∈ X.C₁.R) (hgu : g ∈ adjoinTuple K ![Y.u]), j (Y.Q ⟨g, hgu⟩) ∈ Mf := by
    intro g hgR hgu
    have h3 : g ∈ X.C₃.R := secondChart_le_thirdChart X (firstChart_le_secondChart X hgR)
    have l := hP.1.1 ⟨g, mem_adjoinTuple_of_mem_thirdChart Z h3⟩ ⟨g, firstChart_le_productChartRing X hgR⟩ ⟨_, chart_le_productChartRing Z (extendedEmbedding_mem_chart_localRing Z h3)⟩ hgR rfl rfl
    have e : Z.Qb ⟨g, mem_adjoinTuple_of_mem_thirdChart Z h3⟩ = Y.Q ⟨g, hgu⟩ := Z.Qb_Q ⟨g, hgu⟩ _ rfl
    have e2 : P.1 ⟨g, firstChart_le_productChartRing X hgR⟩ = j (Y.Q ⟨g, hgu⟩) := by rw [l, ← e]; rfl
    rw [← e2]; exact memC _
  have hK : ∀ (f : K) (f' : adjoinTuple K ![Y.u]), (f : Ω) = f' → j (Y.Q f') ∈ Mf := by
    intro f f' hff'
    obtain ⟨B, hB, hR⟩ := X.C₁.aff
    obtain ⟨g, hg, h, hh, hfe⟩ := (hB.2.2 f).1 f.2
    have hBR : ∀ x ∈ B, x ∈ X.C₁.R := fun x hx => by
      have : x ∈ localizationSetAtCenter (normValuation Ω) B := ⟨x, hx, 1, one_mem _, by simp, by simp⟩
      rw [← hR] at this; exact this
    have hKu : ∀ x ∈ B, x ∈ adjoinTuple K ![Y.u] := fun x hx =>
      (le_sup_left : K ≤ adjoinTuple K ![Y.u]) (MonomialElements.mem_of_mem_localRing X.C₁ (hBR x hx))
    have ef : f' = ⟨g, hKu g hg⟩ / ⟨h, hKu h hh⟩ := Subtype.ext (by
      rw [← hff', hfe]; rfl)
    rw [ef, map_div₀, map_div₀]
    exact div_mem (jQ g (hBR g hg) _) (jQ h (hBR h hh) _)
  have hQ : ∀ f : adjoinTuple K ![Y.u], j (Y.Q f) ∈ Mf := by
    refine adjoinTuple_algHom_mem ((j : Ω →ₐ[k] Ω).comp Y.Q) Mf hK (fun i f' hf' => ?_)
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    have hu : Y.Q f' = Y.u := Y.Q_u f' (by simpa using hf')
    show j (Y.Q f') ∈ Mf
    rw [hu, show Y.u = parameterAndGaussVariables Z 0 from rfl, hvars]; exact memX 0
  have hL : ∀ x, j (Z.Qb x) ∈ Mf := by
    refine adjoinTuple_algHom_mem ((j : Ω →ₐ[k] Ω).comp Z.Qb) Mf (fun f f' hff' => ?_) (fun i f' hf' => ?_)
    · show j (Z.Qb f') ∈ Mf
      rw [Z.Qb_Q f f' hff']; exact hQ f
    · show j (Z.Qb f') ∈ Mf
      rw [Z.Qb_b i f' hf', show Z.b i = parameterAndGaussVariables Z i.succ from rfl, hvars]; exact memX _
  refine sup_le ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, rfl⟩ := AlgHom.mem_fieldRange.1 hx
    exact hL z
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have l := hP.1.2 i ⟨a i, tuple_mem_productChartRing X.C₁ i⟩ ⟨a i, tuple_mem_productChartRing Z.R₁ i⟩ rfl rfl
    have e : P.1 ⟨a i, tuple_mem_productChartRing X.C₁ i⟩ = a i := by rw [l]; exact hja i
    rw [← e]; exact memC _

set_option maxHeartbeats 850000 in
theorem isGaussTuple_append_genericParameter_map (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) (hja : ∀ i, j (a i) = a i) (P : Point Z)
    (hP : LiesOver Z ((j : Ω →ₐ[k] Ω).comp (productChartRing Z.R₁ a).val) P) (s : Fin X.e → Ω) (hs : IsGenericParameter Z P s) :
    IsGaussTuple (normValuation Ω) (Z.Qb.fieldRange.map (j : Ω →ₐ[k] Ω)).val (Fin.append a fun i => s i * P.2 0) 1 := by
  have hGa : IsGaussTuple (normValuation Ω) (Z.Qb.fieldRange.map (j : Ω →ₐ[k] Ω)).val a 1 := by
    have h := isGaussTuple_map_of_isometry Z.Qb.fieldRange (MonomialElements.isGaussTuple_fieldRange_extendedEmbedding Z) j hj
    rwa [show (fun i => j (a i)) = a from funext hja] at h
  have hGs : IsGaussTuple (normValuation Ω) (adjoinTuple (Z.Qb.fieldRange.map (j : Ω →ₐ[k] Ω)) a).val
      (fun i => s i * P.2 0) 1 :=
    isGaussTuple_of_forall_norm_coeff_le ((MonomialElements.evalThroughPoint P.1 P.2 : _ →ₐ[k] Ω) : _ →+* Ω) _
      (exists_eq_div_of_le_adjoin_range (MonomialElements.evalThroughPoint P.1 P.2) _ (adjoinTuple_map_le_adjoin_evalThroughPoint j hja P hP)) _ hs.2.1 (fun q d => hs.2.2 q d)
  have h := ProductChartPushforward.isGaussTuple_append hGa hGs
  have e : (Fin.append (1 : Fin N → ℝ≥0) (1 : Fin X.e → ℝ≥0)) = 1 := by
    funext i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; rfl
    | right i => rw [Fin.append_right]; rfl
  rwa [e] at h

end
end CompatibleAutomorphisms
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
