import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.EvalLeftVariables
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtensionProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K K' K'' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Field K''] [Algebra k K'']

theorem isUnitIn_mul {L : Type u} [Field L] [Algebra k L] {R : Subalgebra vk.integer L} {a b : L} (ha : IsUnitIn R a) (hb : IsUnitIn R b) :
    IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_one {L : Type u} [Field L] [Algebra k L] {R : Subalgebra vk.integer L} : IsUnitIn R 1 :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

section
variable {ι ι' ι'' : Type} (e : ι ⊕ ι' ≃ ι'') {i : K →ₐ[k] K'} {i' : K' →ₐ[k] K''} {v : ι → K'} {v' : ι' → K''}
  {v'' : ι'' → K''} {c : ι'' → ℝ} {η : SeminormPoint vk K} {η' : SeminormPoint vk K'} {η'' : SeminormPoint vk K''}

theorem isGaussExtension_comp (hc : ∀ b, 0 ≤ c b) (hv1 : ∀ a, v'' (e (Sum.inl a)) = i' (v a))
    (hv2 : ∀ a, v'' (e (Sum.inr a)) = v' a)
    (G1 : IsGaussExtension i v (fun a => c (e (Sum.inl a))) η η') (G2 : IsGaussExtension i' v' (fun a => c (e (Sum.inr a))) η' η'') :
    IsGaussExtension (i'.comp i) v'' c η η'' := by
  have hi1 : ∀ f, f ∈ η.R ↔ i f ∈ η'.R := fun f => by rw [G1.1.1]; rfl
  have hi2 : ∀ y, y ∈ η'.R ↔ i' y ∈ η''.R := fun y => by rw [G2.1.1]; rfl
  have hA13 : ∀ y ∈ Algebra.adjoin vk.integer (i '' (η.R : Set K) ∪ Set.range v),
      i' y ∈ Algebra.adjoin vk.integer ((i'.comp i) '' (η.R : Set K) ∪ Set.range v'') := by
    intro y hy
    have : i' y ∈ (Algebra.adjoin vk.integer (i '' (η.R : Set K) ∪ Set.range v)).map (i'.restrictScalars vk.integer) := Subalgebra.mem_map.2 ⟨y, hy, rfl⟩
    rw [← Algebra.adjoin_image] at this
    refine Algebra.adjoin_mono ?_ this
    rintro _ ⟨z, (⟨f, hf, rfl⟩ | ⟨a, rfl⟩), rfl⟩
    · exact Or.inl ⟨f, hf, rfl⟩
    · exact Or.inr ⟨e (Sum.inl a), hv1 a⟩
  have hU : ∀ β, IsUnitIn η'.R β → IsUnitIn η''.R (i' β) := fun β hβ =>
    ⟨(hi2 β).1 hβ.1, (map_ne_zero i').2 hβ.2.1, by rw [← map_inv₀]; exact (hi2 _).1 hβ.2.2⟩
  have claim : ∀ x ∈ Algebra.adjoin vk.integer (i' '' (η'.R : Set K') ∪ Set.range v'),
      ∃ β ∈ Algebra.adjoin vk.integer (i '' (η.R : Set K) ∪ Set.range v), IsUnitIn η'.R β ∧
        x * i' β ∈ Algebra.adjoin vk.integer ((i'.comp i) '' (η.R : Set K) ∪ Set.range v'') := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨y, hy, rfl⟩ | ⟨a, rfl⟩
      · obtain ⟨α, hα, β, hβ, hu, rfl⟩ := G1.2.1.2 y hy
        refine ⟨β, hβ, hu, ?_⟩
        rw [map_div₀, div_mul_cancel₀ _ ((map_ne_zero i').2 hu.2.1)]
        exact hA13 α hα
      · refine ⟨1, Subalgebra.one_mem _, isUnitIn_one, ?_⟩
        rw [map_one, mul_one, ← hv2]; exact Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)
    | algebraMap r =>
      refine ⟨1, Subalgebra.one_mem _, isUnitIn_one, ?_⟩
      rw [map_one, mul_one]; exact Subalgebra.algebraMap_mem _ r
    | add x y _ _ hx hy =>
      obtain ⟨βx, hβx, hux, hx⟩ := hx; obtain ⟨βy, hβy, huy, hy⟩ := hy
      refine ⟨βx * βy, Subalgebra.mul_mem _ hβx hβy, isUnitIn_mul hux huy, ?_⟩
      have : (x + y) * i' (βx * βy) = x * i' βx * i' βy + y * i' βy * i' βx := by rw [map_mul]; ring
      rw [this]
      exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ hx (hA13 _ hβy)) (Subalgebra.mul_mem _ hy (hA13 _ hβx))
    | mul x y _ _ hx hy =>
      obtain ⟨βx, hβx, hux, hx⟩ := hx; obtain ⟨βy, hβy, huy, hy⟩ := hy
      refine ⟨βx * βy, Subalgebra.mul_mem _ hβx hβy, isUnitIn_mul hux huy, ?_⟩
      have : x * y * i' (βx * βy) = (x * i' βx) * (y * i' βy) := by rw [map_mul]; ring
      rw [this]; exact Subalgebra.mul_mem _ hx hy
  have hA3 : Algebra.adjoin vk.integer ((i'.comp i) '' (η.R : Set K) ∪ Set.range v'') ≤ η''.R := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨f, hf, rfl⟩ | ⟨b, rfl⟩)
    · exact (hi2 _).1 ((hi1 f).1 hf)
    · obtain ⟨s, rfl⟩ := e.surjective b
      cases s with
      | inl a => rw [hv1]; exact (hi2 _).1 (G1.2.1.1 (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)))
      | inr a => rw [hv2]; exact G2.2.1.1 (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩))
  refine ⟨⟨?_, ?_⟩, ⟨hA3, fun x hx => ?_⟩, fun b => ?_, fun P hP d => ?_⟩
  · ext f; rw [Subalgebra.mem_comap, hi1, hi2]; rfl
  · intro f; rw [G1.1.2, G2.1.2]; rfl
  · obtain ⟨a, ha, b, hb, hu, rfl⟩ := G2.2.1.2 x hx
    obtain ⟨βa, hβa, hua, hax⟩ := claim a ha
    obtain ⟨βb, hβb, hub, hbx⟩ := claim b hb
    have hna := (map_ne_zero i').2 hua.2.1
    have hnb := (map_ne_zero i').2 hub.2.1
    refine ⟨a * i' βa * i' βb, Subalgebra.mul_mem _ hax (hA13 _ hβb), b * i' βa * i' βb, ?_, ?_, ?_⟩
    · have : b * i' βa * i' βb = b * i' βb * i' βa := by ring
      rw [this]; exact Subalgebra.mul_mem _ hbx (hA13 _ hβa)
    · exact isUnitIn_mul (isUnitIn_mul hu (hU _ hua)) (hU _ hub)
    · rw [mul_div_mul_right _ _ hnb, mul_div_mul_right _ _ hna]
  · obtain ⟨s, rfl⟩ := e.surjective b
    cases s with
    | inl a => rw [hv1, ← G2.1.2, G1.2.2.1]
    | inr a => rw [hv2, G2.2.2.1]
  · have hGN := coeffsIn_evalLeftVariables_and_gaussNorm_eq e i v hc G1 hP
    rw [eval₂_comp_eq_eval₂_evalLeftVariables e i v hv1 hv2 P, (toFun_eval₂_eq_gaussNorm_of_isGaussExtension G2 hGN.1).2, hGN.2]
    exact le_gaussNorm c η P d

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtensionProperties
