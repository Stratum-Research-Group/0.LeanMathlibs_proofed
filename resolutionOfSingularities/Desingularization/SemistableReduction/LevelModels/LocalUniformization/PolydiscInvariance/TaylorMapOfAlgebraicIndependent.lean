import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.BoundedOnSomePolydisc
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BoundedOnSomePolydisc
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBallInvariantUnderSmallPolydisc
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {Ω : Type u} [Field Ω] [Algebra k Ω] {σ : Type}
variable (hWeightedBoundProperties : WeightedBoundProperties vk) (w : SeminormPoint vk Ω) (hR : w.R = ⊤)
include hWeightedBoundProperties hR

theorem exists_isBoundedOnPolydisc_taylor_coeff (P : Polynomial (MvPowerSeries σ Ω)) (hP : ∀ i, IsBoundedOnSomePolydisc w (P.coeff i)) (θ : Ω) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ n, IsBoundedOnPolydisc w (fun _ => r) ((Polynomial.taylor (C θ) P).coeff n) M := by
  have hBS : ∀ n, IsBoundedOnSomePolydisc w ((Polynomial.taylor (C θ) P).coeff n) := by
    intro n
    rw [Polynomial.taylor_coeff, Polynomial.eval_eq_sum_range]
    refine isBoundedOnSomePolydisc_sum hWeightedBoundProperties w hR _ _ fun i _ => isBoundedOnSomePolydisc_mul hWeightedBoundProperties w ?_ (isBoundedOnSomePolydisc_pow hWeightedBoundProperties w hR (isBoundedOnSomePolydisc_C hWeightedBoundProperties w hR θ) i)
    rw [Polynomial.hasseDeriv_coeff]
    exact isBoundedOnSomePolydisc_mul hWeightedBoundProperties w (isBoundedOnSomePolydisc_natCast hWeightedBoundProperties w hR _) (hP _)
  obtain ⟨r, M, hr, hM, hB⟩ := exists_common_isBoundedOnPolydisc hWeightedBoundProperties w
    (fun n : Fin (P.natDegree + 1) => (Polynomial.taylor (C θ) P).coeff n) (fun n => hBS n)
  refine ⟨r, M, hr, hM, fun n => ?_⟩
  by_cases hn : n < P.natDegree + 1
  · exact hB ⟨n, hn⟩
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Polynomial.natDegree_taylor]; omega)]
    exact isBoundedOnPolydisc_zero w hR hM.le

end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem exists_taylorMap_of_algebraicIndependent (hB : PowerSeriesExtensionProperties vk) (K' : IntermediateField k Ω) {e : ℕ} (y : Fin e → Ω)
    (hy : AlgebraicIndependent K' y) :
    ∃ ρ : IntermediateField.adjoin k ((K' : Set Ω) ∪ Set.range y) →ₐ[k] MvPowerSeries (Fin e) Ω,
      (∀ x, constantCoeff (ρ x) = (x : Ω)) ∧
      (∀ x (hx : x ∈ K'), ρ ⟨x, IntermediateField.subset_adjoin k _ (Or.inl hx)⟩ = C x) ∧
      (∀ j, ρ ⟨y j, IntermediateField.subset_adjoin k _ (Or.inr ⟨j, rfl⟩)⟩ = C (y j) + X j) := by
  set E0 := IntermediateField.adjoin k ((K' : Set Ω) ∪ Set.range y) with hE0
  have hK : K' ≤ E0 := fun x hx => IntermediateField.subset_adjoin k _ (Or.inl hx)
  let i : K' →ₐ[k] E0 := IntermediateField.inclusion hK
  let v : Fin e → E0 := fun j => ⟨y j, IntermediateField.subset_adjoin k _ (Or.inr ⟨j, rfl⟩)⟩
  let ψ : K' →ₐ[k] MvPowerSeries (Fin e) E0 :=
    (IsScalarTower.toAlgHom k E0 (MvPowerSeries (Fin e) E0)).comp i
  let wv : Fin e → MvPowerSeries (Fin e) E0 := fun j => C (v j) + X j
  have hind : AlgebraicIndependent i.fieldRange v := by
    let f := (AlgEquiv.ofInjectiveField i).symm
    refine AlgebraicIndependent.of_ringHom_of_comp_eq (S := K') (B := Ω) f E0.val ?_ f.injective ?_
    · exact hy
    · ext z
      obtain ⟨a, rfl⟩ := (AlgEquiv.ofInjectiveField i).surjective z
      show algebraMap K' Ω ((AlgEquiv.ofInjectiveField i).symm (AlgEquiv.ofInjectiveField i a)) =
        ((algebraMap i.fieldRange E0 (AlgEquiv.ofInjectiveField i a) : E0) : Ω)
      rw [AlgEquiv.symm_apply_apply]
      rfl
  have hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤ := by
    apply IntermediateField.map_injective E0.val
    rw [IntermediateField.adjoin_map]
    have h1 : (E0.val : E0 →ₐ[k] Ω) '' (Set.range i ∪ Set.range v) = (K' : Set Ω) ∪ Set.range y := by
      ext x; constructor
      · rintro ⟨z, hz | hz, rfl⟩
        · obtain ⟨a, rfl⟩ := hz; exact Or.inl a.2
        · obtain ⟨j, rfl⟩ := hz; exact Or.inr ⟨j, rfl⟩
      · rintro (hx | ⟨j, rfl⟩)
        · exact ⟨i ⟨x, hx⟩, Or.inl ⟨_, rfl⟩, rfl⟩
        · exact ⟨v j, Or.inr ⟨j, rfl⟩, rfl⟩
    rw [h1, ← hE0]
    ext x
    constructor
    · intro hx; exact ⟨⟨x, hx⟩, trivial, rfl⟩
    · rintro ⟨z, -, rfl⟩; exact z.2
  have hψ : ∀ f, constantCoeff (ψ f) = i f := fun f => by simp [ψ, MvPowerSeries.algebraMap_apply]
  have hw : ∀ a, constantCoeff (wv a) = v a := fun a => by simp [wv]
  obtain ⟨τ, hτm, hτi, hτv⟩ := hB.ext i v ψ wv hind hgen hψ hw
  refine ⟨(MvPowerSeries.mapAlgHom (σ := Fin e) E0.val).comp τ, fun x => ?_, fun x hx => ?_, fun j => ?_⟩
  · simp only [AlgHom.comp_apply, MvPowerSeries.mapAlgHom_apply, MvPowerSeries.constantCoeff_map]
    rw [hτm x]; rfl
  · simp only [AlgHom.comp_apply, MvPowerSeries.mapAlgHom_apply]
    have : τ ⟨x, IntermediateField.subset_adjoin k _ (Or.inl hx)⟩ = ψ ⟨x, hx⟩ := hτi ⟨x, hx⟩
    rw [this]
    simp [ψ, MvPowerSeries.algebraMap_apply, i]
  · simp only [AlgHom.comp_apply, MvPowerSeries.mapAlgHom_apply]
    have : τ ⟨y j, IntermediateField.subset_adjoin k _ (Or.inr ⟨j, rfl⟩)⟩ = wv j := hτv j
    rw [this]
    simp [wv, v]

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BoundedOnSomePolydisc
