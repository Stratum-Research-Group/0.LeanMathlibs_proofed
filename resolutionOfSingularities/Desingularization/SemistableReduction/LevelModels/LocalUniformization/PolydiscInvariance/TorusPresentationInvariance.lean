import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.LinearExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExtensionFixing
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem exists_hom_mul_coord_of_isTorusPresentation (hWeightedBoundProperties : WeightedBoundProperties vk) (η : SeminormPoint vk K) {j : ℕ} {K₀ : IntermediateField k K} {χ : Fin j → K} {i₀ : Fin j}
    {q : LocalPresentation vk K} (hqfix : IsInvariantUnderUnitPolydisc η q.τ) (hq : IsTorusPresentation K₀ χ i₀ q) (u₀ : MvPowerSeries Unit K)
    (hu : HasCoeffsIn ((⊥ : Subalgebra vk.integer K) : Set K) u₀) (hu1 : constantCoeff u₀ = 1) :
    ∃ α : PowerSeriesHom vk K Unit, IsInvariantUnderUnitPolydisc η α ∧ (∀ f ∈ K₀, α f = C f) ∧ α (χ i₀) = C (χ i₀) * u₀ ∧
      ∀ i, i ≠ i₀ → α (χ i) = C (χ i) := by
  classical
  obtain ⟨l, hq0, hqχ⟩ := hq
  let c : Fin q.N → MvPowerSeries Unit K := fun l' => if l' = l then u₀ - 1 else 0
  have hc0 : ∀ l', constantCoeff (c l') = 0 := fun l' => by
    simp only [c]; split_ifs
    · rw [map_sub, hu1, map_one, sub_self]
    · exact map_zero _
  have hcs : HasSubst c := hasSubst_of_constantCoeff_zero hc0
  let α : PowerSeriesHom vk K Unit := ((substAlgHom hcs).restrictScalars k).comp q.τ
  have hα : ∀ f, α f = subst c (q.τ f) := fun f => by
    simp only [α, AlgHom.comp_apply, AlgHom.restrictScalars_apply, coe_substAlgHom]
  have hsC : ∀ f : K, subst c (C f : MvPowerSeries (Fin q.N) K) = C f := fun f => subst_C f
  refine ⟨α, ?_, fun f hf => by rw [hα, hq0 f hf, hsC], ?_,
    fun i hi => by rw [hα, hqχ i, if_neg hi, hsC]⟩
  · intro f hf
    rw [hα]
    refine hWeightedBoundProperties.subst (fun _ => zero_le_one) (fun _ => zero_le_one) (hqfix f hf)
      (fun l' => ⟨hc0 l', ?_, ?_⟩)
    · intro d; simp only [c]; split_ifs
      · exact (bot_le : (⊥ : Subalgebra vk.integer K) ≤ η.R) (hasCoeffsIn_bot_sub_one hu d)
      · rw [map_zero]; exact η.R.zero_mem
    · intro d
      rw [radiusPow_one, mul_one]
      simp only [c]; split_ifs
      · obtain ⟨c', hc1, hc'⟩ := mem_bot_iff.1 (hasCoeffsIn_bot_sub_one hu d)
        rw [← hc']
        rcases η.triv with h | h
        · rw [h]; exact_mod_cast hc1
        · by_cases h0 : c' = 0
          · rw [h0, map_zero, toFun_zero]; exact zero_le_one
          · exact (h _ h0).le
      · rw [map_zero, toFun_zero]; exact zero_le_one
  · rw [hα, hqχ i₀, if_pos rfl, subst_mul hcs, hsC, subst_add hcs, subst_X hcs]
    have h1 : subst c (1 : MvPowerSeries (Fin q.N) K) = 1 := by
      rw [← map_one (C : K →+* MvPowerSeries (Fin q.N) K), hsC, map_one]
    rw [h1]; simp only [c, if_pos rfl]; ring

theorem isInvariantUnderUnitPolydisc_of_isTorusPresentation (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) (hWeightedBoundProperties : WeightedBoundProperties vk) {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K)
    (hV : IsPurelyTranscendentalBy K₀.val χ) (η : SeminormPoint vk K) (hT : ∀ i, ∃ q : LocalPresentation vk K, IsInvariantUnderUnitPolydisc η q.τ ∧ IsTorusPresentation K₀ χ i q)
    (β : PowerSeriesHom vk K Unit) (h0 : ∀ f ∈ K₀, β f = C f) (hχ : ∀ i, ScalesByUnit ((⊥ : Subalgebra vk.integer K) : Set K) β (χ i)) :
    IsInvariantUnderUnitPolydisc η β := by
  classical
  suffices H : ∀ S : Finset (Fin j), ∀ β : PowerSeriesHom vk K Unit, (∀ f ∈ K₀, β f = C f) →
      (∀ i, ScalesByUnit ((⊥ : Subalgebra vk.integer K) : Set K) β (χ i)) →
      (∀ i ∉ S, β (χ i) = C (χ i)) → IsInvariantUnderUnitPolydisc η β from
    H Finset.univ β h0 hχ (fun i hi => absurd (Finset.mem_univ i) hi)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro β h0 _ h1
    have e : β = const vk Unit := algHom_ext_of_adjoin_eq_top _ hV.2 β (const vk Unit) (by
      rintro _ (⟨f, rfl⟩ | ⟨i, rfl⟩)
      · rw [const_apply]; exact h0 _ f.2
      · rw [const_apply]; exact h1 i (Finset.notMem_empty i))
    rw [e]; exact isInvariantUnderUnitPolydisc_const η
  | @insert i₀ S hi₀ ih =>
    intro β h0 hχ h1
    obtain ⟨u₀, hu₀, hu₀c, hβ₀⟩ := hχ i₀
    have hβc : ∀ a, constantCoeff (β (χ a)) = χ a := fun a => by
      obtain ⟨u, -, hu1, hu⟩ := hχ a
      rw [hu, map_mul, constantCoeff_C, hu1, mul_one]
    let ψ : ↥K₀ →ₐ[k] MvPowerSeries Unit K := (const vk Unit).comp K₀.val
    let w : Fin j → MvPowerSeries Unit K := fun a => if a = i₀ then C (χ a) else β (χ a)
    obtain ⟨β', hβ'mv, hβ'i, hβ'v⟩ := hPowerSeriesExtension.ext (K := ↥K₀) K₀.val χ ψ w hV.1 hV.2
      (fun f => by simp only [ψ, AlgHom.comp_apply, const_apply, constantCoeff_C])
      (fun a => by
        simp only [w]; split_ifs
        · rw [constantCoeff_C]
        · exact hβc a)
    have hβ'0 : ∀ f ∈ K₀, β' f = C f := fun f hf => by
      have := hβ'i ⟨f, hf⟩
      simp only [ψ, AlgHom.comp_apply, const_apply] at this
      exact this
    have hfix' : IsInvariantUnderUnitPolydisc η β' := by
      refine ih β' hβ'0 (fun i => ?_) (fun i hi => ?_)
      · unfold ScalesByUnit; rw [hβ'v]; simp only [w]; split_ifs
        · exact ⟨1, fun d => by
            rw [coeff_one]; split_ifs
            · exact Subalgebra.one_mem _
            · exact Subalgebra.zero_mem _, map_one _, (mul_one _).symm⟩
        · exact hχ i
      · rw [hβ'v]; simp only [w]; split_ifs with h
        · rfl
        · exact h1 i (by simp [h, hi])
    obtain ⟨q, hqfix, hq⟩ := hT i₀
    obtain ⟨α, hαfix, hα0, hαχ, hαχ'⟩ := exists_hom_mul_coord_of_isTorusPresentation hWeightedBoundProperties η hqfix hq u₀ hu₀ hu₀c
    obtain ⟨θ, hθ, -, hθC, -, -⟩ := hPowerSeriesExtension.til β' hβ'mv
    have key : β = θ.toAlgHom.comp α := by
      refine algHom_ext_of_adjoin_eq_top _ hV.2 β _ ?_
      rintro _ (⟨f, rfl⟩ | ⟨i, rfl⟩)
      · show β f = θ (α f)
        rw [h0 _ f.2, hα0 _ f.2, hθC, hβ'0 _ f.2]
      · show β (χ i) = θ (α (χ i))
        by_cases hi : i = i₀
        · subst hi
          rw [hαχ, map_mul, hθC, hβ₀, hθ, linearExtension_eq_self_of_hasCoeffsIn_bot β' u₀ hu₀, hβ'v]
          simp only [w, if_pos rfl]
        · rw [hαχ' i hi, hθC, hβ'v]; simp only [w, if_neg hi]
    intro f hf
    have e : β f = linearExtension β' (α f) := by rw [key, ← hθ]; rfl
    rw [e]
    exact isBoundedOnPolydisc_linearExtension η hfix' (η.nonneg f) (hαfix f hf)

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExtensionFixing
