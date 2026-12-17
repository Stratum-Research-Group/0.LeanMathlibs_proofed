import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TypeTwoPointBounds
import Desingularization.CompleteValuedFields.ConnectedOfPathLifting
open Polynomial
open scoped TensorProduct

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.TypeTwoPoints
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumSimpleExtension Desingularization.NonarchimedeanAnalysis.DiscSeminorms

variable {p : ℕ}

theorem isConnected_tensorSpectrum_of_finite_separable (hO : RestrictionOpenOfSeparable.{u}) (h1 : UniquePointOverMax.{u} p) {C B₀ B K N' : Type u} [NormedField C]
    [NormedField B₀] [NormedField B] [NormedField K] [NormedField N'] [IsUltrametricDist B₀]
    [IsUltrametricDist B] [IsUltrametricDist K] [IsUltrametricDist N'] [NormedAlgebra C B₀]
    [NormedAlgebra C B] [NormedAlgebra C K] [NormedAlgebra B K] [IsScalarTower C B K]
    [NormedAlgebra C N'] [CompleteSpace B] [FiniteDimensional B K] [Algebra.IsSeparable B K]
    (hC : IsCompleteAlgClosedBase p C) (hsph : Desingularization.AbsorbingWords.SphericallyComplete C) (ι : B₀ →ₐ[C] B) (hι : ∀ b, ‖ι b‖ = ‖b‖)
    (hd : DenseRange ι) (a : B₀) (hN : ∀ n : B₀, ∃ P Q : C[X], n = aeval a P / aeval a Q)
    (ha : Transcendental C a) (hρ : ∀ c : C, 1 ≤ ‖a - algebraMap C B₀ c‖) (ha1 : ‖a‖ = 1) :
    IsConnected (tensorSpectrum C K N') := by
  classical
  have := hC.ac
  set ιK := IsScalarTower.toAlgHom C B K
  have hιK : ∀ b, ‖ιK b‖ = ‖b‖ := fun b => norm_algebraMap' K b
  let πB : (B ⊗[C] N' → ℝ) → (B₀ ⊗[C] N' → ℝ) := fun x t => x (tensorMapLeft ι t)
  let π : (K ⊗[C] N' → ℝ) → (B₀ ⊗[C] N' → ℝ) := fun y => πB (restrictTensor C B K N' y)
  have memB : ∀ y ∈ tensorSpectrum C K N', restrictTensor C B K N' y ∈ tensorSpectrum C B N' := fun y hy => comp_tensorMapLeft_mem_tensorSpectrum ιK hιK hy
  have memB₀ : ∀ x ∈ tensorSpectrum C B N', πB x ∈ tensorSpectrum C B₀ N' := fun x hx => comp_tensorMapLeft_mem_tensorSpectrum ι hι hx
  have surjB : ∀ x ∈ tensorSpectrum C B₀ N', ∃ x' ∈ tensorSpectrum C B N', πB x' = x :=
    fun x hx => exists_comp_tensorMapLeft_eq amalgamationProperty ι hι hx
  have surjK : ∀ x ∈ tensorSpectrum C B N', ∃ y ∈ tensorSpectrum C K N', restrictTensor C B K N' y = x :=
    fun x hx => exists_comp_tensorMapLeft_eq amalgamationProperty ιK hιK hx
  have injB : ∀ x₁ ∈ tensorSpectrum C B N', ∀ x₂ ∈ tensorSpectrum C B N', πB x₁ = πB x₂ → x₁ = x₂ :=
    fun _ h₁ _ h₂ e => eq_of_comp_tensorMapLeft_eq_of_denseRange ι hd h₁ h₂ e
  have hρ1 : distToBase (C := C) a = 1 := by
    refine le_antisymm ?_ (le_ciInf hρ)
    have := distToBase_le (C := C) a 0
    rwa [map_zero, sub_zero, ha1] at this
  have hr : ∀ r : ℝ, r ≤ 1 → ∀ c : C, r ≤ ‖a - algebraMap C B₀ c‖ := fun r h c => h.trans (hρ c)
  obtain ⟨x₀, hx₀⟩ := tensorSpectrum_nonempty (C := C) (N := B₀) (N' := N') amalgamationProperty
  set η := pointAtRadius a hN x₀ 1 with hηdef
  have hηY : η ∈ tensorSpectrum C B₀ N' := pointAtRadius_mem_tensorSpectrum ha hx₀ zero_le_one (hr 1 le_rfl)
  have hγ1 : ∀ x ∈ tensorSpectrum C B₀ N', pointAtRadius a hN x 1 = η := fun x hx => by
    have := pointAtRadius_distToBase_eq (a := a) (hN := hN) hx hx₀
    rwa [hρ1] at this
  have hdom : ∀ x ∈ tensorSpectrum C B₀ N', ∀ t, x t ≤ η t := fun x hx t =>
    (hγ1 x hx) ▸ le_pointAtRadius hx zero_le_one t
  refine Desingularization.NonarchimedeanAnalysis.DiscSeminorms.isConnected_of_path_lifting π (continuous_pi fun t => continuous_apply _) isCompact_tensorSpectrum ?_
    (fun x r => pointAtRadius a hN x r) (fun x _ => continuous_pointAtRadius) (fun x hx => pointAtRadius_zero hx) η hγ1 ?_ hηY ?_
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact memB₀ _ (memB y hy)
    · intro hx
      obtain ⟨x', hx', rfl⟩ := surjB x hx
      obtain ⟨y, hy, rfl⟩ := surjK x' hx'
      exact ⟨y, hy, rfl⟩
  · intro y₁ h₁ y₂ h₂ e₁ e₂
    have eB : restrictTensor C B K N' y₁ = restrictTensor C B K N' y₂ :=
      injB _ (memB y₁ h₁) _ (memB y₂ h₂) (e₁.trans e₂.symm)
    refine h1 C B K N' hC hsph (restrictTensor C B K N' y₁) (memB y₁ h₁) ?_ y₁ h₁ y₂ h₂ rfl eB.symm
    refine le_of_forall_le_tensorMapLeft_of_denseRange ι hι hd (memB y₁ h₁) fun x hx t => ?_
    have := congrFun e₁ t
    exact (hdom x hx t).trans this.symm.le
  · intro x hx r₀ hr₀ y₀ hy₀ hπy₀ W hW hy₀W
    obtain ⟨c, hc⟩ := hC.onto (1 / 2) (by norm_num)
    have hcB : ∃ c : B, c ≠ 0 ∧ ‖c‖ < 1 := by
      refine ⟨algebraMap C B c, fun h => ?_, by rw [norm_algebraMap', hc]; norm_num⟩
      rw [← norm_eq_zero, norm_algebraMap', hc] at h
      norm_num at h
    obtain ⟨U, hU, hy₀U, hUlift⟩ := hO C B K N' hcB y₀ hy₀ W hW hy₀W
    obtain ⟨V, hV, hV0, hVU⟩ := exists_isOpen_preimage_subset_of_injOn (isCompact_tensorSpectrum (C := C) (N := B) (N' := N')) πB
      (continuous_pi fun t => continuous_apply _) (fun x₁ h₁ x₂ h₂ e => injB x₁ h₁ x₂ h₂ e) hU
      (memB y₀ hy₀) hy₀U
    have hV' : pointAtRadius a hN x r₀ ∈ V := hπy₀ ▸ hV0
    have hev : ∀ᶠ r in nhds r₀, pointAtRadius a hN x r ∈ V :=
      (continuous_pointAtRadius.continuousAt).preimage_mem_nhds (hV.mem_nhds hV')
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have hlt : r₀ < min (r₀ + δ / 2) 1 := lt_min (by linarith) hr₀.2
    refine ⟨min (r₀ + δ / 2) 1, ⟨hlt, min_le_right _ _⟩, ?_⟩
    have hrV : pointAtRadius a hN x (min (r₀ + δ / 2) 1) ∈ V := by
      refine hball ?_
      rw [Real.dist_eq, abs_lt]
      constructor
      · linarith
      · linarith [min_le_left (r₀ + δ / 2) 1]
    have hrY : pointAtRadius a hN x (min (r₀ + δ / 2) 1) ∈ tensorSpectrum C B₀ N' :=
      pointAtRadius_mem_tensorSpectrum ha hx (hr₀.1.trans hlt.le) (hr _ (min_le_right _ _))
    obtain ⟨x', hx', hx'e⟩ := surjB _ hrY
    have hx'U : x' ∈ U := hVU x' hx' (hx'e ▸ hrV)
    obtain ⟨y, ⟨hyW, hyX⟩, hy⟩ := hUlift x' ⟨hx'U, hx'⟩
    refine ⟨y, ⟨hyX, hyW⟩, ?_⟩
    show πB (restrictTensor C B K N' y) = _
    rw [hy, hx'e]

end Desingularization.SemistableReduction.AlgClosedValuedFields.TypeTwoPoints
