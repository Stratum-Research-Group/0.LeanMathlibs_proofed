import Desingularization.CompleteValuedFields.NormedFieldRingHomNorm
import Desingularization.LogResolution.UniformizationStates.ClosureAlgebraicClosure
import Desingularization.CompleteValuedFields.PurelyInseparablePowers
import Desingularization.CompleteValuedFields.AmalgamationDefs
open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.PBasisDegree.SeparableDiagonalLift
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.TensorSpectrumClopen Desingularization.NonarchimedeanAnalysis.LinearDisjointness

variable {C N Nh : Type u} [NormedField C] [NormedField N] [NormedAlgebra C N]
  [IsUltrametricDist N] [CompleteSpace N]
  [NormedField Nh] [IsUltrametricDist Nh] [CompleteSpace Nh] [IsAlgClosed Nh]

theorem exists_tensorSpectrum_lift_of_mem_separableDiagonalLocus (p : ℕ) [Fact p.Prime] [CharP C p] (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u})
    (hnt : ∃ c : C, 1 < ‖c‖)
    (j : N →+* Nh) (hj : ∀ x, ‖j x‖ = ‖x‖) (x : N ⊗[C] N → ℝ) (hx : x ∈ separableDiagonalLocus C N) :
    ∃ y ∈ tensorSpectrum (topologicalClosureAlgebraicClosure (C := C) j) Nh Nh, (fun z => y (tensorProductMap j z)) = x := by
  have hx1 : x 1 = 1 := by
    have := hx.1.2.2 1 1
    rw [← Algebra.TensorProduct.one_def] at this
    simpa using this
  obtain ⟨K, _, _, ψ, hψ⟩ := Desingularization.NonarchimedeanAnalysis.LinearDisjointness.exists_ringHom_normedField_norm_comp_eq x hx.1.1 hx.1.2.1 hx1 (apply_zero_of_mem_tensorSpectrum hx.1) (apply_nonneg_of_mem_tensorSpectrum hx.1)
  obtain ⟨Ω, _, _, _, _, e₀, he₀⟩ := hAmb K
  let ι₁ : N →+* Ω := e₀.comp (ψ.comp Algebra.TensorProduct.includeLeftRingHom)
  let ι₂ : N →+* Ω :=
    e₀.comp (ψ.comp (Algebra.TensorProduct.includeRight (R := C) (A := N) (B := N)).toRingHom)
  have hι₁ : ∀ a, ‖ι₁ a‖ = ‖a‖ := fun a => by
    simp only [ι₁, RingHom.comp_apply, he₀, hψ, Algebra.TensorProduct.includeLeftRingHom_apply]
    rw [hx.1.2.2]; simp
  have hι₂ : ∀ a, ‖ι₂ a‖ = ‖a‖ := fun a => by
    simp only [ι₂, RingHom.comp_apply, he₀, hψ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply]
    rw [hx.1.2.2]; simp
  have hι : ∀ a : N, IsSeparable C a → ι₁ a = ι₂ a := fun a ha => by
    have h0 := hx.2 a ha
    rw [← hψ, norm_eq_zero, map_sub, sub_eq_zero] at h0
    simp only [ι₁, ι₂, RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply, h0]
  obtain ⟨S₁, _, _, _, _, f₁, f₂, hf₁, hf₂, hf⟩ := hAm N Nh Ω j ι₁ (fun a => ⟨hj a, hι₁ a⟩)
  letI : Algebra N Nh := j.toAlgebra
  let D0 := algebraicClosure N Nh
  have : IsAlgClosed D0 := IsAlgClosure.isAlgClosed N
  obtain ⟨ρ, hρN, hρC⟩ := Desingularization.NonarchimedeanAnalysis.LinearDisjointness.exists_ringHom_extend_eq_on_isAlgebraic (C := C) (N := N) (E := D0) (S := S₁) p
    (f₁.comp (algebraMap D0 Nh)) (f₂.comp ι₂) (fun a ha => by
      show f₁ (j a) = f₂ (ι₂ a)
      rw [← hι a ha]
      exact RingHom.congr_fun hf a)
  obtain ⟨c2, hc2⟩ := hnt
  letI : NontriviallyNormedField N := NontriviallyNormedField.ofNormNeOne
    ⟨algebraMap C N c2, by rw [ne_eq, ← norm_eq_zero, norm_algebraMap']; linarith,
      by rw [norm_algebraMap']; exact hc2.ne'⟩
  have hρiso : ∀ e : D0, ‖ρ e‖ = ‖(e : Nh)‖ := by
    intro e
    let v₁ : AbsoluteValue D0 ℝ :=
      { toFun := fun e => ‖ρ e‖
        map_mul' := fun a b => by simp
        nonneg' := fun a => norm_nonneg _
        eq_zero' := fun a => by simp
        add_le' := fun a b => by simpa using norm_add_le (ρ a) (ρ b) }
    let v₂ : AbsoluteValue D0 ℝ :=
      { toFun := fun e => ‖(e : Nh)‖
        map_mul' := fun a b => by simp
        nonneg' := fun a => norm_nonneg _
        eq_zero' := fun a => by simp
        add_le' := fun a b => by simpa using norm_add_le (a : Nh) (b : Nh) }
    have h1 := spectralNorm_unique_field_norm_ext (K := N) (L := D0) (f := v₁) (fun a => by
      show ‖ρ (algebraMap N D0 a)‖ = ‖a‖
      rw [hρN]; exact (hf₂ _).trans (hι₂ a)) e
    have h2 := spectralNorm_unique_field_norm_ext (K := N) (L := D0) (f := v₂) (fun a => by
      show ‖j a‖ = ‖a‖
      exact hj a) e
    exact h1.trans h2.symm
  obtain ⟨S₂, _, _, _, _, h₁, h₂, hh₁, hh₂, hh⟩ :=
    hAm D0 Nh S₁ (algebraMap D0 Nh) ρ (fun e => ⟨rfl, hρiso e⟩)
  let σ₁ : Nh →+* S₂ := h₂.comp f₁
  have hσ₁ : ∀ a, ‖σ₁ a‖ = ‖a‖ := fun a => (hh₂ _).trans (hf₁ a)
  have hagree0 : Set.EqOn σ₁ h₁ (relativeAlgebraicClosure (C := C) j : Set Nh) := by
    intro e he
    rw [SetLike.mem_coe, mem_relativeAlgebraicClosure_iff] at he
    letI : Algebra C Nh := algebraOfEmbedding (C := C) j
    have : IsScalarTower C N Nh := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have heN : IsAlgebraic N e := he.tower_top N
    let e' : D0 := ⟨e, mem_algebraicClosure_iff.mpr heN⟩
    letI : Algebra C D0 := ((algebraMap N D0).comp (algebraMap C N)).toAlgebra
    let ι : D0 →ₐ[C] Nh := { algebraMap D0 Nh with commutes' := fun _ => rfl }
    have he' : IsAlgebraic C e' := (isAlgebraic_algHom_iff ι Subtype.val_injective).mp he
    have h1 := hρC e' he'
    have h2 := RingHom.congr_fun hh e'
    simp only [RingHom.comp_apply] at h1 h2
    show h₂ (f₁ e) = h₁ e
    rw [show h₁ e = h₂ (ρ e') from h2, show ρ e' = f₁ e from h1]
  have hagree : ∀ s ∈ topologicalClosureAlgebraicClosure (C := C) j, σ₁ s = h₁ s := by
    intro s hs
    have hc1 : Continuous σ₁ := (AddMonoidHomClass.isometry_of_norm σ₁ hσ₁).continuous
    have hc2 : Continuous h₁ := (AddMonoidHomClass.isometry_of_norm h₁ hh₁).continuous
    exact hagree0.closure hc1 hc2 hs
  letI : Algebra (topologicalClosureAlgebraicClosure (C := C) j) S₂ := (σ₁.comp (topologicalClosureAlgebraicClosure (C := C) j).subtype).toAlgebra
  let A₁ : Nh →ₐ[topologicalClosureAlgebraicClosure (C := C) j] S₂ := { σ₁ with commutes' := fun _ => rfl }
  let A₂ : Nh →ₐ[topologicalClosureAlgebraicClosure (C := C) j] S₂ := { h₁ with commutes' := fun s => (hagree s s.2).symm }
  let Φ := Algebra.TensorProduct.productMap A₁ A₂
  refine ⟨fun w => ‖Φ w‖, ⟨fun a b => by simp, fun a b => ?_, fun a b => ?_⟩, ?_⟩
  · simp only [map_add]; exact IsUltrametricDist.norm_add_le_max _ _
  · simp only [Φ, Algebra.TensorProduct.productMap_apply_tmul, norm_mul]
    exact congrArg₂ _ (hσ₁ a) (hh₁ b)
  funext z
  show ‖Φ (tensorProductMap j z)‖ = x z
  rw [← hψ, ← he₀, ← hf₂, ← hh₂]
  congr 1
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    rw [tensorProductMap_tmul]
    simp only [Φ, Algebra.TensorProduct.productMap_apply_tmul]
    show h₂ (f₁ (j a)) * h₁ (j b) = _
    have e1 : f₁ (j a) = f₂ (ι₁ a) := RingHom.congr_fun hf a
    have e2 : h₁ (j b) = h₂ (f₂ (ι₂ b)) := by
      have := RingHom.congr_fun hh (algebraMap N D0 b)
      simp only [RingHom.comp_apply] at this
      rw [hρN] at this
      exact this
    rw [e1, e2, ← map_mul, ← map_mul]
    congr 2
    simp only [ι₁, ι₂, RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end Desingularization.LogResolution.PBasisDegree.SeparableDiagonalLift
