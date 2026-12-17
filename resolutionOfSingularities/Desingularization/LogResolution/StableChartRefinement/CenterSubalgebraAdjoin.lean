import Desingularization.LogResolution.StableChartRefinement.MapPointByAutomorphismDisc
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
namespace AutomorphismAction
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem centerSubalgebra_algHom_ext (B : Subalgebra k Ω) (φ ψ : centerSubalgebra (normValuation Ω) B →ₐ[k] Ω)
    (hB : ∀ f (hf : f ∈ B), φ ⟨f, le_centerSubalgebra B hf⟩ = ψ ⟨f, le_centerSubalgebra B hf⟩) : φ = ψ := by
  ext ⟨x, hx⟩
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hx
  have h0 : h ≠ 0 := by rintro rfl; simp at h1
  let G : centerSubalgebra (normValuation Ω) B := ⟨g, le_centerSubalgebra B hg⟩
  let H : centerSubalgebra (normValuation Ω) B := ⟨h, le_centerSubalgebra B hh⟩
  let Hi : centerSubalgebra (normValuation Ω) B := ⟨h⁻¹, ⟨1, one_mem _, h, hh, h1, by rw [one_div]⟩⟩
  have hX : (⟨g / h, ⟨g, hg, h, hh, h1, rfl⟩⟩ : centerSubalgebra (normValuation Ω) B) = G * Hi :=
    Subtype.ext (by simp [G, Hi, div_eq_mul_inv])
  have hH1 : H * Hi = 1 := Subtype.ext (by simp [H, Hi, mul_inv_cancel₀ h0])
  have hHi : φ Hi = ψ Hi := by
    have e1 : φ H * φ Hi = 1 := by rw [← map_mul, hH1, map_one]
    have e2 : ψ H * ψ Hi = 1 := by rw [← map_mul, hH1, map_one]
    have hne : φ H ≠ 0 := fun h0' => by rw [h0', zero_mul] at e1; exact zero_ne_one e1
    rw [← hB h hh] at e2
    exact mul_left_cancel₀ hne (e1.trans e2.symm)
  rw [hX, map_mul, map_mul, hB g hg, hHi]

variable {N : ℕ} (a : Fin N → Ω)

variable (k) in
abbrev centerSubalgebraAdjoin : Subalgebra k Ω := centerSubalgebra (normValuation Ω) (Algebra.adjoin k (Set.range a))

theorem centerOfAdjoin_le_centerSubalgebra {B : Subalgebra k Ω} (h : Algebra.adjoin k (Set.range a) ≤ B) : centerSubalgebraAdjoin k a ≤ centerSubalgebra (normValuation Ω) B := by
  rintro _ ⟨g, hg, h', hh, h1, rfl⟩
  exact ⟨g, h hg, h', h hh, h1, rfl⟩

theorem centerOfAdjoin_le_centerSubalgebraAdjoin {K' : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K') : centerSubalgebraAdjoin k a ≤ centerSubalgebraSupAdjoin C a :=
  centerOfAdjoin_le_centerSubalgebra a le_sup_right

theorem mem_centerOfAdjoin (i : Fin N) : a i ∈ centerSubalgebraAdjoin k a := le_centerSubalgebra _ (Algebra.subset_adjoin ⟨i, rfl⟩)

theorem apply_eq_of_mem_centerOfAdjoin {B₁ B₂ : Subalgebra k Ω} (h₁ : centerSubalgebraAdjoin k a ≤ B₁) (h₂ : centerSubalgebraAdjoin k a ≤ B₂) (φ : B₁ →ₐ[k] Ω)
    (ψ : B₂ →ₐ[k] Ω) (ha : ∀ i (f₁ : B₁) (f₂ : B₂), (f₁ : Ω) = a i → (f₂ : Ω) = a i → φ f₁ = ψ f₂) :
    ∀ (f₁ : B₁) (f₂ : B₂), (f₁ : Ω) = f₂ → (f₁ : Ω) ∈ centerSubalgebraAdjoin k a → φ f₁ = ψ f₂ := by
  let φT := φ.comp (Subalgebra.inclusion h₁)
  let ψT := ψ.comp (Subalgebra.inclusion h₂)
  have hA : Algebra.adjoin k (Set.range a) ≤ (AlgHom.equalizer (φT.comp (Subalgebra.inclusion (le_centerSubalgebra _)))
      (ψT.comp (Subalgebra.inclusion (le_centerSubalgebra _)))).map (Algebra.adjoin k (Set.range a)).val := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨a i, Algebra.subset_adjoin ⟨i, rfl⟩⟩, ha i _ _ rfl rfl, rfl⟩
  have hT : φT = ψT := centerSubalgebra_algHom_ext _ φT ψT fun f hf => by
    obtain ⟨z, hz, hzf⟩ := hA hf
    have hz' : z = ⟨f, hf⟩ := Subtype.ext hzf
    rw [hz'] at hz
    exact hz
  intro f₁ f₂ e hf
  have key := congrArg (fun F => F ⟨f₁, hf⟩) hT
  simp only [φT, ψT, AlgHom.comp_apply] at key
  have e1 : Subalgebra.inclusion h₁ ⟨(f₁ : Ω), hf⟩ = f₁ := Subtype.ext rfl
  have e2 : Subalgebra.inclusion h₂ ⟨(f₁ : Ω), hf⟩ = f₂ := Subtype.ext e
  rw [e1, e2] at key
  exact key

end
end AutomorphismAction
end StableToricRefinement
end Desingularization.LogResolution.PushedBall
