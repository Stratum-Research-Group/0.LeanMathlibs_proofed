import Mathlib
import Foliation.AllRanks.Global.Stages.RootChartEtaleStatements

universe u

namespace Foliation.AllRanks.Global.Stages

open Statement.RationalCharts Desingularization.LogRegularModels Compat.Torification Resolution Stages

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem mem_normE_iff_isIntegral_mem_adjoin (C : Subalgebra k E) (x : E) :
    x ∈ normE C ↔ IsIntegral C x ∧ x ∈ IntermediateField.adjoin k (C : Set E) := Iff.rfl

theorem isIntegral_mono_subalgebra {C D : Subalgebra k E} (h : C ≤ D) {x : E} (hx : IsIntegral C x) : IsIntegral D x := by
  let _ : Algebra C D := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower C D E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact hx.tower_top

theorem isIntegral_subalgebra_of_mem {C : Subalgebra k E} {x : E} (hx : x ∈ C) : IsIntegral C x := by
  have : x = algebraMap C E ⟨x, hx⟩ := rfl
  rw [this]; exact isIntegral_algebraMap

theorem subalgebra_le_normE (C : Subalgebra k E) : C ≤ normE C := fun x hx =>
  ⟨isIntegral_subalgebra_of_mem hx, IntermediateField.subset_adjoin k (C : Set E) hx⟩

theorem mem_of_isIntegral_of_mem_adjoin_of_normal {C B : Subalgebra k E} (hCB : C ≤ B) (hB : IsNormalDomE B) {x : E}
    (hxi : IsIntegral B x) (hxa : x ∈ IntermediateField.adjoin k (C : Set E)) : x ∈ B := by
  rw [IntermediateField.mem_adjoin_iff_div] at hxa
  obtain ⟨r, hr, s, hs, rfl⟩ := hxa
  rw [Algebra.adjoin_eq] at hr hs
  by_cases h0 : s = 0
  · rw [h0, div_zero]; exact B.zero_mem
  · exact hB.2 _ ⟨r, hCB hr, s, hCB hs, h0, rfl⟩ hxi

theorem normE_le_of_normal {C B : Subalgebra k E} (hCB : C ≤ B) (hB : IsNormalDomE B) : normE C ≤ B := fun x hx =>
  mem_of_isIntegral_of_mem_adjoin_of_normal hCB hB (isIntegral_mono_subalgebra hCB hx.1) hx.2

theorem normE_mono {C D : Subalgebra k E} (h : C ≤ D) : normE C ≤ normE D := fun x hx =>
  ⟨isIntegral_mono_subalgebra h hx.1, IntermediateField.adjoin.mono k _ _ (fun y hy => h hy) hx.2⟩

theorem mem_normE_of_isIntegral_of_mem_adjoin {C : Subalgebra k E} {x : E} (hi : IsIntegral C x) (ha : x ∈ IntermediateField.adjoin k (C : Set E)) :
    x ∈ normE C := ⟨hi, ha⟩

theorem mem_rootChart_iff (B : Subalgebra k E) (J : Set E) (ph s x : E) :
    x ∈ rootChart B J ph s ↔ IsIntegral (Algebra.adjoin k ((B : Set E) ∪ (fun f => f / ph) '' J)) x ∧
      x ∈ IntermediateField.adjoin k ((B : Set E) ∪ {s}) := Iff.rfl

theorem base_le_rootChart (B : Subalgebra k E) (J : Set E) (ph s : E) : B ≤ rootChart B J ph s := fun x hx =>
  ⟨isIntegral_subalgebra_of_mem (Algebra.subset_adjoin (Or.inl hx)), IntermediateField.subset_adjoin k _ (Or.inl hx)⟩

theorem div_mem_rootChart (B : Subalgebra k E) (J : Set E) (ph s : E) (hJ : J ⊆ B) (hph : ph ∈ B) {x : E} (hx : x ∈ J) :
    x / ph ∈ rootChart B J ph s :=
  ⟨isIntegral_subalgebra_of_mem (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)),
    (IntermediateField.adjoin k ((B : Set E) ∪ {s})).div_mem (IntermediateField.subset_adjoin k _ (Or.inl (hJ hx)))
      (IntermediateField.subset_adjoin k _ (Or.inl hph))⟩

theorem root_mem_rootChart (B : Subalgebra k E) (J : Set E) (ph s : E) (e : ℕ) (he : 0 < e) (hs : s ^ e = ph)
    (hph : ph ∈ B) : s ∈ rootChart B J ph s := by
  refine ⟨?_, IntermediateField.subset_adjoin k _ (Or.inr rfl)⟩
  refine IsIntegral.of_pow he ?_
  rw [hs]; exact isIntegral_subalgebra_of_mem (Algebra.subset_adjoin (Or.inl hph))

theorem rootChart_le_of_normal {B T : Subalgebra k E} (J : Set E) (ph s : E) (hT : IsNormalDomE T) (hBT : B ≤ T)
    (hJT : ∀ x ∈ J, x / ph ∈ T) (hsT : s ∈ T) : rootChart B J ph s ≤ T := by
  intro x ⟨hi, ha⟩
  have h1 : Algebra.adjoin k ((B : Set E) ∪ (fun f => f / ph) '' J) ≤ T := Algebra.adjoin_le (by
    rintro y (hy | ⟨z, hz, rfl⟩)
    · exact hBT hy
    · exact hJT z hz)
  have h2 : Algebra.adjoin k ((B : Set E) ∪ {s}) ≤ T := Algebra.adjoin_le (by
    rintro y (hy | rfl)
    · exact hBT hy
    · exact hsT)
  refine mem_of_isIntegral_of_mem_adjoin_of_normal h2 hT (isIntegral_mono_subalgebra h1 hi) ?_
  exact IntermediateField.adjoin.mono k _ _ (Algebra.subset_adjoin) ha

theorem autImage_rootChart_le_of_normal (K : IntermediateField k E) (σ : E ≃ₐ[K] E) {B' T : Subalgebra k E} (J' : Set E) (ph' s' : E)
    (hT : IsNormalDomE T) (hBT : autImage K σ B' ≤ T) (hJT : ∀ x ∈ J', σ x / σ ph' ∈ T) (hsT : σ s' ∈ T) :
    autImage K σ (rootChart B' J' ph' s') ≤ T := by
  rintro _ ⟨x, ⟨hi, ha⟩, rfl⟩
  let τ : E →ₐ[k] E := σ.toAlgHom.restrictScalars k
  have h1 : (Algebra.adjoin k ((B' : Set E) ∪ (fun f => f / ph') '' J')).map τ ≤ T := by
    rw [AlgHom.map_adjoin]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨y, (hy | ⟨z, hz, rfl⟩), rfl⟩
    · exact hBT ⟨y, hy, rfl⟩
    · show τ (z / ph') ∈ T
      rw [map_div₀]; exact hJT z hz
  have hi' : IsIntegral T (τ x) := by
    set A := Algebra.adjoin k ((B' : Set E) ∪ (fun f => f / ph') '' J') with hA
    have h3 : IsIntegral (A.map τ) (τ x) :=
      IsIntegral.map_of_comp_eq (τ.subalgebraMap A).toRingHom τ.toRingHom (RingHom.ext fun _ => rfl) hi
    exact isIntegral_mono_subalgebra h1 h3
  have h2 : Algebra.adjoin k ((autImage K σ B' : Set E) ∪ {σ s'}) ≤ T := Algebra.adjoin_le (by
    rintro y (hy | rfl)
    · exact hBT hy
    · exact hsT)
  refine mem_of_isIntegral_of_mem_adjoin_of_normal h2 hT hi' ?_
  have h4 : τ x ∈ (IntermediateField.adjoin k ((B' : Set E) ∪ {s'})).map τ := ⟨x, ha, rfl⟩
  rw [IntermediateField.adjoin_map] at h4
  refine IntermediateField.adjoin.mono k _ _ ?_ h4
  rintro _ ⟨y, (hy | rfl), rfl⟩
  · exact Algebra.subset_adjoin (Or.inl ⟨y, hy, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inr rfl)

theorem div_mem_of_mem_spanIn {C D : Subalgebra k E} (hCD : C ≤ D) {S : Set E} {d x : E} (hx : x ∈ spanIn C S)
    (hS : ∀ y ∈ S, y / d ∈ D) : x / d ∈ D := by
  have hx' : x ∈ Submodule.span C S := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact hS y hy
  | zero => rw [zero_div]; exact D.zero_mem
  | add a b _ _ ha hb => rw [add_div]; exact D.add_mem ha hb
  | smul c a _ ha =>
    show (c : E) * a / d ∈ D
    rw [mul_div_assoc]; exact D.mul_mem (hCD c.2) ha

end Foliation.AllRanks.Global.Stages
