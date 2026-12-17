import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.LinearAlgebra
open Module

section

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.exists_mem_not_mem_of_two_proper (W : AddSubgroup M) (hW : Submodule.span K (W : Set M) = ⊤)
    (Na Nb : Submodule K M) (ha : Na ≠ ⊤) (hb : Nb ≠ ⊤) :
    ∃ x ∈ W, x ∉ Na ∧ x ∉ Nb := by
  have hex : ∀ N : Submodule K M, N ≠ ⊤ → ∃ x ∈ W, x ∉ N := by
    intro N hN
    by_contra h
    push Not at h
    apply hN
    rw [eq_top_iff, ← hW, Submodule.span_le]
    exact fun x hx => h x hx
  by_contra h
  push Not at h
  obtain ⟨x, hxW, hxa⟩ := hex Na ha
  obtain ⟨y, hyW, hyb⟩ := hex Nb hb
  have hxb : x ∈ Nb := h x hxW hxa
  have hya : y ∈ Na := by
    by_contra hya
    exact hyb (h y hyW hya)
  have hs : x + y ∈ W := W.add_mem hxW hyW
  by_cases hsa : x + y ∈ Na
  · apply hxa
    have := Na.sub_mem hsa hya
    simpa using this
  · apply hyb
    have := Nb.sub_mem (h _ hs hsa) hxb
    simpa using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.finrank_sup_span_singleton_of_not_mem [FiniteDimensional K M] (N : Submodule K M) {x : M} (hx : x ∉ N) :
    finrank K ↥(N ⊔ K ∙ x) = finrank K N + 1 := by
  have hx0 : x ≠ 0 := fun h => hx (h ▸ N.zero_mem)
  have hinf : N ⊓ (K ∙ x) = ⊥ := by
    rw [eq_bot_iff]
    intro y ⟨hyN, hyx⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hyx
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      apply hx
      have := N.smul_mem c⁻¹ hyN
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  have h := Submodule.finrank_sup_add_finrank_inf_eq N (K ∙ x)
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hx0] at h
  exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.exists_common_complement [FiniteDimensional K M] (W : AddSubgroup M)
    (hW : Submodule.span K (W : Set M) = ⊤) : ∀ (c : ℕ) (Na Nb : Submodule K M),
    finrank K Na + c = finrank K M → finrank K Nb + c = finrank K M →
    ∃ w : Fin c → M, (∀ i, w i ∈ W) ∧ Na ⊔ Submodule.span K (Set.range w) = ⊤ ∧
      Nb ⊔ Submodule.span K (Set.range w) = ⊤ := by
  intro c
  induction c with
  | zero =>
    intro Na Nb ha hb
    refine ⟨Fin.elim0, fun i => i.elim0, ?_, ?_⟩
    · rw [Submodule.eq_top_of_finrank_eq (S := Na) (by simpa using ha)]
      exact top_sup_eq _
    · rw [Submodule.eq_top_of_finrank_eq (S := Nb) (by simpa using hb)]
      exact top_sup_eq _
  | succ c ih =>
    intro Na Nb ha hb
    have hna : Na ≠ ⊤ := by
      intro h
      rw [h, finrank_top] at ha
      omega
    have hnb : Nb ≠ ⊤ := by
      intro h
      rw [h, finrank_top] at hb
      omega
    obtain ⟨x, hxW, hxa, hxb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.exists_mem_not_mem_of_two_proper W hW Na Nb hna hnb
    obtain ⟨w', hw'W, hw'a, hw'b⟩ := ih (Na ⊔ K ∙ x) (Nb ⊔ K ∙ x)
      (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.finrank_sup_span_singleton_of_not_mem Na hxa]; omega)
      (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.finrank_sup_span_singleton_of_not_mem Nb hxb]; omega)
    have h1 : (K ∙ x) ≤ Submodule.span K (Set.range (Fin.cons x w' : Fin (c + 1) → M)) :=
      Submodule.span_mono (by rintro _ rfl; exact ⟨0, rfl⟩)
    have h2 : Submodule.span K (Set.range w') ≤
        Submodule.span K (Set.range (Fin.cons x w' : Fin (c + 1) → M)) :=
      Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.succ, rfl⟩)
    refine ⟨Fin.cons x w', fun i => Fin.cases hxW hw'W i, ?_, ?_⟩
    · rw [eq_top_iff, ← hw'a]
      exact sup_le (sup_le le_sup_left (le_sup_of_le_right h1)) (le_sup_of_le_right h2)
    · rw [eq_top_iff, ← hw'b]
      exact sup_le (sup_le le_sup_left (le_sup_of_le_right h1)) (le_sup_of_le_right h2)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.span_comp_eq_top_of_sup_eq_top {Q : Type*} [AddCommGroup Q] [Module K Q] (π : M →ₗ[K] Q)
    (hπ : Function.Surjective π) {c : ℕ} (w : Fin c → M)
    (h : LinearMap.ker π ⊔ Submodule.span K (Set.range w) = ⊤) :
    Submodule.span K (Set.range (π ∘ w)) = ⊤ := by
  rw [Set.range_comp, Submodule.span_image, eq_top_iff]
  intro q _
  obtain ⟨m, rfl⟩ := hπ q
  have hm : m ∈ LinearMap.ker π ⊔ Submodule.span K (Set.range w) := h ▸ Submodule.mem_top
  obtain ⟨k, hk, s, hs, rfl⟩ := Submodule.mem_sup.mp hm
  refine ⟨s, hs, ?_⟩
  rw [map_add, LinearMap.mem_ker.mp hk, zero_add]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.LinearAlgebra
