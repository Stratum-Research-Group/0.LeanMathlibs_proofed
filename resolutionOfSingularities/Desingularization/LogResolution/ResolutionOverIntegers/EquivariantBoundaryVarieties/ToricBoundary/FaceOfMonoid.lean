import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart

variable {r : ℕ}

structure IsFace (Q : AddSubmonoid (Fin r → ℤ)) (F : Set (Fin r → ℤ)) : Prop where
  sub : F ⊆ Q
  zero : (0 : Fin r → ℤ) ∈ F
  add : ∀ x ∈ F, ∀ y ∈ F, x + y ∈ F
  face : ∀ x ∈ Q, ∀ y ∈ Q, x + y ∈ F → x ∈ F

section
variable {Q : AddSubmonoid (Fin r → ℤ)} {F : Set (Fin r → ℤ)}

theorem IsFace.nsmul_mem (hF : IsFace Q F) {x : Fin r → ℤ} (hx : x ∈ F) (m : ℕ) : m • x ∈ F := by
  induction m with
  | zero => rw [zero_smul]; exact hF.zero
  | succ m ih => rw [succ_nsmul]; exact hF.add _ ih _ hx

theorem mem_span_iff_exists_sub_of_isFace (hF : IsFace Q F) (x : Fin r → ℤ) :
    x ∈ Submodule.span ℤ F ↔ ∃ f₁ ∈ F, ∃ f₂ ∈ F, x = f₁ - f₂ := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨x, hx, 0, hF.zero, by simp⟩
    | zero => exact ⟨0, hF.zero, 0, hF.zero, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      obtain ⟨c, hc, d, hd, rfl⟩ := hy
      exact ⟨a + c, hF.add _ ha _ hc, b + d, hF.add _ hb _ hd, by abel⟩
    | smul n x _ hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
      · exact ⟨m • a, hF.nsmul_mem ha m, m • b, hF.nsmul_mem hb m, by rw [smul_sub, natCast_zsmul, natCast_zsmul]⟩
      · exact ⟨m • b, hF.nsmul_mem hb m, m • a, hF.nsmul_mem ha m, by
          rw [smul_sub, neg_smul, neg_smul, natCast_zsmul, natCast_zsmul]; abel⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)

theorem mem_span_face_of_nsmul_mem (hQ : IsToric Q) (hF : IsFace Q F) (x : Fin r → ℤ) (n : ℕ) (hn : 0 < n)
    (hx : n • x ∈ Submodule.span ℤ F) : x ∈ Submodule.span ℤ F := by
  obtain ⟨f₁, h₁, f₂, h₂, he⟩ := (mem_span_iff_exists_sub_of_isFace hF _).1 hx
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hkey : (m + 1) • (x + f₂) = f₁ + m • f₂ := by
    rw [smul_add, he, succ_nsmul]; abel
  have hF' : (m + 1) • (x + f₂) ∈ F := by rw [hkey]; exact hF.add _ h₁ _ (hF.nsmul_mem h₂ m)
  have hxQ : x + f₂ ∈ Q := hQ.2.1 _ (m + 1) (Nat.succ_pos m) (hF.sub hF')
  have hxF : x + f₂ ∈ F := by
    rcases m with _ | m
    · simpa using hF'
    · refine hF.face _ hxQ ((m + 1) • (x + f₂)) (AddSubmonoid.nsmul_mem _ hxQ _) ?_
      rw [← succ_nsmul']; exact hF'
  exact (mem_span_iff_exists_sub_of_isFace hF _).2 ⟨x + f₂, hxF, f₂, h₂, by abel⟩

theorem isTorsionFree_quotient_span_face (hQ : IsToric Q) (hF : IsFace Q F) :
    Module.IsTorsionFree ℤ ((Fin r → ℤ) ⧸ Submodule.span ℤ F) := by
  refine Module.IsTorsionFree.of_smul_eq_zero ?_
  intro n m hm
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ m
  by_cases hn : n = 0
  · exact Or.inl hn
  refine Or.inr ?_
  rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hm
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · refine mem_span_face_of_nsmul_mem hQ hF x k (by omega) ?_
    rwa [natCast_zsmul] at hm
  · refine mem_span_face_of_nsmul_mem hQ hF x k (by omega) ?_
    rw [neg_smul, Submodule.neg_mem_iff, natCast_zsmul] at hm; exact hm

theorem exists_splitSurjective_ker_eq_face_sub (hQ : IsToric Q) (hF : IsFace Q F) :
    ∃ (r' : ℕ) (φ : (Fin r → ℤ) →+ (Fin r' → ℤ)) (s : (Fin r' → ℤ) →+ (Fin r → ℤ)),
      (∀ x, φ (s x) = x) ∧ (∀ x, φ x = 0 ↔ ∃ f₁ ∈ F, ∃ f₂ ∈ F, x = f₁ - f₂) ∧ r' = rankModSpan F := by
  set L := Submodule.span ℤ F
  have := isTorsionFree_quotient_span_face hQ hF
  let b := Module.finBasis ℤ ((Fin r → ℤ) ⧸ L)
  obtain ⟨sl, hsl⟩ := Module.projective_lifting_property L.mkQ LinearMap.id L.mkQ_surjective
  refine ⟨_, (b.equivFun.toLinearMap ∘ₗ L.mkQ).toAddMonoidHom,
    (sl ∘ₗ b.equivFun.symm.toLinearMap).toAddMonoidHom, ?_, ?_, ?_⟩
  · intro x
    have h1 : L.mkQ (sl (b.equivFun.symm x)) = b.equivFun.symm x := by
      rw [← LinearMap.comp_apply, hsl, LinearMap.id_apply]
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe]
    rw [h1, LinearEquiv.apply_symm_apply]
  · intro x
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact mem_span_iff_exists_sub_of_isFace hF x
  · have h := L.finrank_quotient_add_finrank
    rw [Module.finrank_fin_fun] at h
    unfold rankModSpan; change _ = r - Module.finrank ℤ L; omega

theorem isToric_map_of_ker_eq_face_sub (hQ : IsToric Q) (hF : IsFace Q F) {r' : ℕ} (φ : (Fin r → ℤ) →+ (Fin r' → ℤ))
    (s : (Fin r' → ℤ) →+ (Fin r → ℤ)) (hs : ∀ x, φ (s x) = x)
    (hker : ∀ x, φ x = 0 ↔ ∃ f₁ ∈ F, ∃ f₂ ∈ F, x = f₁ - f₂) : IsToric (Q.map φ) := by
  refine ⟨hQ.1.map φ, ?_, ?_⟩
  · intro a n hn ha
    obtain ⟨q, hq, hqa⟩ := AddSubmonoid.mem_map.1 ha
    have h0 : φ (n • s a - q) = 0 := by rw [map_sub, map_nsmul, hs, hqa, sub_self]
    obtain ⟨f₁, h₁, f₂, h₂, he⟩ := (hker _).1 h0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hkey : (m + 1) • (s a + f₂) = q + f₁ + m • f₂ := by
      have : (m + 1) • s a = q + (f₁ - f₂) := by rw [← he]; abel
      rw [smul_add, this, succ_nsmul]; abel
    have hmem : (m + 1) • (s a + f₂) ∈ Q := by
      rw [hkey]
      exact Q.add_mem (Q.add_mem hq (hF.sub h₁)) (AddSubmonoid.nsmul_mem _ (hF.sub h₂) _)
    have hsQ := hQ.2.1 _ (m + 1) (Nat.succ_pos m) hmem
    have hf2 : φ f₂ = 0 := (hker _).2 ⟨f₂, h₂, 0, hF.zero, by simp⟩
    exact AddSubmonoid.mem_map.2 ⟨_, hsQ, by rw [map_add, hs, hf2, add_zero]⟩
  · rw [AddSubmonoid.coe_map, ← AddMonoidHom.map_closure, hQ.2.2, eq_top_iff]
    intro a _
    exact ⟨s a, AddSubgroup.mem_top _, hs a⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit
