import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FaceOfMonoid
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FaceOrthant
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit

variable {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {F : Set (Fin r → ℤ)}

theorem mem_face_orthant_iff (hQ : ∀ a, a ∈ Q ↔ ∀ i, 0 ≤ a i) (hF : IsFace Q F) (x : Fin r → ℤ) :
    x ∈ F ↔ (∀ i, 0 ≤ x i) ∧ ∀ i, Pi.single i (1 : ℤ) ∉ F → x i = 0 := by
  classical
  constructor
  · intro hx
    have hxQ := (hQ x).1 (hF.sub hx)
    refine ⟨hxQ, fun i hi => ?_⟩
    by_contra hne
    have h1 : 1 ≤ x i := by have := hxQ i; omega
    apply hi
    refine hF.face _ ((hQ _).2 fun j => ?_) (x - Pi.single i 1) ((hQ _).2 fun j => ?_) (by simpa using hx)
    · by_cases h : j = i
      · subst h; simp
      · simp [h]
    · by_cases h : j = i
      · subst h; simp; omega
      · simp [h]; exact hxQ j
  · rintro ⟨hx0, hxJ⟩
    have hsum : x = ∑ i, Pi.single i (x i) := (Finset.univ_sum_single x).symm
    rw [hsum]
    refine Finset.sum_induction _ (· ∈ F) (fun a b ha hb => hF.add _ ha _ hb) hF.zero (fun i _ => ?_)
    by_cases hi : Pi.single i (1 : ℤ) ∈ F
    · have : Pi.single i (x i) = (x i).toNat • (Pi.single i (1 : ℤ) : Fin r → ℤ) := by
        ext j
        by_cases h : j = i
        · subst h; simp; have := hx0 j; omega
        · simp [h]
      rw [this]; exact hF.nsmul_mem hi _
    · rw [hxJ i hi, Pi.single_zero]; exact hF.zero

theorem exists_quotient_orthant_of_isFace (hQ : ∀ a, a ∈ Q ↔ ∀ i, 0 ≤ a i) (hF : IsFace Q F) :
    ∃ (r' : ℕ) (φ : (Fin r → ℤ) →+ (Fin r' → ℤ)) (s : (Fin r' → ℤ) →+ (Fin r → ℤ)),
      (∀ x, φ (s x) = x) ∧ (∀ x, φ x = 0 ↔ ∃ f₁ ∈ F, ∃ f₂ ∈ F, x = f₁ - f₂) ∧ r' = rankModSpan F ∧
      ∀ b, b ∈ Q.map φ ↔ ∀ i, 0 ≤ b i := by
  classical
  let N := {i : Fin r // Pi.single i (1 : ℤ) ∉ F}
  let eqv : N ≃ Fin (Fintype.card N) := Fintype.equivFin N
  let φ : (Fin r → ℤ) →+ (Fin (Fintype.card N) → ℤ) :=
    AddMonoidHom.mk' (fun x j => x (eqv.symm j).1) (fun a b => rfl)
  let s : (Fin (Fintype.card N) → ℤ) →+ (Fin r → ℤ) :=
    AddMonoidHom.mk' (fun y i => if h : Pi.single i (1 : ℤ) ∈ F then 0 else y (eqv ⟨i, h⟩))
      (fun a b => by ext i; by_cases h : Pi.single i (1 : ℤ) ∈ F <;> simp [h])
  have hφ : ∀ x j, φ x j = x (eqv.symm j).1 := fun _ _ => rfl
  have hsv : ∀ y i, s y i = if h : Pi.single i (1 : ℤ) ∈ F then 0 else y (eqv ⟨i, h⟩) :=
    fun _ _ => rfl
  have hs : ∀ x, φ (s x) = x := by
    intro x; ext j
    rw [hφ, hsv, dif_neg (eqv.symm j).2]
    simp
  have hφ0 : ∀ x, φ x = 0 ↔ ∀ i, Pi.single i (1 : ℤ) ∉ F → x i = 0 := by
    intro x; constructor
    · intro h i hi
      have := congrFun h (eqv ⟨i, hi⟩)
      rw [hφ] at this; simpa using this
    · intro h; ext j; rw [hφ]; exact h _ (eqv.symm j).2
  have hker : ∀ x, φ x = 0 ↔ ∃ f₁ ∈ F, ∃ f₂ ∈ F, x = f₁ - f₂ := by
    intro x; rw [hφ0]; constructor
    · intro h
      refine ⟨fun i => max (x i) 0, (mem_face_orthant_iff hQ hF _).2 ⟨fun i => le_max_right _ _, fun i hi => ?_⟩,
        fun i => max (-x i) 0, (mem_face_orthant_iff hQ hF _).2 ⟨fun i => le_max_right _ _, fun i hi => ?_⟩, ?_⟩
      · simp [h i hi]
      · simp [h i hi]
      · ext i; simp only [Pi.sub_apply]; omega
    · rintro ⟨f₁, h₁, f₂, h₂, rfl⟩ i hi
      simp [((mem_face_orthant_iff hQ hF _).1 h₁).2 i hi, ((mem_face_orthant_iff hQ hF _).1 h₂).2 i hi]
  refine ⟨_, φ, s, hs, hker, ?_, ?_⟩
  · have hkerL : LinearMap.ker φ.toIntLinearMap = Submodule.span ℤ F := by
      ext x; rw [LinearMap.mem_ker]; show φ x = 0 ↔ _; rw [hker, mem_span_iff_exists_sub_of_isFace hF]
    have hsurj : Function.Surjective φ.toIntLinearMap := fun y => ⟨s y, hs y⟩
    have e1 := (LinearMap.quotKerEquivOfSurjective _ hsurj).finrank_eq
    rw [hkerL, Module.finrank_fin_fun] at e1
    have h := (Submodule.span ℤ F).finrank_quotient_add_finrank
    rw [Module.finrank_fin_fun] at h
    unfold rankModSpan; omega
  · intro b; constructor
    · rintro ⟨q, hq, rfl⟩ j
      exact (hQ q).1 hq _
    · intro hb
      refine ⟨s b, (hQ _).2 fun i => ?_, hs b⟩
      rw [hsv]; split_ifs
      · exact le_rfl
      · exact hb _

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FaceOrthant
