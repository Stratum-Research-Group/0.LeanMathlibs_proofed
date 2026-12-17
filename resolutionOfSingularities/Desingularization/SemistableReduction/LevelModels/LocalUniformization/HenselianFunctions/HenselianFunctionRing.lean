import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselPresentations
open MvPolynomial
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace IsHenselianFunction

variable {A : Type u} [CommRing A] {F : Type u} [NormedField F] {I : Ideal A}

theorem isHenselianFunctionWithResidue_apply (a : A) : IsHenselianFunctionWithResidue I (fun π : A →+* F => π a) a :=
  ⟨Presentation.trivial I, C a, by simp, fun π _ y _ => by simp⟩

theorem isHenselianFunctionWithResidue_add {f g : (A →+* F) → F} {a b : A} (hf : IsHenselianFunctionWithResidue I f a) (hg : IsHenselianFunctionWithResidue I g b) :
    IsHenselianFunctionWithResidue I (fun π => f π + g π) (a + b) := by
  obtain ⟨q, z, w, hz, hw⟩ := exists_henselSystem_representsOn_pair (F := F) hf hg
  refine ⟨q, z + w, ?_, fun π hπ y hy => ?_⟩
  · have := add_mem hz.1 hw.1
    convert this using 1
    simp only [map_add]
    ring
  · show f π + g π = _
    rw [hz.2 π hπ y hy, hw.2 π hπ y hy, eval₂_add]

theorem isHenselianFunctionWithResidue_mul {f g : (A →+* F) → F} {a b : A} (hf : IsHenselianFunctionWithResidue I f a) (hg : IsHenselianFunctionWithResidue I g b) :
    IsHenselianFunctionWithResidue I (fun π => f π * g π) (a * b) := by
  obtain ⟨q, z, w, hz, hw⟩ := exists_henselSystem_representsOn_pair (F := F) hf hg
  refine ⟨q, z * w, ?_, fun π hπ y hy => ?_⟩
  · have := add_mem (I.mul_mem_right (aeval q.y₀ w) hz.1) (I.mul_mem_left a hw.1)
    convert this using 1
    simp only [map_mul]
    ring
  · show f π * g π = _
    rw [hz.2 π hπ y hy, hw.2 π hπ y hy, eval₂_mul]

theorem isHenselianFunctionWithResidue_neg {f : (A →+* F) → F} {a : A} (hf : IsHenselianFunctionWithResidue I f a) : IsHenselianFunctionWithResidue I (fun π => - f π) (- a) := by
  obtain ⟨p, z, h1, h2⟩ := hf
  refine ⟨p, -z, ?_, fun π hπ y hy => ?_⟩
  · have := I.neg_mem h1
    convert this using 1
    simp only [map_neg]
    ring
  · show - f π = _
    rw [h2 π hπ y hy, eval₂_neg]

theorem isHenselianFunctionWithResidue_of_sub_mem {f : (A →+* F) → F} {a b : A} (hf : IsHenselianFunctionWithResidue I f a) (h : a - b ∈ I) : IsHenselianFunctionWithResidue I f b := by
  obtain ⟨p, z, h1, h2⟩ := hf
  refine ⟨p, z, ?_, h2⟩
  have := add_mem h1 h
  simpa using this

theorem isHenselianFunctionWithResidue_congr {f g : (A →+* F) → F} {a : A} (hf : IsHenselianFunctionWithResidue I f a) (h : ∀ π, IsAdmissiblePoint I π → g π = f π) :
    IsHenselianFunctionWithResidue I g a := by
  obtain ⟨p, z, h1, h2⟩ := hf
  exact ⟨p, z, h1, fun π hπ y hy => (h π hπ).trans (h2 π hπ y hy)⟩

theorem isHenselianFunctionWithResidue_inv {f : (A →+* F) → F} {a u : A} (hf : IsHenselianFunctionWithResidue I f a) (hu : u * a - 1 ∈ I) :
    IsHenselianFunctionWithResidue I (fun π => (f π)⁻¹) u := by
  obtain ⟨p, z, h1, h2⟩ := hf
  have hu' : u * aeval p.y₀ z - 1 ∈ I := by
    have := add_mem (I.mul_mem_left u h1) hu
    convert this using 1
    ring
  obtain ⟨q, ρ, σ, -, hσ, hs⟩ := exists_henselSystem_extension (F := F) p 1
    (fun _ => rename Sum.inl z * X (Sum.inr 0) - 1) (fun _ => u)
    (fun _ => by
      simp only [map_sub, map_mul, aeval_rename, Sum.elim_comp_inl, aeval_X, Sum.elim_inr, map_one]
      convert hu' using 2
      ring)
    ⟨u, by
      convert hu' using 3
      simp [pderiv_inr_rename_inl, eval_rename, Sum.elim_comp_inl]⟩
  refine ⟨q, X (σ 0), by simp [hσ], fun π hπ y hy => ?_⟩
  obtain ⟨h3, h4, -⟩ := (hs π y).1 hy
  show (f π)⁻¹ = _
  rw [h2 π hπ _ h3, eval₂_X]
  have := h4 0
  simp only [eval₂_sub, eval₂_mul, eval₂_rename, Sum.elim_comp_inl, eval₂_X, Sum.elim_inr, eval₂_one,
    sub_eq_zero] at this
  exact inv_eq_of_mul_eq_one_right this

variable [IsUltrametricDist F]

theorem norm_eval₂_sub_lt_one {σ : Type*} (π : A →+* F) (hπ : ∀ a, ‖π a‖ ≤ 1) (t t' : σ → F) (ht : ∀ i, ‖t i‖ ≤ 1)
    (ht' : ∀ i, ‖t' i‖ ≤ 1) (h : ∀ i, ‖t i - t' i‖ < 1) (z : MvPolynomial σ A) :
    ‖eval₂ π t z‖ ≤ 1 ∧ ‖eval₂ π t z - eval₂ π t' z‖ < 1 := by
  induction z using MvPolynomial.induction_on with
  | C a => simp [hπ]
  | add p q hp hq =>
    simp only [eval₂_add]
    refine ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp.1 hq.1), ?_⟩
    have e : eval₂ π t p + eval₂ π t q - (eval₂ π t' p + eval₂ π t' q) =
      (eval₂ π t p - eval₂ π t' p) + (eval₂ π t q - eval₂ π t' q) := by ring
    rw [e]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hp.2 hq.2)
  | mul_X p i hp =>
    simp only [eval₂_mul, eval₂_X]
    refine ⟨by rw [norm_mul]; exact mul_le_one₀ hp.1 (norm_nonneg _) (ht i), ?_⟩
    have e : eval₂ π t p * t i - eval₂ π t' p * t' i =
      (eval₂ π t p - eval₂ π t' p) * t' i + eval₂ π t p * (t i - t' i) := by ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (ht' i)) hp.2
    · rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hp.1) (h i)

theorem eval₂_apply_eq_apply_aeval {σ : Type*} (π : A →+* F) (y₀ : σ → A) (z : MvPolynomial σ A) :
    eval₂ π (fun i => π (y₀ i)) z = π (aeval y₀ z) := by
  rw [aeval_def, eval₂_comp_left π (algebraMap A A) y₀ z]
  simp [Function.comp_def]

theorem norm_le_one_of_isHenselSolution {p : HenselSystem A I} {π : A →+* F} (hπ : IsAdmissiblePoint I π) {y} (hy : p.IsHenselSolution π y) (i) : ‖y i‖ ≤ 1 := by
  have h3 := IsUltrametricDist.norm_add_le_max (y i - π (p.y₀ i)) (π (p.y₀ i))
  rw [sub_add_cancel] at h3
  exact h3.trans (max_le (hy.2 i).le (hπ.1 _))

theorem norm_sub_lt_one_and_norm_le_one [CompleteSpace F] {f : (A →+* F) → F} {a : A} (hf : IsHenselianFunctionWithResidue I f a) (π : A →+* F)
    (hπ : IsAdmissiblePoint I π) : ‖f π - π a‖ < 1 ∧ ‖f π‖ ≤ 1 := by
  obtain ⟨p, z, h1, h2⟩ := hf
  obtain ⟨y, hy, -⟩ := existsUnique_isHenselSolution p π hπ
  obtain ⟨h3, h4⟩ := norm_eval₂_sub_lt_one π hπ.1 y (fun i => π (p.y₀ i)) (norm_le_one_of_isHenselSolution hπ hy) (fun _ => hπ.1 _) hy.2 z
  rw [h2 π hπ y hy]
  refine ⟨?_, h3⟩
  rw [eval₂_apply_eq_apply_aeval] at h4
  have e : eval₂ π y z - π a = (eval₂ π y z - π (aeval p.y₀ z)) + π (aeval p.y₀ z - a) := by simp
  rw [e]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h4 (hπ.2 _ h1))

theorem henselianFunctionRingOps [CompleteSpace F] : HenselianFunctionRingOps A F I :=
  ⟨isHenselianFunctionWithResidue_apply, fun _ _ _ _ hf hg => ⟨isHenselianFunctionWithResidue_add hf hg, isHenselianFunctionWithResidue_mul hf hg, isHenselianFunctionWithResidue_neg hf⟩, fun _ _ _ hf h => isHenselianFunctionWithResidue_of_sub_mem hf h,
    fun _ _ _ hf h => isHenselianFunctionWithResidue_congr hf h, fun _ _ hf π hπ => norm_sub_lt_one_and_norm_le_one hf π hπ, fun _ _ _ hf hu => isHenselianFunctionWithResidue_inv hf hu⟩

theorem isHenselianFunctionWithResidue_eval₂ {B : Type u} [CommRing B] (T : (A →+* F) → (B →+* F)) (τ : B →+* A ⧸ I)
    (hT : ∀ b a, Ideal.Quotient.mk I a = τ b → IsHenselianFunctionWithResidue I (fun π => T π b) a)
    {σ : Type*} (y : (A →+* F) → σ → F) (y₀ : σ → A) (hy : ∀ l, IsHenselianFunctionWithResidue I (fun π => y π l) (y₀ l))
    (P : MvPolynomial σ B) (a : A)
    (ha : Ideal.Quotient.mk I a = eval₂ τ (fun l => Ideal.Quotient.mk I (y₀ l)) P) :
    IsHenselianFunctionWithResidue I (fun π => eval₂ (T π) (y π) P) a := by
  induction P using MvPolynomial.induction_on generalizing a with
  | C b =>
    simp only [eval₂_C] at ha ⊢
    exact hT b a ha
  | add p q hp hq =>
    obtain ⟨a₁, h₁⟩ := Ideal.Quotient.mk_surjective (eval₂ τ (fun l => Ideal.Quotient.mk I (y₀ l)) p)
    obtain ⟨a₂, h₂⟩ := Ideal.Quotient.mk_surjective (eval₂ τ (fun l => Ideal.Quotient.mk I (y₀ l)) q)
    have := isHenselianFunctionWithResidue_add (hp a₁ h₁) (hq a₂ h₂)
    simp only [eval₂_add]
    refine isHenselianFunctionWithResidue_of_sub_mem this (Ideal.Quotient.eq.1 ?_)
    rw [map_add, h₁, h₂, ha, eval₂_add]
  | mul_X p n hp =>
    obtain ⟨a₁, h₁⟩ := Ideal.Quotient.mk_surjective (eval₂ τ (fun l => Ideal.Quotient.mk I (y₀ l)) p)
    have := isHenselianFunctionWithResidue_mul (hp a₁ h₁) (hy n)
    simp only [eval₂_mul, eval₂_X]
    refine isHenselianFunctionWithResidue_of_sub_mem this (Ideal.Quotient.eq.1 ?_)
    rw [map_mul, h₁, ha, eval₂_mul, eval₂_X]

end IsHenselianFunction
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
