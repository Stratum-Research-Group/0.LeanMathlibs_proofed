import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ParameterFamilyExtension
open Set MvPolynomial IntermediateField
open scoped NNReal
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction
universe u

variable {k : Type u} {Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {m : ℕ} {b : Fin m → Ω}

theorem norm_one_add_eq_one (ha : IsGaussTuple (normValuation Ω) K.val a 1) (l : Fin N) : ‖1 + a l‖ = 1 := by
  have h1 := (norm_le_norm_eval₂_of_isGaussTuple ha).1 l
  have h2 := (norm_le_norm_eval₂_of_isGaussTuple ha).2 (MvPolynomial.C 1 + MvPolynomial.X l) 0
  simp at h2
  refine le_antisymm ?_ h2
  refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
  simp [h1]

theorem exists_isTorusAction_hasGroupLaw (hB : IsLargeExtension k Ω) (hK : Algebra.trdeg k K < Cardinal.aleph0)
    {r : Fin m → ℝ≥0} (hr : ∀ i, 0 < r i) (hb : IsGaussTuple (normValuation Ω) (adjoinParams K a).val b r)
    (ha : IsGaussTuple (normValuation Ω) K.val a 1) (i : Fin m) (hN : 0 < N) :
    ∃ τ : ParameterFamily (adjoinParams K b) a, τ.IsTorusAction K b i ∧ τ.HasGroupLaw := by
  classical
  set l : Fin N := ⟨0, hN⟩
  set L := adjoinParams K a
  let u : Fin m → L := fun i' => if i' = i then 1 + ⟨a l, mem_sup_adjoin_range_self K a l⟩ else 1
  have hu : ∀ i', ((u i' : L) : Ω) = if i' = i then 1 + a l else 1 := fun i' => by
    by_cases h : i' = i <;> simp [u, h]
  have hun : ∀ i', ‖((u i' : L) : Ω)‖ = 1 := fun i' => by
    rw [hu]; split_ifs
    · exact norm_one_add_eq_one ha l
    · exact norm_one
  have hb' := isGaussTuple_mul_norm_one hb u hun
  set M := L ⊔ adjoin k (range b)
  have hLM : L ≤ M := le_sup_left
  obtain ⟨ψ, hψL, hψb, hψ⟩ := exists_isometric_extension_of_isGaussTuple hLM (mem_sup_adjoin_range_self L b) le_rfl hr hb (φ := L.val)
    (fun _ => rfl) hb'
  have htr : Algebra.trdeg k M < Cardinal.aleph0 := trdeg_sup_adjoin_range_finite _ (trdeg_sup_adjoin_range_finite _ hK a) b
  obtain ⟨j, hj, hjψ⟩ := hB.ext M htr ψ hψ
  have hjL : ∀ z ∈ L, j z = z := fun z hz => (hjψ ⟨z, hLM hz⟩).trans (hψL ⟨z, hz⟩)
  have hjb : ∀ i', j (b i') = b i' * u i' := fun i' =>
    (hjψ ⟨b i', mem_sup_adjoin_range_self L b i'⟩).trans (hψb i')
  have hja : ∀ i', j (a i') = a i' := fun i' => hjL _ (mem_sup_adjoin_range_self K a i')
  have hjK : ∀ f ∈ K, j f = f := fun f hf => hjL f (mem_sup_adjoin_range_of_mem K a hf)
  have hu0 : ∀ i', ((u i' : L) : Ω) ≠ 0 := fun i' h => by
    have := hun i'; rw [h, norm_zero] at this; exact zero_ne_one this
  have hMm : M.map (j : Ω →ₐ[k] Ω) = M := by
    apply le_antisymm
    · rw [IntermediateField.map_le_iff_le_comap]
      refine sup_le (fun z hz => ?_) (adjoin_le_iff.2 ?_)
      · show j z ∈ M
        rw [hjL z hz]; exact hLM hz
      · rintro _ ⟨i', rfl⟩
        show j (b i') ∈ M
        rw [hjb i']
        exact mul_mem (mem_sup_adjoin_range_self L b i') (hLM (u i').2)
    · refine sup_le (fun y hy => (IntermediateField.mem_map _).2 ⟨y, hLM hy, hjL y hy⟩)
        (adjoin_le_iff.2 ?_)
      rintro _ ⟨i', rfl⟩
      refine (IntermediateField.mem_map _).2
        ⟨b i' * ((u i' : L) : Ω)⁻¹, mul_mem (mem_sup_adjoin_range_self L b i') (inv_mem (hLM (u i').2)), ?_⟩
      change j (b i' * ((u i' : L) : Ω)⁻¹) = b i'
      rw [map_mul, map_inv₀, hjb i', hjL _ (u i').2]
      field_simp [hu0 i']
  have hX : adjoinParams (adjoinParams K b) a = M := sup_right_comm _ _ _
  let τ : ParameterFamily (adjoinParams K b) a := ⟨j, hj, hja, by rw [hX]; exact image_henselization_eq_of_map_eq j hj M hMm⟩
  refine ⟨τ, ⟨l, hjK, fun i' => ?_⟩, ?_⟩
  · change j (b i') = _
    rw [hjb i', hu i']
    split_ifs <;> simp
  have hjU : ∀ (j' : Ω ≃ₐ[k] Ω), (∀ f ∈ K, j' f = f) → ∀ i', j' ((u i' : L) : Ω) =
      if i' = i then 1 + j' (a l) else 1 := fun j' _ i' => by
    rw [hu i']; split_ifs <;> simp
  let c : Fin N → adjoinParams K b := fun t => if t = l then 1 else 0
  refine ⟨c, fun t => by by_cases h : t = l <;> simp [c, h], fun a' a'' _ Q₁ Q₂ Q₃ hQ₁ hQ₂ hQ₃ => ?_⟩
  obtain ⟨j₁, -, hj₁K, hj₁a, hQ₁'⟩ := hQ₁
  obtain ⟨j₂, -, hj₂K, hj₂a, hQ₂'⟩ := hQ₂
  obtain ⟨j₃, -, hj₃K, hj₃a, hQ₃'⟩ := hQ₃
  simp only [↓reduceIte] at hQ₁' hQ₂' hQ₃'
  have hM1 : K ≤ adjoinParams K b := le_sup_left
  have hK1 : ∀ f ∈ K, j₁ f = f := fun f hf => hj₁K ⟨f, hM1 hf⟩
  have hK3 : ∀ f ∈ K, j₃ f = f := fun f hf => hj₃K ⟨f, hM1 hf⟩
  have hK2 : ∀ f ∈ K, j₂ f = f := fun f hf => by
    rw [show j₂ f = Q₁ ⟨f, hM1 hf⟩ from hj₂K ⟨f, hM1 hf⟩, hQ₁']
    change j₁ (j f) = f
    rw [hjK f hf, hK1 f hf]
  have hb1 : ∀ i', j₁ (b i') = b i' := fun i' => hj₁K ⟨b i', mem_sup_adjoin_range_self K b i'⟩
  have hb3 : ∀ i', j₃ (b i') = b i' := fun i' => hj₃K ⟨b i', mem_sup_adjoin_range_self K b i'⟩
  have hb2 : ∀ i', j₂ (b i') = b i' * (if i' = i then 1 + a' l else 1) := fun i' => by
    rw [show j₂ (b i') = Q₁ ⟨b i', mem_sup_adjoin_range_self K b i'⟩ from hj₂K ⟨b i', mem_sup_adjoin_range_self K b i'⟩, hQ₁']
    change j₁ (j (b i')) = _
    rw [hjb i', map_mul, hb1, hjU j₁ hK1, hj₁a]
  have hQ : Q₂ = Q₃ := by
    refine ext_of_eq_on_tuple hM1 (mem_sup_adjoin_range_self K b) le_rfl (fun f => ?_) (fun i' => ?_)
    · rw [hQ₂', hQ₃']
      change j₂ (j f) = j₃ (j f)
      rw [hjK f f.2, hK2 f f.2, hK3 f f.2]
    · rw [hQ₂', hQ₃']
      change j₂ (j (b i')) = j₃ (j (b i'))
      rw [hjb i', map_mul, map_mul, hb2, hb3, hjU j₂ hK2, hjU j₃ hK3, hj₂a, hj₃a]
      split_ifs
      · simp only [c, if_pos rfl]
        push_cast
        ring
      · ring
  exact ⟨0, zero_lt_one, fun f => by rw [hQ]; simp⟩

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple
