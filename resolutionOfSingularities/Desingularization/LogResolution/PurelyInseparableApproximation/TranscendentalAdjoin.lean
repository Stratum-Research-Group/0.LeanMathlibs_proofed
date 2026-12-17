import Desingularization.LogResolution.PurelyInseparableApproximation.TateSpanFiniteness
universe u
namespace Desingularization.LogResolution.DeckTransformations.NormContracting

open Polynomial IntermediateField

theorem mem_bot_of_isAlgebraic_of_mem_adjoin_transcendental {G A : Type u} [Field G] [Field A] [Algebra G A] {γ x : A}
    (hγ : Transcendental G γ) (hx : IsAlgebraic G x) (hmem : x ∈ G⟮γ⟯) :
    x ∈ (⊥ : IntermediateField G A) := by
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff _ _).mp hmem
  by_contra hne
  have hs : s ≠ 0 := by
    rintro rfl; apply hne; rw [hrs]; simp
  have hsγ : aeval γ s ≠ 0 := fun h => hγ ⟨s, hs, h⟩
  have hxC : x ∈ algebraicClosure G A := hx.isIntegral
  let R : (algebraicClosure G A)[X] :=
    r.map (algebraMap G _) - Polynomial.C (⟨x, hxC⟩ : algebraicClosure G A) * s.map (algebraMap G _)
  apply hγ.algebraicClosure
  refine ⟨R, ?_, ?_⟩
  · intro hR
    obtain ⟨i, hi⟩ : ∃ i, s.coeff i ≠ 0 := ⟨s.natDegree, by simpa using hs⟩
    have h0 := congrArg (fun q => ((q.coeff i : algebraicClosure G A) : A)) hR
    simp only [R, coeff_sub, coeff_C_mul, coeff_map, coeff_zero] at h0
    have h1 : algebraMap G A (r.coeff i) - x * algebraMap G A (s.coeff i) = 0 := h0
    apply hne
    rw [mem_bot]
    refine ⟨r.coeff i / s.coeff i, ?_⟩
    have hsi : algebraMap G A (s.coeff i) ≠ 0 := by simpa using hi
    rw [map_div₀]; field_simp; linear_combination h1
  · simp only [R, map_sub, map_mul, aeval_map_algebraMap, aeval_C]
    show aeval γ r - x * aeval γ s = 0
    rw [hrs]; field_simp; ring

variable (p : ℕ) [Fact p.Prime]

theorem exists_not_mem_adjoin_pow_pow {G A : Type u} [Field G] [Field A] [Algebra G A] [CharP G p] {x : A}
    (hx : ∃ n, x ^ p ^ n ∈ (algebraMap G A).range) (hxb : x ∉ (⊥ : IntermediateField G A))
    (γ : A) : ∃ M, x ∉ G⟮γ ^ p ^ M⟯ := by
  have : ExpChar G p := .prime (Fact.out)
  have hxp : x ∈ perfectClosure G A := (mem_perfectClosure_iff_pow_mem p).mpr hx
  by_cases hγ : IsAlgebraic G γ
  · have hint := hγ.isIntegral
    obtain ⟨n, g, hg, hgf⟩ := Polynomial.exists_separable_of_irreducible (p := p)
      (minpoly.irreducible hint) (Fact.out : p.Prime).ne_zero
    have hroot : aeval (γ ^ p ^ n) g = 0 := by
      rw [← expand_aeval, hgf, minpoly.aeval]
    have hsep : IsSeparable G (γ ^ p ^ n) := hg.of_dvd (minpoly.dvd G _ hroot)
    refine ⟨n, fun hmem => hxb ?_⟩
    have hle : G⟮γ ^ p ^ n⟯ ≤ separableClosure G A :=
      adjoin_simple_le_iff.mpr (mem_separableClosure_iff.mpr hsep)
    rw [← separableClosure_inf_perfectClosure G A]
    exact ⟨hle hmem, hxp⟩
  · refine ⟨0, fun hmem => hxb ?_⟩
    rw [pow_zero, pow_one] at hmem
    obtain ⟨n, a, ha⟩ := hx
    have hxa : IsAlgebraic G x := by
      refine ⟨X ^ p ^ n - Polynomial.C a, X_pow_sub_C_ne_zero
        (pow_pos (Fact.out : p.Prime).pos n) a, ?_⟩
      simp [ha]
    exact mem_bot_of_isAlgebraic_of_mem_adjoin_transcendental hγ hxa hmem

variable {p}

theorem exists_not_mem_sup_adjoin_range_pow_pow {k₀ A : Type u} [Field k₀] [Field A] [Algebra k₀ A] [CharP A p] (x : A) :
    ∀ (m : ℕ) (F : IntermediateField k₀ A), (∃ e, x ^ p ^ e ∈ F) → x ∉ F → ∀ β : Fin m → A,
      ∃ M, x ∉ F ⊔ IntermediateField.adjoin k₀ (Set.range fun i => β i ^ p ^ M) := by
  intro m
  induction m with
  | zero => intro F _ hxF β; refine ⟨0, ?_⟩; simpa using hxF
  | succ m ih =>
    intro F he hxF β
    have : CharP F p := (RingHom.charP_iff_charP (algebraMap F A) p).mpr inferInstance
    obtain ⟨e, he⟩ := he
    obtain ⟨M₁, hM₁⟩ := exists_not_mem_adjoin_pow_pow p (G := F) (x := x) ⟨e, ⟨⟨_, he⟩, rfl⟩⟩
      (by rw [mem_bot]; rintro ⟨y, hy⟩; apply hxF; rw [← hy]; exact y.2) (β 0)
    have hG : x ∉ F ⊔ IntermediateField.adjoin k₀ {β 0 ^ p ^ M₁} := by
      rw [← restrictScalars_adjoin_eq_sup, mem_restrictScalars]; exact hM₁
    obtain ⟨M₂, hM₂⟩ := ih _ ⟨e, (le_sup_left : F ≤ _) he⟩ hG (fun j : Fin m => β j.succ)
    have aux : ∀ z ∈ Set.range (fun i => β i ^ p ^ (M₁ + M₂)), z ∈ ((F ⊔ IntermediateField.adjoin k₀ {β 0 ^ p ^ M₁}) ⊔
          IntermediateField.adjoin k₀ (Set.range fun j : Fin m => β j.succ ^ p ^ M₂)) := by
      rintro _ ⟨i, rfl⟩
      cases i using Fin.cases with
      | zero =>
        have h : (β 0 ^ p ^ M₁) ^ p ^ M₂ = β 0 ^ p ^ (M₁ + M₂) := by rw [← pow_mul, ← pow_add]
        beta_reduce
        rw [← h]
        exact (le_sup_left : _ ≤ _ ⊔ IntermediateField.adjoin k₀ (Set.range fun j : Fin m => β j.succ ^ p ^ M₂))
          ((le_sup_right : IntermediateField.adjoin k₀ {β 0 ^ p ^ M₁} ≤ F ⊔ _)
            (pow_mem (subset_adjoin _ _ (Set.mem_singleton _)) _))
      | succ j =>
        have h : (β j.succ ^ p ^ M₂) ^ p ^ M₁ = β j.succ ^ p ^ (M₁ + M₂) := by
          rw [← pow_mul, ← pow_add, add_comm]
        beta_reduce
        rw [← h]
        exact (le_sup_right : IntermediateField.adjoin k₀ (Set.range fun j : Fin m => β j.succ ^ p ^ M₂) ≤ _)
          (pow_mem (subset_adjoin k₀ (Set.range fun j : Fin m => β j.succ ^ p ^ M₂) ⟨j, rfl⟩) _)
    refine ⟨M₁ + M₂, fun hmem => hM₂ ?_⟩
    have hle : F ⊔ IntermediateField.adjoin k₀ (Set.range fun i => β i ^ p ^ (M₁ + M₂)) ≤
        (F ⊔ IntermediateField.adjoin k₀ {β 0 ^ p ^ M₁}) ⊔
          IntermediateField.adjoin k₀ (Set.range fun j : Fin m => β j.succ ^ p ^ M₂) := by
      refine sup_le (le_sup_left.trans le_sup_left) ?_
      rw [adjoin_le_iff]
      intro z hz
      exact aux z hz
    exact hle hmem

end Desingularization.LogResolution.DeckTransformations.NormContracting
