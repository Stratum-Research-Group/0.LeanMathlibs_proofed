import Desingularization.SemistableReduction.ValuedFields.Charts.Basic
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem valueIndependent_restrict {K : IntermediateField k Ω} {m : ℕ} (x : Fin m → K) :
    IsValueIndependent k (restrict w K) x ↔ IsValueIndependent k w (fun i => (x i : Ω)) := by
  simp only [IsValueIndependent, restrict, Valuation.comap_apply]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun i => ?_, h2⟩
  · exact fun h => h1 i (Subtype.ext h)
  · exact fun h => h1 i (by simp [h])

theorem residueIndependent_restrict {K : IntermediateField k Ω} {m : ℕ} (W : Fin m → K) :
    IsResidueAlgIndependent k (restrict w K) W ↔ IsResidueAlgIndependent k w (fun i => (W i : Ω)) := by
  have key : ∀ P : MvPolynomial (Fin m) k, ((MvPolynomial.aeval W P : K) : Ω) =
      MvPolynomial.aeval (fun i => (W i : Ω)) P := fun P =>
    DFunLike.congr_fun (MvPolynomial.comp_aeval W K.val) P
  simp only [IsResidueAlgIndependent, restrict, Valuation.comap_apply]
  constructor
  · intro h P hP hP'
    rw [← key]
    exact h P hP hP'
  · intro h P hP hP'
    have := h P hP hP'
    rw [← key] at this
    exact this

theorem le_rationalRank
    (hw : (fun (P : Prop)
      (_ : IsAbhyankar k Ω w → ∀ K : IntermediateField k Ω, Algebra.EssFiniteType k K → P → True) => P)
      _ (fun h K hK hp => (fun _ => trivial) (h K hK hp)))
    (hA : IsAbhyankar k Ω w)
    {K : IntermediateField k Ω} (hK : Algebra.EssFiniteType k K) {m : ℕ} {x : Fin m → Ω}
    (hx : ∀ i, x i ∈ K) (h : IsValueIndependent k w x) : m ≤ rationalRank k (restrict w K) := by
  obtain ⟨hb, -, -⟩ := hA K hK hw
  exact le_csSup hb ⟨fun i => ⟨x i, hx i⟩, (valueIndependent_restrict _).2 h⟩

theorem le_trdeg_residueField
    (hw : (fun (P : Prop)
      (_ : IsAbhyankar k Ω w → ∀ K : IntermediateField k Ω, Algebra.EssFiniteType k K → P → True) => P)
      _ (fun h K hK hp => (fun _ => trivial) (h K hK hp)))
    (hA : IsAbhyankar k Ω w)
    {K : IntermediateField k Ω} (hK : Algebra.EssFiniteType k K) {m : ℕ} {W : Fin m → Ω}
    (hW : ∀ i, W i ∈ K) (h : IsResidueAlgIndependent k w W) : m ≤ residueTranscendenceDegree k (restrict w K) := by
  obtain ⟨-, hb, -⟩ := hA K hK hw
  exact le_csSup hb ⟨fun i => ⟨W i, hW i⟩, (residueIndependent_restrict _).2 h⟩

theorem trdeg_sup_of_transcendental {l : IntermediateField k Ω} {T : Ω} (h : Transcendental l T) :
    Algebra.trdeg k (l ⊔ k⟮T⟯ : IntermediateField k Ω) = Algebra.trdeg k l + 1 := by
  set E := (l ⊔ k⟮T⟯ : IntermediateField k Ω) with hE
  have hle : l ≤ E := le_sup_left
  have hT : T ∈ E := (le_sup_right : k⟮T⟯ ≤ E) (mem_adjoin_simple_self k T)
  let _ : Algebra l E := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower k l E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FaithfulSMul l E := (faithfulSMul_iff_algebraMap_injective l E).2 (algebraMap l E).injective
  let φ : E →ₐ[l] Ω := { E.val.toRingHom with commutes' := fun _ => rfl }
  have hφ : Function.Injective φ := Subtype.val_injective
  let T' : E := ⟨T, hT⟩
  have hsub : ∀ z ∈ E, z ∈ IntermediateField.adjoin l ({T} : Set Ω) := by
    intro z hz
    have : E ≤ (IntermediateField.adjoin l ({T} : Set Ω)).restrictScalars k := by
      refine sup_le (fun x hx => ?_) ?_
      · exact (IntermediateField.adjoin l ({T} : Set Ω)).algebraMap_mem ⟨x, hx⟩
      · rw [IntermediateField.adjoin_simple_le_iff]
        exact mem_adjoin_simple_self l T
    exact this hz
  have hmap : (Algebra.adjoin l (Set.range fun _ : PUnit.{u+1} => T')).map φ =
      Algebra.adjoin l ({T} : Set Ω) := by
    rw [AlgHom.map_adjoin, Set.range_const, Set.image_singleton]; rfl
  have hbasis : IsTranscendenceBasis l (fun _ : PUnit.{u+1} => T') := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨algebraicIndependent_unique_type_iff.2 fun ha => h (ha.algHom φ), ⟨fun e => ?_⟩⟩
    obtain ⟨r, hr, s, hs, hrs⟩ := IntermediateField.mem_adjoin_iff_div.1 (hsub e e.2)
    rw [← hmap] at hr hs
    obtain ⟨r', hr', rfl⟩ := Subalgebra.mem_map.mp hr
    obtain ⟨s', hs', rfl⟩ := Subalgebra.mem_map.mp hs
    by_cases hs0 : s' = 0
    · have : e = 0 := hφ (by rw [map_zero]; show (e : Ω) = 0; rw [hrs, hs0, map_zero, div_zero])
      rw [this]; exact isAlgebraic_zero
    refine ⟨C ⟨s', hs'⟩ * X - C ⟨r', hr'⟩, fun hp => hs0 ?_, ?_⟩
    · have := congrArg (fun q => q.coeff 1) hp
      have h1 := (by simpa [coeff_C] using this : (⟨s', hs'⟩ : Algebra.adjoin l (Set.range fun _ : PUnit.{u+1} => T')) = 0)
      exact congrArg Subtype.val h1
    · apply hφ
      have hs0' : φ s' ≠ 0 := fun h0 => hs0 (hφ (by rw [h0, map_zero]))
      have he : φ e = φ r' / φ s' := hrs
      simp only [map_sub, map_mul, aeval_X, aeval_C, map_zero]
      show φ s' * φ e - φ r' = 0
      rw [he, mul_div_cancel₀ _ hs0', sub_self]
  rw [← trdeg_add_eq k l (A := E), ← hbasis.cardinalMk_eq_trdeg]
  simp

end Desingularization.SemistableReduction.RegularModels.LocalUniformization
