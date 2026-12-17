import Foliation.AllRanks.Local.TowerCharts.AutomorphismActionOnCoordinates

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Statement.RationalCharts Curves.Local.Derivations IsLocalRing

section Chart

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {n ρ : ℕ} {C : RationalChart D}

theorem exists_polynomial_K_map_eq_P (hB : C.CoordinateCondition) (p : Fin C.c) (ha : C.center p ≠ 0) :
    ∃ Q : Polynomial D.K, Q ≠ 0 ∧ Q.map (algebraMap D.K E) = (C.centerPoly p).map (algebraMap _ E) := by
  obtain ⟨-, -, hrest⟩ := hB p
  rcases hrest with h | h
  · exact absurd h ha
  obtain ⟨-, he, -, hirr, -⟩ := h
  have hle : ∀ x ∈ Algebra.adjoin k (Set.range (C.centerParam p)), x ∈ D.K := by
    intro x hx
    refine Algebra.adjoin_le (S := D.K.toSubalgebra) ?_ hx
    rintro _ ⟨i, rfl⟩; exact he i
  let φ : ↥(Algebra.adjoin k (Set.range (C.centerParam p))) →+* D.K :=
    { toFun := fun x => ⟨x, hle x x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  refine ⟨(C.centerPoly p).map φ, ?_, ?_⟩
  · intro h0
    have hinj : Function.Injective φ := fun x y h => Subtype.ext (congrArg (fun z : D.K => (z : E)) h)
    exact hirr.ne_zero ((Polynomial.map_eq_zero_iff hinj).1 h0)
  · rw [Polynomial.map_map]; rfl

theorem rootSet_finite (hB : C.CoordinateCondition) : C.rootSet.Finite := by
  classical
  have : C.rootSet ⊆ ⋃ p : Fin C.c, {z | z ∈ ((C.centerPoly p).map (algebraMap _ E)).roots} := by
    rintro z ⟨p, -, hz⟩; exact Set.mem_iUnion.2 ⟨p, hz⟩
  refine Set.Finite.subset (Set.finite_iUnion (fun p => ?_)) this
  exact (((C.centerPoly p).map (algebraMap _ E)).roots.toFinset.finite_toSet).subset (fun z hz => by simpa using hz)

theorem rootsOfUnity_chartRootOrder_finite (hA : C.MonomialCondition) : {z : E | z ^ C.chartRootOrder = 1}.Finite := by
  classical
  refine ((Polynomial.nthRoots C.chartRootOrder (1 : E)).toFinset.finite_toSet).subset (fun z hz => ?_)
  simp only [Multiset.mem_toFinset, Finset.mem_coe]
  exact (Polynomial.mem_nthRoots (chartRootOrder_pos hA)).2 hz

theorem ktil_generators_finite (hA : C.MonomialCondition) (hB : C.CoordinateCondition) :
    ({z : E | z ^ C.chartRootOrder = 1} ∪ Set.range (fun i => ((C.monomialParam i : C.R) : E)) ∪ Set.range D.n ∪ C.rootSet).Finite :=
  (((rootsOfUnity_chartRootOrder_finite hA).union (Set.finite_range _)).union (Set.finite_range _)).union (rootSet_finite hB)

theorem ktil_finiteDimensional (hV : D.IsValidWithoutGoodOrDensity n ρ) (hA : C.MonomialCondition) (hB : C.CoordinateCondition) :
    FiniteDimensional D.K C.chartGaloisExtension := by
  have := (ktil_generators_finite hA hB).to_subtype
  have := hV.isAlgebraic
  exact IntermediateField.finiteDimensional_adjoin (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)

theorem algHom_mem_rootSet (hB : C.CoordinateCondition) (σ : E →ₐ[D.K] E) {z : E} (hz : z ∈ C.rootSet) : σ z ∈ C.rootSet := by
  obtain ⟨p, ha, hz⟩ := hz
  obtain ⟨Q, hQ, hQe⟩ := exists_polynomial_K_map_eq_P hB p ha
  refine ⟨p, ha, ?_⟩
  rw [← hQe] at hz ⊢
  have hQ' : Q.map (algebraMap D.K E) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap D.K E).injective).2 hQ
  rw [Polynomial.mem_roots hQ'] at hz ⊢
  rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at hz ⊢
  rw [Polynomial.aeval_algHom_apply, hz, map_zero]

theorem ktil_normal (hV : D.IsValidWithoutGoodOrDensity n ρ) (hA : C.MonomialCondition) (hB : C.CoordinateCondition) (hS4 : C.ContainsRootsOfUnity) :
    Normal D.K C.chartGaloisExtension := by
  have := hV.isAlgClosed
  have := hV.isAlgebraic
  have : IsAlgClosure D.K E := ⟨hV.isAlgClosed, hV.isAlgebraic⟩
  rw [IntermediateField.normal_iff_forall_map_le]
  intro σ
  rw [RationalChart.chartGaloisExtension, IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
  have hmu : ∀ ζ : E, ζ ^ C.chartRootOrder = 1 → ζ ∈ C.chartGaloisExtension := fun ζ h =>
    IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inl h)))
  have hxp : ∀ i, C.xPrimeE i ∈ C.chartGaloisExtension := fun i =>
    IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
  have hn : ∀ i, D.n i ∈ C.chartGaloisExtension := fun i =>
    IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr ⟨i, rfl⟩))
  rintro _ ⟨z, hz, rfl⟩
  rcases hz with ((hz | ⟨i, rfl⟩) | ⟨i, rfl⟩) | hz
  · apply hmu; rw [← map_pow, show z ^ C.chartRootOrder = 1 from hz, map_one]
  · obtain ⟨ζ, hζ, e⟩ := algHom_xPrimeE_eq_root_mul σ hA i
    show σ (C.xPrimeE i) ∈ C.chartGaloisExtension
    rw [e]; exact C.chartGaloisExtension.mul_mem (hmu ζ hζ) (hxp i)
  · obtain ⟨ζ, hζ, e⟩ := algHom_n_eq_root_mul σ hV hS4 (C := C) i
    rw [e]; exact C.chartGaloisExtension.mul_mem (hmu ζ hζ) (hn i)
  · exact IntermediateField.subset_adjoin _ _ (Or.inr (algHom_mem_rootSet hB σ hz))

theorem ktil_isGalois (hV : D.IsValidWithoutGoodOrDensity n ρ) (hA : C.MonomialCondition) (hB : C.CoordinateCondition) (hS4 : C.ContainsRootsOfUnity) [CharZero k] :
    IsGalois D.K C.chartGaloisExtension := by
  have := ktil_finiteDimensional hV hA hB
  have hN := ktil_normal hV hA hB hS4
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have : CharZero D.K := charZero_of_injective_algebraMap (algebraMap k D.K).injective
  rw [isGalois_iff]
  exact ⟨inferInstance, hN⟩

end Chart

section Frac

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {n ρ : ℕ} {C : RationalChart D}

theorem mem_subfieldClosure_R_iff_div {z : E} :
    z ∈ Subfield.closure (C.R : Set E) ↔ ∃ a ∈ C.R, ∃ b ∈ C.R, b ≠ 0 ∧ z = a / b := by
  rw [Subfield.mem_closure_iff]
  have hcl : (Subring.closure (C.R : Set E) : Set E) = C.R := by
    rw [show (C.R : Set E) = (C.R.toSubring : Set E) from rfl, Subring.closure_eq]
  constructor
  · rintro ⟨y, hy, w, hw, rfl⟩
    have hy' : y ∈ C.R := by rw [← SetLike.mem_coe, ← hcl]; exact hy
    have hw' : w ∈ C.R := by rw [← SetLike.mem_coe, ← hcl]; exact hw
    by_cases h0 : w = 0
    · exact ⟨0, C.R.zero_mem, 1, C.R.one_mem, one_ne_zero, by simp [h0]⟩
    · exact ⟨y, hy', w, hw', h0, rfl⟩
  · rintro ⟨a, ha, b, hb, -, rfl⟩
    refine ⟨a, ?_, b, ?_, rfl⟩ <;> rw [← SetLike.mem_coe, hcl] <;> assumption

theorem exists_div_R_of_mem_chartGaloisExtension (hV : D.IsValidWithoutGoodOrDensity n ρ) (hCh : C.IsChart) (hA : C.MonomialCondition) (hB : C.CoordinateCondition)
    (hS4 : C.ContainsRootsOfUnity) : ∀ z ∈ C.chartGaloisExtension, ∃ a ∈ C.R, ∃ b ∈ C.R, b ≠ 0 ∧ z = a / b := by
  have hAR : ∀ x ∈ D.A, x ∈ C.R := fun x hx => hCh.A_subset_R ⟨x, hx⟩
  have hsub : ∀ x ∈ C.R, x ∈ Subfield.closure (C.R : Set E) := fun x hx => Subfield.subset_closure hx
  let F : IntermediateField D.K E := (Subfield.closure (C.R : Set E)).toIntermediateField (fun x => by
    obtain ⟨a, ha, b, hb, -, e⟩ := hV.K_eq_fractions (x : E) x.2
    show (x : E) ∈ _
    rw [e]; exact Subfield.div_mem _ (hsub a (hAR a ha)) (hsub b (hAR b hb)))
  have hle : C.chartGaloisExtension ≤ F := by
    rw [RationalChart.chartGaloisExtension, IntermediateField.adjoin_le_iff]
    rintro z (((hz | ⟨i, rfl⟩) | ⟨i, rfl⟩) | hz)
    · obtain ⟨ζ, hζκ, hprim⟩ := hS4.2
      have : NeZero C.chartRootOrder := ⟨(chartRootOrder_pos hA).ne'⟩
      obtain ⟨i, -, rfl⟩ := hprim.eq_pow_of_pow_eq_one (show z ^ C.chartRootOrder = 1 from hz)
      exact hsub _ (hCh.isHenselizationAtOrigin.1 _ (pow_mem hζκ i))
    · exact hsub _ (C.monomialParam i).2
    · exact hsub _ (hCh.n_mem i)
    · obtain ⟨p, ha, hz⟩ := hz
      obtain ⟨-, -, hrest⟩ := hB p
      rcases hrest with h | h
      · exact absurd h ha
      obtain ⟨N, hN⟩ := h.2.2.2.2.2.1 z hz
      have hne : (∏ j, ((C.monomialParam j : C.R) : E)) ^ N ≠ 0 :=
        pow_ne_zero _ (Finset.prod_ne_zero_iff.2 (fun j _ => xPrimeE_ne_zero hA j))
      have hmem : (∏ j, ((C.monomialParam j : C.R) : E)) ^ N ∈ C.R :=
        C.R.pow_mem (C.R.prod_mem (fun j _ => (C.monomialParam j).2)) N
      have : z = ((∏ j, ((C.monomialParam j : C.R) : E)) ^ N * z) / (∏ j, ((C.monomialParam j : C.R) : E)) ^ N := by
        field_simp
      show z ∈ Subfield.closure (C.R : Set E)
      rw [this]; exact Subfield.div_mem _ (hsub _ hN) (hsub _ hmem)
  intro z hz
  exact mem_subfieldClosure_R_iff_div.1 (hle hz)

end Frac

end Foliation.AllRanks.Local.TowerCharts
