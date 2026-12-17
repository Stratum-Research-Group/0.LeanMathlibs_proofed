import Foliation.AllRanks.Local.Slicing.EnlargementLocalIndEtale

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Curves.LocalToGlobal Slicing Algebra

section Enl

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E}

def subalgebraAsSubmodule (N : Subalgebra k E) : Submodule N E where
  carrier := N
  add_mem' := N.add_mem
  zero_mem' := N.zero_mem
  smul_mem' := fun c _ hz => N.mul_mem c.2 hz

theorem mem_subalgebraAsSubmodule {N : Subalgebra k E} {z : E} : z ∈ subalgebraAsSubmodule N ↔ z ∈ N := Iff.rfl

theorem essentiallyEtale_refl_of_isLocalRing (P : Type u) [CommRing P] [IsLocalRing P] : EssentiallyEtale P P :=
  ⟨P, inferInstance, inferInstance, inferInstance, maximalIdeal P, inferInstance,
    ⟨(IsLocalization.atUnits P (maximalIdeal P).primeCompl (S := Localization.AtPrime (maximalIdeal P))
      (fun x hx => notMem_maximalIdeal.mp hx)).symm⟩⟩

variable (C : RationalChart D) (κ₂ : IntermediateField k E) (R₂ : Subalgebra k E) (hR : C.R ≤ R₂) (eps₂ : R₂ →ₐ[k] Ω)

theorem enlarge_isLocalIndEtaleOver_and_derivation_mem (hac : IsAlgClosed E) (hrat : C.IsOfRationalType) (hE : IsFiniteResidueEnlargement C (enlargeResidueField C κ₂ R₂ hR eps₂))
    (hrat₂ : (enlargeResidueField C κ₂ R₂ hR eps₂).IsOfRationalType) :
    IsLocalIndEtaleOver C.R R₂ ∧
      ∀ Dr : Derivation k E E, (∀ j, Dr (C.transcendenceBasis j) ∈ R₂) → (∀ v, Dr ((C.vars v : C.R) : E) ∈ R₂) →
        ∀ z ∈ R₂, Dr z ∈ R₂ := by
  obtain ⟨κ₃, R₃, hR₃, eps₃, heq, ⟨hκ, hfin⟩, hext⟩ := hE
  have hκ₃ : κ₃ = κ₂ := congrArg RationalChart.κ heq.symm
  subst hκ₃
  have hens := hrat.1.isHenselizationAtOrigin
  have hens₂ := hrat₂.1.isHenselizationAtOrigin
  refine ⟨localIndEtale_of_chartEnlargement hac hκ hfin hR (fun v => vars_enlarge C κ₃ R₂ hR eps₂ v) hens hens₂, ?_⟩
  intro Dr htt hvars z hz
  haveI : IsLocalRing R₂ := isLocalRing_of_isHenselizationAtOrigin hens₂
  obtain ⟨V, hR₂V, hR₂dom, htriv⟩ := Foliation.Curves.LocalToGlobal.exists_valuationSubring_dominating R₂
  have hEq := eq_hensLocalPolyAtOrigin hens₂ V hac hR₂V hR₂dom htriv
  obtain ⟨h0, hF0⟩ := hrat₂.1.κ_fin
  have h1 : IntermediateField.adjoin k (Set.range C.transcendenceBasis) ≤ κ₃ := h0
  have hF1 : FiniteDimensional (IntermediateField.adjoin k (Set.range C.transcendenceBasis)) (IntermediateField.extendScalars h1) :=
    hF0
  have hKalg : ∀ c ∈ κ₃, IsIntegral (IntermediateField.adjoin k (Set.range C.transcendenceBasis)) c := by
    intro c hc
    haveI := hF1
    have := IsIntegral.of_finite (IntermediateField.adjoin k (Set.range C.transcendenceBasis))
      (⟨c, hc⟩ : IntermediateField.extendScalars h1)
    exact this.map (IsScalarTower.toAlgHom (IntermediateField.adjoin k (Set.range C.transcendenceBasis))
      (IntermediateField.extendScalars h1) E)
  have key := chartDerivationCriterion_hensLocalPolyAtOrigin (V := V) (hac := hac) (htriv := htriv) (hK1 := valuation_eq_one_on_coeffField_of_isHenselizationAtOrigin hens₂ V hR₂V hR₂dom)
    (hx := valuation_var_lt_one_of_isHenselizationAtOrigin hens₂ V hR₂V hR₂dom) (hind := algebraicIndependent_vars_of_isHenselizationAtOrigin hens₂) C.transcendenceBasis h1 hKalg
    (subalgebraAsSubmodule (hensLocalPolyAtOrigin V hac htriv (valuation_eq_one_on_coeffField_of_isHenselizationAtOrigin hens₂ V hR₂V hR₂dom) (valuation_var_lt_one_of_isHenselizationAtOrigin hens₂ V hR₂V hR₂dom) (algebraicIndependent_vars_of_isHenselizationAtOrigin hens₂))) Dr
    (fun j => by rw [mem_subalgebraAsSubmodule, ← hEq]; exact htt j)
    (fun v => by rw [mem_subalgebraAsSubmodule, ← hEq]; rw [vars_enlarge C κ₃ R₂ hR eps₂ v]; exact hvars v)
  have hz' : z ∈ hensLocalPolyAtOrigin V hac htriv (valuation_eq_one_on_coeffField_of_isHenselizationAtOrigin hens₂ V hR₂V hR₂dom) (valuation_var_lt_one_of_isHenselizationAtOrigin hens₂ V hR₂V hR₂dom) (algebraicIndependent_vars_of_isHenselizationAtOrigin hens₂) := by
    rw [← hEq]; exact hz
  have := key z hz'
  rw [mem_subalgebraAsSubmodule, ← hEq] at this
  exact this

theorem isUnitIn_iff_of_isLocalIndEtaleOver {R R₂ : Subalgebra k E} (hR : R ≤ R₂) (hind : IsLocalIndEtaleOver R R₂) {z : E} (hz : z ∈ R) :
    IsUnitIn R₂ z ↔ IsUnitIn R z := by
  refine ⟨fun h => ?_, fun h => isUnitIn_mono hR h⟩
  obtain ⟨h', hie⟩ := hind
  letI := (Subalgebra.inclusion h').toRingHom.toAlgebra
  have hloc : IsLocalHom (algebraMap R R₂) := hie.1
  have hu : IsUnit (algebraMap R R₂ ⟨z, hz⟩) := (isUnitIn_iff_isUnit (hR hz)).1 h
  exact (isUnitIn_iff_isUnit hz).2 (hloc.map_nonunit _ hu)

theorem div_mem_of_isLocalIndEtaleOver {R R₂ : Subalgebra k E} [IsLocalRing R] [IsLocalRing R₂] (hind : IsLocalIndEtaleOver R R₂)
    {a b : E} (ha : a ∈ R) (hb : b ∈ R) (hb0 : b ≠ 0) (hab : a / b ∈ R₂) : a / b ∈ R := by
  obtain ⟨h', hie⟩ := hind
  letI := (Subalgebra.inclusion h').toRingHom.toAlgebra
  haveI : IsLocalHom (algebraMap R R₂) := hie.1
  haveI hff : Module.FaithfullyFlat R R₂ := faithfullyFlatLocalIndEtaleOverEssentiallyEtale R R R₂ (essentiallyEtale_refl_of_isLocalRing R) hie hie.1
  let aR : R := ⟨a, ha⟩
  let bR : R := ⟨b, hb⟩
  have h1 : algebraMap R R₂ aR ∈ (Ideal.span {bR}).map (algebraMap R R₂) := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton']
    refine ⟨⟨a / b, hab⟩, Subtype.ext ?_⟩
    show a / b * b = a
    field_simp
  have h2 : aR ∈ ((Ideal.span {bR}).map (algebraMap R R₂)).comap (algebraMap R R₂) := h1
  rw [Ideal.comap_map_eq_self_of_faithfullyFlat, Ideal.mem_span_singleton'] at h2
  obtain ⟨r, hr⟩ := h2
  have hr' : (r : E) * b = a := congrArg Subtype.val hr
  have : a / b = r := by rw [← hr']; field_simp
  rw [this]; exact r.2

theorem o1_enlarge {C : RationalChart D} {κ₂ : IntermediateField k E} {R₂ : Subalgebra k E} {hR : C.R ≤ R₂}
    {eps₂ : R₂ →ₐ[k] Ω} [IsLocalRing C.R] [IsLocalRing R₂] (hind : IsLocalIndEtaleOver C.R R₂)
    (hAf : ∀ x ∈ D.K, ∃ a ∈ D.A, ∃ b ∈ D.A, b ≠ 0 ∧ x = a / b) (hAR : ∀ a : D.A, (a : E) ∈ C.R) :
    chartIntersectBase (enlargeResidueField C κ₂ R₂ hR eps₂) = chartIntersectBase C := by
  apply le_antisymm
  · rintro z ⟨hz2, hzK⟩
    refine ⟨?_, hzK⟩
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hAf z hzK
    exact div_mem_of_isLocalIndEtaleOver hind (hAR ⟨a, ha⟩) (hAR ⟨b, hb⟩) hb0 hz2
  · rintro z ⟨hz, hzK⟩
    exact ⟨hR hz, hzK⟩

end Enl

end Foliation.AllRanks.Local.Slicing
