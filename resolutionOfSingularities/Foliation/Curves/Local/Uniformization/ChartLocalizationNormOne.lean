import Foliation.Curves.Local.Uniformization.ChartRingHenselization
import Foliation.Curves.Local.Derivations.RelativeAlgebraicClosure

universe u

namespace Foliation.Curves.Local.Uniformization

open Derivations Uniformization

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

noncomputable def paramField (F : MonomialFrame K) : IntermediateField k Ω := IntermediateField.adjoin k (Set.range F.residueCoord)

theorem paramField_le_kap {c : TowerChart F T} (hc : c.IsTowerChart) : paramField F ≤ c.residueField :=
  IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨j, rfl⟩
    rw [hc.isBaseChart.residueField_fg.choose_spec]
    exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨j, rfl⟩))

theorem mem_chartLocalRing_of_mem_paramField (hF : F.IsMonomialFrame) (c : TowerChart F T) {x : Ω} (hx : x ∈ paramField F) : x ∈ chartLocalRing c := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  have hsub : Algebra.adjoin k (Set.range F.residueCoord) ≤ chartPolyRing c :=
    Algebra.adjoin_mono (fun y hy => Or.inl (Or.inl hy))
  by_cases hs0 : s = 0
  · rw [hs0, div_zero]; exact (chartLocalRing c).zero_mem
  rw [Algebra.adjoin_range_eq_range_aeval] at hs
  obtain ⟨P, rfl⟩ := hs
  have hP : P ≠ 0 := by rintro rfl; exact hs0 (map_zero _)
  refine ⟨r, hsub hr, _, hsub ?_, hF.residueCoord_algIndep P hP, rfl⟩
  rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩

noncomputable def chartResidueField {c : TowerChart F T} (hc : c.IsTowerChart) : IntermediateField (paramField F) Ω :=
  IntermediateField.extendScalars (paramField_le_kap hc)

theorem isIntegral_paramField_of_mem_kap {c : TowerChart F T} (hc : c.IsTowerChart) {x : Ω} (hx : x ∈ c.residueField) :
    IsIntegral (paramField F) x := by
  have := hc.isBaseChart.residueField_le hx
  rwa [residueCoordAlgClosure, mem_relAlgClosure_iff] at this

theorem exists_finset_chartResidueField_eq_adjoin {c : TowerChart F T} (hc : c.IsTowerChart) :
    ∃ S : Finset Ω, chartResidueField hc = IntermediateField.adjoin (paramField F) (S : Set Ω) ∧
      ∀ x ∈ S, x ∈ c.residueField := by
  obtain ⟨S, hS⟩ := hc.isBaseChart.residueField_fg
  refine ⟨S, ?_, fun x hx => by rw [hS]; exact IntermediateField.subset_adjoin _ _ (Or.inr hx)⟩
  apply IntermediateField.restrictScalars_injective (K := k)
  rw [chartResidueField, IntermediateField.extendScalars_restrictScalars, IntermediateField.restrictScalars_adjoin,
    hS, paramField]
  apply le_antisymm
  · refine IntermediateField.adjoin_le_iff.2 ?_
    rintro x (hx | hx)
    · exact IntermediateField.subset_adjoin _ _ (Or.inl (IntermediateField.subset_adjoin _ _ hx))
    · exact IntermediateField.subset_adjoin _ _ (Or.inr hx)
  · refine IntermediateField.adjoin_le_iff.2 ?_
    rintro x (hx | hx)
    · exact (IntermediateField.adjoin_le_iff.2 fun y hy =>
        IntermediateField.subset_adjoin _ _ (Or.inl hy)) hx
    · exact IntermediateField.subset_adjoin _ _ (Or.inr hx)

theorem finiteDimensional_chartResidueField {c : TowerChart F T} (hc : c.IsTowerChart) : FiniteDimensional (paramField F) (chartResidueField hc) := by
  obtain ⟨S, hS, hSk⟩ := exists_finset_chartResidueField_eq_adjoin hc
  rw [hS]
  exact IntermediateField.finiteDimensional_adjoin fun x hx => isIntegral_paramField_of_mem_kap hc (hSk x hx)

section Ess

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem chartPolyRing_le_chartResiduePolyRing {c : TowerChart F T} (hc : c.IsTowerChart) : chartPolyRing c ≤ chartResiduePolyRing c := by
  refine Algebra.adjoin_le ?_
  rintro x ((⟨j, rfl⟩ | hx) | hx)
  · exact Algebra.subset_adjoin (Or.inl (Or.inl (paramField_le_kap hc (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩))))
  · exact Algebra.subset_adjoin (Or.inl (Or.inr hx))
  · exact Algebra.subset_adjoin (Or.inr hx)

theorem mem_localizationAtContraction_of_mem (S : Subalgebra k Ω) {x : Ω} (hx : x ∈ S) : x ∈ localizationAtContraction S :=
  ⟨x, hx, 1, S.one_mem, norm_one, by rw [div_one]⟩

theorem chartLocalRing_le_localizationAtContraction {c : TowerChart F T} (hc : c.IsTowerChart) : chartLocalRing c ≤ localizationAtContraction (chartResiduePolyRing c) := by
  rintro _ ⟨a, ha, s, hs, hs1, rfl⟩
  exact ⟨a, chartPolyRing_le_chartResiduePolyRing hc ha, s, chartPolyRing_le_chartResiduePolyRing hc hs, hs1, rfl⟩

theorem isDominatedLocalSubring_localizationAtContraction {S : Subalgebra k Ω} (hS : ∀ s ∈ S, ‖s‖ ≤ 1) : IsDominatedLocalSubring (localizationAtContraction S) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, ha, s, hs, hs1, rfl⟩
    rw [norm_div, hs1, div_one]; exact hS a ha
  · rintro _ ⟨a, ha, s, hs, hs1, rfl⟩ h1
    rw [norm_div, hs1, div_one] at h1
    exact ⟨s, hs, a, ha, h1, by rw [inv_div]⟩

theorem isUnit_of_norm_eq_one_localizationAtContraction {S : Subalgebra k Ω} (hS : ∀ s ∈ S, ‖s‖ ≤ 1) (x : localizationAtContraction S)
    (hx : ‖(x : Ω)‖ = 1) : IsUnit x := by
  have hx0 : (x : Ω) ≠ 0 := fun h => by rw [h, norm_zero] at hx; exact zero_ne_one hx
  refine isUnit_iff_exists_inv.2 ⟨⟨(x : Ω)⁻¹, (isDominatedLocalSubring_localizationAtContraction hS).2 _ x.2 hx⟩, Subtype.ext ?_⟩
  exact mul_inv_cancel₀ hx0

theorem norm_eq_one_of_isUnit_localizationAtContraction {S : Subalgebra k Ω} (hS : ∀ s ∈ S, ‖s‖ ≤ 1) (x : localizationAtContraction S)
    (hx : IsUnit x) : ‖(x : Ω)‖ = 1 := by
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.1 hx
  have h1 : ‖(x : Ω)‖ * ‖(v : Ω)‖ = 1 := by
    rw [← norm_mul]; exact (congrArg (fun z : localizationAtContraction S => ‖(z : Ω)‖) hv).trans norm_one
  have hx1 := (isDominatedLocalSubring_localizationAtContraction hS).1 _ x.2
  have hv1 := (isDominatedLocalSubring_localizationAtContraction hS).1 _ v.2
  nlinarith [norm_nonneg (x : Ω), norm_nonneg (v : Ω)]

end Ess

end Foliation.Curves.Local.Uniformization
