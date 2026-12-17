import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.EquivariantFamilies.SecondChartRingHom
import Desingularization.SemistableReduction.EquivariantFamilies.CenterSubalgebraExtension
import Desingularization.SemistableReduction.StableCharts.HenselizationPointExtension
import Desingularization.SemistableReduction.StableCharts.LocalHenselizationClosure
import Desingularization.SemistableReduction.StableCharts.ChartSubring
open IntermediateField MvPolynomial
open scoped NNReal
universe u

namespace Desingularization.SemistableReduction.EquivariantActions.AdjoinTransport
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_le_one_of_norm_sub_lt_one {a b : Ω} (hb : ‖b‖ ≤ 1) (h : ‖a - b‖ < 1) : ‖a‖ ≤ 1 := by
  have e : a = (a - b) + b := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.le hb)

theorem norm_lt_one_of_norm_sub_lt_one {a b : Ω} (hb : ‖b‖ < 1) (h : ‖a - b‖ < 1) : ‖a‖ < 1 := by
  have e : a = (a - b) + b := by ring
  rw [e]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h hb)

theorem norm_eq_one_of_norm_sub_lt_one {a b : Ω} (hb : ‖b‖ = 1) (h : ‖a - b‖ < 1) : ‖a‖ = 1 := by
  have e : a = (a - b) + b := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hb]; exact h.ne), hb]
  exact max_eq_right h.le

section
variable {L : IntermediateField k Ω} (φ ϑ : L →ₐ[k] Ω) (H₀ : Finset L) (T : Subalgebra k Ω)

theorem adjoin_le_comap (hT : ∀ h ∈ H₀, φ h ∈ T) : Algebra.adjoin k (H₀ : Set L) ≤ T.comap φ :=
  Algebra.adjoin_le fun h hh => hT h hh

noncomputable def restrictAdjoin (hT : ∀ h ∈ H₀, φ h ∈ T) : Algebra.adjoin k (H₀ : Set L) →ₐ[k] T :=
  (φ.comp (Algebra.adjoin k (H₀ : Set L)).val).codRestrict T fun x => adjoin_le_comap φ H₀ T hT x.2

noncomputable def adjoinEquivMap : Algebra.adjoin k (H₀ : Set L) ≃ₐ[k] (Algebra.adjoin k (H₀ : Set L)).map ϑ :=
  Subalgebra.equivMapOfInjective _ ϑ ϑ.toRingHom.injective

theorem adjoinEquivMap_apply (x : Algebra.adjoin k (H₀ : Set L)) : ((adjoinEquivMap ϑ H₀ x : Ω)) = ϑ x := rfl

noncomputable def transportedPoint (hT : ∀ h ∈ H₀, φ h ∈ T) (Γ : T →ₐ[k] Ω) :
    (Algebra.adjoin k (H₀ : Set L)).map ϑ →ₐ[k] Ω :=
  (Γ.comp (restrictAdjoin φ H₀ T hT)).comp (adjoinEquivMap ϑ H₀).symm.toAlgHom

theorem transportedPoint_adjoinEquivMap (hT : ∀ h ∈ H₀, φ h ∈ T) (Γ : T →ₐ[k] Ω) (x : Algebra.adjoin k (H₀ : Set L)) :
    transportedPoint φ ϑ H₀ T hT Γ (adjoinEquivMap ϑ H₀ x) = Γ ⟨φ x, adjoin_le_comap φ H₀ T hT x.2⟩ := by
  show Γ (restrictAdjoin φ H₀ T hT ((adjoinEquivMap ϑ H₀).symm (adjoinEquivMap ϑ H₀ x))) = _
  rw [AlgEquiv.symm_apply_apply]
  rfl

theorem norm_transportedPoint_sub_lt_one (hT : ∀ h ∈ H₀, φ h ∈ T) (Γ : T →ₐ[k] Ω)
    (hΓ : ∀ (f : L) (hf : φ f ∈ T), ‖Γ ⟨φ f, hf⟩ - ϑ f‖ < 1) (b : (Algebra.adjoin k (H₀ : Set L)).map ϑ) :
    ‖transportedPoint φ ϑ H₀ T hT Γ b - b‖ < 1 := by
  obtain ⟨x, rfl⟩ := (adjoinEquivMap ϑ H₀).surjective b
  rw [transportedPoint_adjoinEquivMap, adjoinEquivMap_apply]
  exact hΓ _ _

end

section
variable {L : IntermediateField k Ω} (φ ϑ : L →ₐ[k] Ω) (H₀ : Finset L) (T : Subalgebra k Ω)

theorem adjoin_map_eq_adjoin_image : (Algebra.adjoin k (H₀ : Set L)).map ϑ = Algebra.adjoin k ((fun f => ϑ f) '' (H₀ : Set L)) :=
  AlgHom.map_adjoin ϑ _

theorem localRing_eq_centerSubalgebra_map {K : IntermediateField k Ω} (C' : MonomialChart (normValuation Ω) K)
    (hC' : (C'.R : Set Ω) = localizationSetAtCenter (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (H₀ : Set L)))) :
    C'.R = localizationAtCenterSubalgebra (normValuation Ω) ((Algebra.adjoin k (H₀ : Set L)).map ϑ) :=
  SetLike.coe_injective (by rw [hC', adjoin_map_eq_adjoin_image]; rfl)

theorem exists_algHom_localRing_near_of_near {K : IntermediateField k Ω} (C' : MonomialChart (normValuation Ω) K)
    (hC' : (C'.R : Set Ω) = localizationSetAtCenter (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (H₀ : Set L))))
    (hT : ∀ h ∈ H₀, φ h ∈ T) (Γ : T →ₐ[k] Ω)
    (hΓ : ∀ (f : L) (hf : φ f ∈ T), ‖Γ ⟨φ f, hf⟩ - ϑ f‖ < 1) :
    ∃ π₂ : C'.R →ₐ[k] Ω, (∀ f : C'.R, ‖π₂ f - f‖ < 1) ∧
      ∀ (f : L) (hf : φ f ∈ T) (hR : ϑ f ∈ C'.R), π₂ ⟨ϑ f, hR⟩ = Γ ⟨φ f, hf⟩ := by
  classical
  set B := (Algebra.adjoin k (H₀ : Set L)).map ϑ with hBdef
  have hRB : C'.R = localizationAtCenterSubalgebra (normValuation Ω) B := localRing_eq_centerSubalgebra_map ϑ H₀ C' hC'
  have hπ₁ : ∀ f : localizationAtCenterSubalgebra (normValuation Ω) B, ‖(localizationAtCenterSubalgebra (normValuation Ω) B).val f‖ ≤ 1 := fun f => by
    have hf : (f : Ω) ∈ C'.R := by rw [hRB]; exact f.2
    exact (PushedEmbedding.norm_le_one_and_mem_of_mem_localRing C' hf).1
  obtain ⟨φ', hφ'e, hφ'n⟩ := MapsIntoGaussBall.exists_extension_centerSubalgebra_near ((localizationAtCenterSubalgebra (normValuation Ω) B).val) hπ₁ (transportedPoint φ ϑ H₀ T hT Γ)
    (fun f => norm_transportedPoint_sub_lt_one φ ϑ H₀ T hT Γ hΓ f)
  refine ⟨φ'.comp (Subalgebra.equivOfEq _ _ hRB).toAlgHom, fun f => ?_, fun f hf hR => ?_⟩
  · exact hφ'n ⟨f, hRB ▸ f.2⟩
  · have hc : ϑ f ∈ localizationAtCenterSubalgebra (normValuation Ω) B := hRB ▸ hR
    obtain ⟨g, h, hh, hq⟩ := MapsIntoGaussBall.exists_eq_div_of_mem_centerSubalgebra hc
    obtain ⟨x, rfl⟩ := (adjoinEquivMap ϑ H₀).surjective g
    obtain ⟨y, rfl⟩ := (adjoinEquivMap ϑ H₀).surjective h
    rw [adjoinEquivMap_apply] at hh
    rw [adjoinEquivMap_apply, adjoinEquivMap_apply] at hq
    have hy0 : ϑ (y : L) ≠ 0 := MapsIntoGaussBall.ne_zero_of_norm_eq_one hh
    have hfy : f * y = x := by
      apply ϑ.toRingHom.injective
      show ϑ (f * y) = ϑ x
      rw [map_mul, hq, div_mul_cancel₀ _ hy0]
    have hΓy : ‖Γ ⟨φ y, adjoin_le_comap φ H₀ T hT y.2⟩‖ = 1 := norm_eq_one_of_norm_sub_lt_one hh (hΓ _ _)
    have hΓy0 : Γ ⟨φ y, adjoin_le_comap φ H₀ T hT y.2⟩ ≠ 0 := MapsIntoGaussBall.ne_zero_of_norm_eq_one hΓy
    have e1 : Γ ⟨φ f, hf⟩ * Γ ⟨φ y, adjoin_le_comap φ H₀ T hT y.2⟩ = Γ ⟨φ x, adjoin_le_comap φ H₀ T hT x.2⟩ := by
      rw [← map_mul]
      congr 1
      apply Subtype.ext
      show φ f * φ y = φ x
      rw [← map_mul, hfy]
    have e2 : φ' ⟨ϑ f, hc⟩ * Γ ⟨φ y, adjoin_le_comap φ H₀ T hT y.2⟩ = Γ ⟨φ x, adjoin_le_comap φ H₀ T hT x.2⟩ := by
      rw [← transportedPoint_adjoinEquivMap φ ϑ H₀ T hT Γ y, ← transportedPoint_adjoinEquivMap φ ϑ H₀ T hT Γ x, ← hφ'e, ← hφ'e, ← map_mul]
      congr 1
      apply Subtype.ext
      show ϑ f * ϑ y = ϑ x
      rw [hq, div_mul_cancel₀ _ hy0]
    show φ' ⟨ϑ f, _⟩ = _
    exact mul_right_cancel₀ hΓy0 (e2.trans e1.symm)

end
end Desingularization.SemistableReduction.EquivariantActions.AdjoinTransport

namespace Desingularization.SemistableReduction.EquivariantActions.MapsOntoGaussBall
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.EquivariantActions.AdjoinTransport

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem exists_inUnitBall_algHom_eq_of_norm_sub_lt [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k] (hB : LargeField k Ω)
    {L : IntermediateField k Ω} (φ ϑ : L →ₐ[k] Ω) (C' : MonomialChart (normValuation Ω) ϑ.fieldRange) (S : Subalgebra k Ω)
    (hS : (S : Set Ω) = localHenselization (normValuation Ω) C'.R) (H₀ : Finset L)
    (hC' : (C'.R : Set Ω) = localizationSetAtCenter (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (H₀ : Set L))))
    (T : Subalgebra k Ω) (hT : ∀ h ∈ H₀, φ h ∈ T) (Γ : T →ₐ[k] Ω) (hΓ1 : ∀ t, ‖Γ t‖ ≤ 1)
    (hΓ : ∀ (f : L) (hf : φ f ∈ T), ‖Γ ⟨φ f, hf⟩ - ϑ f‖ < 1)
    (hx : ∀ i, ∃ (f : L) (hf : φ f ∈ T), ϑ f = C'.x i ∧ ‖Γ ⟨φ f, hf⟩ - ϑ f‖ < ‖ϑ f‖) :
    ∃ π : S →ₐ[k] Ω, InUnitBall (normValuation Ω) S C'.x π ∧ IsCentredPoint S ![] π ∧
      ∀ (f : L) (hf : φ f ∈ T) (z : S), (z : Ω) = ϑ f → ϑ f ∈ C'.R → π z = Γ ⟨φ f, hf⟩ := by
  classical
  obtain ⟨π₂, hπ₂n, hπ₂v⟩ := exists_algHom_localRing_near_of_near φ ϑ H₀ T C' hC' hT Γ hΓ
  have hle : C'.R ≤ S := fun f hf => by
    have : f ∈ (S : Set Ω) := by rw [hS]; exact PushedEmbedding.mem_localHenselization_of_mem_localRing C' hf
    exact this
  have hLH := pointsExtendToHenselization (k := k) (Ω := Ω) (TowerExtensions.ChartSubring.normValuation_algebraMap_eq_one hB) ϑ.fieldRange C' S hle hS
  have hpt2 : IsCentredPoint C'.R ![] π₂ :=
    ⟨fun f => ⟨norm_le_one_of_norm_sub_lt_one (PushedEmbedding.norm_le_one_and_mem_of_mem_localRing C' f.2).1 (hπ₂n f), fun h => norm_lt_one_of_norm_sub_lt_one h (hπ₂n f)⟩,
      fun i => Fin.elim0 i⟩
  obtain ⟨π', ⟨hπ'pt, hπ'e⟩, -⟩ := hLH.1 π₂ hpt2
  have hS1 : ∀ z : S, ‖(z : Ω)‖ ≤ 1 := fun z => by
    obtain ⟨F, z₀, hz, -, -⟩ := hLH.2.2 z
    exact norm_le_one_of_norm_sub_lt_one (PushedEmbedding.norm_le_one_and_mem_of_mem_localRing C' z₀.2).1 hz
  have hSpt : IsCentredPoint S ![] S.val := ⟨fun f => ⟨hS1 f, id⟩, fun i => Fin.elim0 i⟩
  have hR' : ∀ f : C'.R, π' ⟨f, hle f.2⟩ = π₂ f := fun f => by rw [← hπ'e]; rfl
  have hcl : ∀ f : S, ‖π' f - f‖ < 1 := fun f => by
    have h := hLH.2.1 π' hπ'pt S.val hSpt (fun g => by
      show ‖(g : Ω) - π' ⟨g, hle g.2⟩‖ < 1
      rw [hR', norm_sub_rev]; exact hπ₂n g) f
    rw [norm_sub_rev]; exact h
  have hlast : ∀ (f : L) (hf : φ f ∈ T) (z : S), (z : Ω) = ϑ f → ϑ f ∈ C'.R → π' z = Γ ⟨φ f, hf⟩ := by
    intro f hf z hz hR
    have e : z = ⟨ϑ f, hle hR⟩ := Subtype.ext hz
    rw [e, ← hπ₂v f hf hR, ← hR' ⟨ϑ f, hR⟩]
  have key : ∀ a b : Ω, ‖a‖ < ‖b‖ → normValuation Ω a < normValuation Ω b := fun a b h => by
    show NormedField.valuation a < NormedField.valuation b
    rw [NormedField.valuation_apply, NormedField.valuation_apply]
    exact_mod_cast h
  refine ⟨π', ⟨fun f => ?_, fun i f hf => ?_⟩, hπ'pt, hlast⟩
  · have := key (π' f - f) 1 (by rw [norm_one]; exact hcl f)
    rwa [map_one] at this
  · obtain ⟨g, hg, hgx, hgn⟩ := hx i
    have hR : ϑ g ∈ C'.R := hgx ▸ (C'.x_mem i).1
    rw [hlast g hg f (hf.trans hgx.symm) hR, hf, ← hgx]
    exact key _ _ hgn

end Desingularization.SemistableReduction.EquivariantActions.MapsOntoGaussBall
