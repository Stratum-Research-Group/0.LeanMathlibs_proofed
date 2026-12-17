import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.ClosureIdealResidue
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.RestrictedFrameBoundaryImage
import Desingularization.SemistableReduction.LevelModels.StableIdeals.ConstantsAndJacobianCut.ConstantsLogCoordinates
import Desingularization.SemistableReduction.SncBlowups.StableSncModelDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.LevelSubrings.FieldSubalgebra
open Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem residueMap_algebraMap {ξ : Subalgebra vk.integer K} (hk : ContainsConstants ξ) (ρ : ξ →ₐ[vk.integer] K') (c : k) :
    ρ ⟨algebraMap k K c, hk c⟩ = algebraMap k K' c := by
  have hint : ∀ c : k, vk c ≤ 1 → ρ ⟨algebraMap k K c, hk c⟩ = algebraMap k K' c := fun c hc =>
    ρ.commutes (⟨c, hc⟩ : vk.integer)
  by_cases hc : vk c ≤ 1
  · exact hint c hc
  · have hc0 : c ≠ 0 := by rintro rfl; simp at hc
    have hci : vk c⁻¹ ≤ 1 := by
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ (not_le.1 hc).le
    have h1 : ρ ⟨algebraMap k K c, hk c⟩ * ρ ⟨algebraMap k K c⁻¹, hk c⁻¹⟩ = 1 := by
      rw [← map_mul, ← map_one ρ]
      exact congrArg ρ (Subtype.ext (by
        show algebraMap k K c * algebraMap k K c⁻¹ = 1
        rw [← map_mul, mul_inv_cancel₀ hc0, map_one]))
    rw [hint _ hci, map_inv₀] at h1
    exact eq_of_mul_inv_eq_one h1

noncomputable def residueAlgHom {ξ : Subalgebra vk.integer K} (hk : ContainsConstants ξ) (ρ : ξ →ₐ[vk.integer] K') : toSubalgebraOfConstants ξ hk →ₐ[k] K' where
  toFun x := ρ ⟨x.1, x.2⟩
  map_one' := map_one ρ
  map_mul' x y := map_mul ρ ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
  map_zero' := map_zero ρ
  map_add' x y := map_add ρ ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
  commutes' c := residueMap_algebraMap hk ρ c

theorem isResidueMap_toFieldAlgHom {ξ : Subalgebra vk.integer K} (hk : ContainsConstants ξ) {ρ : ξ →ₐ[vk.integer] K'} (hρ : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsResidueMap ξ ρ) :
    Desingularization.SemistableReduction.SingularLocusIdeals.IsResidueMap (toSubalgebraOfConstants ξ hk) (residueAlgHom hk ρ) :=
  ⟨fun z => by obtain ⟨x, hx⟩ := hρ.1 z; exact ⟨⟨x.1, x.2⟩, hx⟩, fun f => hρ.2 ⟨f.1, f.2⟩⟩

theorem essentialPoint_toFieldSubalgebra (hBo : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hBa : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {R : Subalgebra vk.integer K} (hk : ContainsConstants R) (h : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsEssentiallyFiniteType R) :
    Desingularization.SemistableReduction.SingularLocusIdeals.IsEssentiallyFiniteType (toSubalgebraOfConstants R hk) := by
  obtain ⟨A, ⟨t, ht⟩, hfrac, hRA⟩ := h
  obtain ⟨hloc, hAR, hfr⟩ := hBo.spec_iff.1 hRA
  have hsub : ∀ a ∈ A, a ∈ Algebra.adjoin k (t : Set K) := by
    intro a ha
    rw [← ht] at ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | algebraMap r => exact (Algebra.adjoin k (t : Set K)).algebraMap_mem (r : k)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  refine ⟨Algebra.adjoin k (t : Set K), ⟨t, rfl⟩, fun x => ?_, hBa.spec_iff.2 ⟨hloc, ?_, fun x hx => ?_⟩⟩
  · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x
    exact ⟨a, hsub a ha, b, hsub b hb, hb0, rfl⟩
  · refine Algebra.adjoin_le fun x hx => hAR ?_
    rw [← ht]; exact Algebra.subset_adjoin hx
  · obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hfr x hx
    exact ⟨a, hsub a ha, b, hsub b hb, hbU, rfl⟩

theorem coe_span_mul_span_toFieldSubalgebra {R : Subalgebra vk.integer K} (h : ContainsConstants R) (S T : Set K) :
    ((Submodule.span (toSubalgebraOfConstants R h) S * Submodule.span (toSubalgebraOfConstants R h) T : Submodule (toSubalgebraOfConstants R h) K) : Set K) =
      ((Submodule.span R S * Submodule.span R T : Submodule R K) : Set K) := by
  rw [Submodule.span_mul_span, Submodule.span_mul_span]; exact spanIn_toFieldSubalgebra h _

theorem isIntegral_toFieldSubalgebra {R : Subalgebra vk.integer K} (h : ContainsConstants R) {x : K} (hx : IsIntegral R x) : IsIntegral (toSubalgebraOfConstants R h) x :=
  IsIntegral.map_of_comp_eq
    ({ toFun := fun a => ⟨a.1, a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl } : R →+* toSubalgebraOfConstants R h)
    (RingHom.id K) (RingHom.ext fun _ => rfl) hx

theorem containsConstants_image {ξ R : Subalgebra vk.integer K} (hk : ContainsConstants R) (hkξ : ContainsConstants ξ) (ρ : ξ →ₐ[vk.integer] K') : ContainsConstants (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.residueImage ρ R) := by
  intro c
  exact (Subalgebra.mem_map.2 ⟨⟨algebraMap k K c, hkξ c⟩, hk c, residueMap_algebraMap hkξ ρ c⟩ : _ ∈ (R.comap ξ.val).map ρ)

theorem image_toFieldSubalgebra {ξ R : Subalgebra vk.integer K} (hk : ContainsConstants R) (hkξ : ContainsConstants ξ) (ρ : ξ →ₐ[vk.integer] K') :
    Desingularization.SemistableReduction.SingularLocusIdeals.residueImage (residueAlgHom hkξ ρ) (toSubalgebraOfConstants R hk) = toSubalgebraOfConstants (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.residueImage ρ R) (containsConstants_image hk hkξ ρ) := by
  ext z
  constructor
  · intro hz
    obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 (show z ∈ ((toSubalgebraOfConstants R hk).comap (toSubalgebraOfConstants ξ hkξ).val).map (residueAlgHom hkξ ρ) from hz)
    exact (Subalgebra.mem_map.2 ⟨⟨f.1, f.2⟩, hf, rfl⟩ : _ ∈ (R.comap ξ.val).map ρ)
  · intro hz
    obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 (show z ∈ (R.comap ξ.val).map ρ from hz)
    exact (Subalgebra.mem_map.2 ⟨⟨f.1, f.2⟩, hf, rfl⟩ : _ ∈ ((toSubalgebraOfConstants R hk).comap (toSubalgebraOfConstants ξ hkξ).val).map (residueAlgHom hkξ ρ))

theorem r_eq_zero_of_nonneg_orthant {R : Subalgebra k K} (C : Desingularization.LogRegularModels.LogCoordinates R {1}) (hs : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i) : C.r = 0 := by
  obtain ⟨a₀, ha₀, hall, hrad⟩ := C.bdry
  have h1 : (1 : K) ∈ Desingularization.LogRegularModels.radical R {((∏ i, C.e i ^ a₀ i : Kˣ) : K)} := by
    rw [← hrad]; exact ⟨R.one_mem, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
  obtain ⟨-, n, hn⟩ := h1
  rw [one_pow] at hn
  have hn' : (1 : K) ∈ Submodule.span R {((∏ i, C.e i ^ a₀ i : Kˣ) : K)} := hn
  obtain ⟨s, hs1⟩ := Submodule.mem_span_singleton.1 hn'
  rw [Subalgebra.smul_def, smul_eq_mul] at hs1
  have ha0 : a₀ = 0 := by
    by_contra hne
    have hN : ((∏ i, C.e i ^ a₀ i : Kˣ) : K) ∈ Desingularization.LogRegularModels.nonUnits R := by
      rw [C.maxl]; exact Submodule.subset_span (Or.inl ⟨a₀, ha₀, hne, rfl⟩)
    refine hN.2 ⟨hN.1, Units.ne_zero _, ?_⟩
    rw [inv_eq_of_mul_eq_one_left hs1]; exact s.2
  by_contra hr
  have i : Fin C.r := ⟨0, Nat.pos_of_ne_zero hr⟩
  obtain ⟨n', hn'⟩ := hall (Pi.single i 1) ((hs _).2 fun j => by rw [Pi.single_apply]; split_ifs <;> norm_num)
  rw [ha0, smul_zero, zero_sub] at hn'
  have h2 := (hs _).1 hn' i
  rw [Pi.neg_apply, Pi.single_eq_same] at h2
  norm_num at h2
end

theorem of_field_case {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [Desingularization.PerfectBaseField k]
    (hBo : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hBa : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hC : Desingularization.SemistableReduction.SingularLocusIdeals.ConsequencesOfCut k) : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.CutConsequencesOfHorizontal vk := by
  intro K K' _ _ _ _ π ξ R ρ r c hess hξR hρ hcut h1
  obtain ⟨C, b, -, hr, hcl⟩ := hcut
  obtain ⟨hk, hm, hr0⟩ := hasConstants_and_ranks_eq_zero_of_one_mem C h1
  obtain ⟨ϖ, hϖ0, hϖlt, -⟩ := C.bdry
  obtain ⟨hξl, hRξ, hξfr⟩ := hBo.spec_iff.1 hξR
  have hkξ := hk.mono hRξ
  have hcut' : Desingularization.SemistableReduction.SingularLocusIdeals.IsCutOutByBoundary (fun _ => π R) (toSubalgebraOfConstants ξ hkξ) (toSubalgebraOfConstants R hk) r c := by
    have : IsEmpty (Fin C.r) := by rw [hr0]; infer_instance
    have : IsEmpty (Fin (toConstantsLogCoord C hk hm hr0 h1).r) := (inferInstance : IsEmpty (Fin 0))
    refine ⟨toConstantsLogCoord C hk hm hr0 h1, b, fun a => ⟨fun _ i => i.elim0, fun _ => AddSubmonoid.mem_bot.2 (Subsingleton.elim _ _)⟩,
      hr0.symm.trans hr, ?_⟩
    rw [closureIdeal_toFieldSubalgebra, spanIn_toFieldSubalgebra, hcl]
    congr 2
    rw [Set.range_eq_empty, Set.range_eq_empty]
  have key := hC (fun _ => π R) (toSubalgebraOfConstants ξ hkξ) (toSubalgebraOfConstants R hk) (residueAlgHom hkξ ρ) r c (essentialPoint_toFieldSubalgebra hBo hBa hk hess)
    (hBa.spec_iff.2 ⟨hξl, hRξ, hξfr⟩) (isResidueMap_toFieldAlgHom hkξ hρ) hcut'
  rw [image_toFieldSubalgebra hk hkξ ρ] at key
  obtain ⟨htr, -, hnor, ⟨C', hC'⟩, hmono, hmin⟩ := key
  refine ⟨htr, Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.CutOutProperties.essentialPoint_image_of_isResidueMap hess hξR hρ, fun x hx => hnor x (isIntegral_toFieldSubalgebra _ hx),
    ⟨ofConstantsLogCoord (containsConstants_image hk hkξ ρ) C' (r_eq_zero_of_nonneg_orthant C' hC') (Set.mem_singleton _) hϖ0 hϖlt, Or.inl rfl⟩, ?_, ?_⟩
  · intro a ha b' hb' hu
    exact hmono a ⟨ha.1, ha.2.1, by rw [radical_toFieldSubalgebra]; exact ha.2.2⟩ b' ⟨hb'.1, hb'.2.1, by rw [radical_toFieldSubalgebra]; exact hb'.2.2⟩ hu
  · intro x y hgen
    obtain ⟨M1, M2⟩ := hmin x y (by rw [nonUnits_toFieldSubalgebra, spanIn_toFieldSubalgebra]; exact hgen)
    rw [nonUnits_toFieldSubalgebra, spanIn_toFieldSubalgebra] at M1
    exact ⟨M1, fun g hg hs => M2 g hg ((Set.ext_iff.1 (coe_span_mul_span_toFieldSubalgebra hkξ _ _) _).2 hs)⟩

end Desingularization.SemistableReduction.LevelSubrings.FieldSubalgebra
