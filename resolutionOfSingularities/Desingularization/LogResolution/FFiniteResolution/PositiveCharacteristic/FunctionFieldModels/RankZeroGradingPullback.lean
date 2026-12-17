import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.ValuationCenterOnFrame
open IsLocalRing
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.ValuationCenters
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isLocalRing_of_isLocalSubalgebra {R : Subalgebra k K} (hloc : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra R) : IsLocalRing R.toSubring :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    rcases hloc a a.2 with h | h
    · exact Or.inl (isUnit_of_inv_mem a.2 h.2.1 h.2.2)
    · exact Or.inr (isUnit_of_inv_mem (x := 1 - (a : K)) (sub_mem (one_mem _) a.2) h.2.1 h.2.2)

theorem exists_valuation_dominates {R : Subalgebra k K} (hR : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra R) :
    ∃ O : Subalgebra k K, (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) ∧ Dominates O R := by
  have := isLocalRing_of_isLocalSubalgebra hR
  obtain ⟨B, hle, hloc⟩ := (LocalSubring.mk R.toSubring).exists_le_valuationSubring
  let O : Subalgebra k K := { B.toSubring with algebraMap_mem' := fun c => hle (R.algebraMap_mem c) }
  refine ⟨O, fun x => B.mem_or_inv_mem x, ⟨fun x hx => hle hx, fun f ⟨hf, hu⟩ => ⟨hle hf, fun hu' => hu ?_⟩⟩⟩
  have h1 : IsUnit (Subring.inclusion hle ⟨f, hf⟩) := isUnit_of_inv_mem (S := B.toSubring) (hle hf) hu'.2.1 hu'.2.2
  have h2 := isUnit_of_map_unit (Subring.inclusion hle) _ h1
  exact ⟨hf, (ne_zero_and_inv_mem_of_isUnit _ h2).1, (ne_zero_and_inv_mem_of_isUnit _ h2).2⟩

theorem isLocalSubalgebra_of_mem {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R : Subalgebra k K} (hR : R ∈ W) : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra R :=
  let ⟨A, hA, hRA, _⟩ := exists_isAffineChart_mem_spec hW hR
  (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isLocalSubalgebra_and_essFiniteType_of_isPoint ⟨A, hA, hRA⟩).1

theorem eq_of_dominates_of_dominates {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R R₁ R₂ : Subalgebra k K} (hR : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra R) (h1 : R₁ ∈ W)
    (h2 : R₂ ∈ W) (d1 : Dominates R R₁) (d2 : Dominates R R₂) : R₁ = R₂ :=
  let ⟨O, hO, hd⟩ := exists_valuation_dominates hR
  hW.2 R₁ h1 R₂ h2 O hO (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.dominates_trans hd d1) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.dominates_trans hd d2)

theorem pullback_eq_spanIn_of_dominates {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {J : IdealSheaf k K} {R R₀ : Subalgebra k K} (hR : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra R)
    (hR₀ : R₀ ∈ X) (hd : Dominates R R₀) : pullback X J R = spanIn R (J R₀) := by
  unfold pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R', hR', hd', hf⟩
    rwa [eq_of_dominates_of_dominates hX hR hR' hR₀ hd' hd] at hf
  · intro hf
    exact ⟨R₀, hR₀, hd, hf⟩

theorem spanIn_idealSheaf_eq {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) {R : Subalgebra k K}
    (hR : R ∈ W) : spanIn R (J R) = J R := by
  obtain ⟨S, -, -, -, hS⟩ := exists_finite_spanIn_eq hW hJ hR
  rw [hS]
  exact congrArg (fun N : Submodule R K => (N : Set K)) (Submodule.span_eq _)

theorem pullback_eq_of_mem {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J) {R : Subalgebra k K}
    (hR : R ∈ X) : pullback X J R = J R := by
  rw [pullback_eq_spanIn_of_dominates hX (isLocalSubalgebra_of_mem hX hR) hR (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.dominates_refl R), spanIn_idealSheaf_eq hX hJ hR]

theorem spanIn_subset_of_subset {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) : spanIn R S ⊆ R := by
  intro f hf
  change f ∈ Submodule.span R S at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem r.2 hx

theorem idealSheaf_subset_of_mem {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) {R : Subalgebra k K}
    (hR : R ∈ W) : J R ⊆ R := by
  obtain ⟨S, -, hSR, -, hS⟩ := exists_finite_spanIn_eq hW hJ hR
  rw [hS]; exact spanIn_subset_of_subset hSR

theorem component_eq_top_of_rank_zero (G : TorusGrading k K 0) (l : Fin 0 → ℤ) : G.pc l = ⊤ := by
  have hl : l = 0 := Subsingleton.elim _ _
  subst hl
  rw [eq_top_iff]
  intro x _
  have hsup : (⨆ l, G.pc l) = G.pc 0 :=
    le_antisymm (iSup_le fun l => by rw [Subsingleton.elim l 0]) (le_iSup _ 0)
  obtain ⟨a, ha, b, hb, -, rfl⟩ := G.frac x
  rw [hsup] at ha hb
  have := G.mul 0 (-0) a b⁻¹ ha (G.inv 0 b hb)
  simpa [div_eq_mul_inv] using this

theorem isHomogeneousIdeal_of_rank_zero (G : TorusGrading k K 0) {W : BirationalSpace k K} {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) : G.IsHomogeneousIdeal W J := by
  intro A hA _ hAW
  obtain ⟨S, -, hSA, -, hS⟩ := hJ A hA hAW
  exact ⟨S, hSA, fun f _ => ⟨0, by rw [component_eq_top_of_rank_zero]; trivial⟩, hS⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.ValuationCenters
