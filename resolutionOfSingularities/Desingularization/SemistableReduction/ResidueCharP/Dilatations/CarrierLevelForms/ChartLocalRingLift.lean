import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.CenterLocalization
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.GroundResidueMap
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {X : DilatationContext g}

theorem lift_zero_iff_mem_nonunitsIn (hρ : IsResidueMap X.L X.ξ X.ρ) {f : X.L.FormField} : X.IsLiftOf f 0 ↔ f ∈ nonunitsIn X.ξ :=
  ⟨fun ⟨h, e⟩ => (hρ.ker ⟨f, h⟩).1 e, fun hf => ⟨hf.1, (hρ.ker ⟨f, hf.1⟩).2 hf⟩⟩

theorem lift_residue {f : X.L.FormField} (h : f ∈ X.ξ) : X.IsLiftOf f (X.ρ ⟨f, h⟩) := ⟨h, rfl⟩

theorem lift_unique {f : X.L.FormField} {z z' : X.K'} (h : X.IsLiftOf f z) (h' : X.IsLiftOf f z') : z = z' := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  rfl

theorem lift_add {f f' : X.L.FormField} {z z' : X.K'} (h : X.IsLiftOf f z) (h' : X.IsLiftOf f' z') : X.IsLiftOf (f + f') (z + z') := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨add_mem a b, RingHom.map_add X.ρ ⟨f, a⟩ ⟨f', b⟩⟩

theorem lift_mul {f f' : X.L.FormField} {z z' : X.K'} (h : X.IsLiftOf f z) (h' : X.IsLiftOf f' z') : X.IsLiftOf (f * f') (z * z') := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨mul_mem a b, map_mul X.ρ ⟨f, a⟩ ⟨f', b⟩⟩

theorem lift_sub {f f' : X.L.FormField} {z z' : X.K'} (h : X.IsLiftOf f z) (h' : X.IsLiftOf f' z') : X.IsLiftOf (f - f') (z - z') := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨sub_mem a b, RingHom.map_sub X.ρ ⟨f, a⟩ ⟨f', b⟩⟩

theorem lift_one : X.IsLiftOf (1 : X.L.FormField) 1 := ⟨one_mem _, map_one X.ρ⟩

theorem lift_pow {f : X.L.FormField} {z : X.K'} (h : X.IsLiftOf f z) (n : ℕ) : X.IsLiftOf (f ^ n) (z ^ n) := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨pow_mem a n, map_pow X.ρ ⟨f, a⟩ n⟩

theorem lift_prod {ι : Type} (s : Finset ι) {f : ι → X.L.FormField} {z : ι → X.K'} (h : ∀ i ∈ s, X.IsLiftOf (f i) (z i)) :
    X.IsLiftOf (∏ i ∈ s, f i) (∏ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lift_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact lift_mul (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isUnitIn_of_lift_ne_zero (hρ : IsResidueMap X.L X.ξ X.ρ) {f : X.L.FormField} {z : X.K'} (h : X.IsLiftOf f z) (hz : z ≠ 0) : IsUnitIn X.ξ f := by
  by_contra hu
  exact hz (lift_unique h ((lift_zero_iff_mem_nonunitsIn hρ).2 ⟨h.1, hu⟩))

theorem lift_ne_zero_of_isUnitIn (hρ : IsResidueMap X.L X.ξ X.ρ) {f : X.L.FormField} {z : X.K'} (h : X.IsLiftOf f z) (hu : IsUnitIn X.ξ f) : z ≠ 0 := by
  rintro rfl
  exact ((lift_zero_iff_mem_nonunitsIn hρ).1 h).2 hu

theorem lift_inv (hρ : IsResidueMap X.L X.ξ X.ρ) {f : X.L.FormField} {z : X.K'} (h : X.IsLiftOf f z) (hz : z ≠ 0) : X.IsLiftOf f⁻¹ z⁻¹ := by
  have hu := isUnitIn_of_lift_ne_zero hρ h hz
  have h2 := lift_mul h (lift_residue hu.2.2)
  rw [mul_inv_cancel₀ hu.2.1] at h2
  have h3 := lift_unique h2 lift_one
  have : X.ρ ⟨f⁻¹, hu.2.2⟩ = z⁻¹ := eq_inv_of_mul_eq_one_right h3
  exact ⟨hu.2.2, this⟩

theorem lift_div (hρ : IsResidueMap X.L X.ξ X.ρ) {f f' : X.L.FormField} {z z' : X.K'} (h : X.IsLiftOf f z) (h' : X.IsLiftOf f' z') (hz : z' ≠ 0) :
    X.IsLiftOf (f / f') (z / z') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact lift_mul h (lift_inv hρ h' hz)

theorem lift_algebraMap (hρ : IsResidueMap X.L X.ξ X.ρ) (c : X.L.valuation.integer) :
    X.IsLiftOf (algebraMap X.L.valuation.integer X.L.FormField c) (algebraMap kk X.K' (g.ρ (levelIntegerToInteger X.L.toDiscreteSubfieldOver c))) :=
  ⟨Subalgebra.algebraMap_mem _ c, hρ.compat c⟩

theorem mem_residueImage_iff_exists_lift (hρ : IsResidueMap X.L X.ξ X.ρ) {S : Subalgebra X.L.valuation.integer X.L.FormField} {z : X.K'} :
    z ∈ imageSubalgebra X.ρ S ↔ ∃ f ∈ S, X.IsLiftOf f z := by
  constructor
  · intro hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨f, hf, rfl⟩ := hz
      exact ⟨f, hf, f.2, rfl⟩
    | algebraMap c =>
      obtain ⟨c', rfl⟩ := DiscreteSubfield.residueMap_surjective X.L.toDiscreteSubfieldOver c
      exact ⟨_, Subalgebra.algebraMap_mem S c', lift_algebraMap hρ c'⟩
    | add z z' _ _ h h' =>
      obtain ⟨f, hf, hl⟩ := h
      obtain ⟨f', hf', hl'⟩ := h'
      exact ⟨_, add_mem hf hf', lift_add hl hl'⟩
    | mul z z' _ _ h h' =>
      obtain ⟨f, hf, hl⟩ := h
      obtain ⟨f', hf', hl'⟩ := h'
      exact ⟨_, mul_mem hf hf', lift_mul hl hl'⟩
  · rintro ⟨f, hf, h, rfl⟩
    exact Algebra.subset_adjoin ⟨⟨f, h⟩, hf, rfl⟩

section
variable {P : LocalData X} {xs : List (X.L.FormField × ℕ)}

theorem isLocalSubalgebra_point (hP : P.IsAdapted xs) : IsLocalSubalgebra P.R' := (mem_spec_iff.1 hP.sp).1

theorem chartBase_le_point (hP : P.IsAdapted xs) : P.dilatedAlgebra xs ≤ P.R' := by
  refine le_trans ?_ (le_of_mem_spec hP.sp)
  intro x hx
  exact Algebra.subset_adjoin (show IsIntegral (P.dilatedAlgebra xs) x from isIntegral_algebraMap (x := (⟨x, hx⟩ : P.dilatedAlgebra xs)))

theorem centerAlgebra_le_point (hP : P.IsAdapted xs) : P.adjoinIdealQuotient ≤ P.R' := (le_adjoin _ _).trans (chartBase_le_point hP)
theorem chartAlgebra_le_chartLocalRing : P.unitFractionAlgebra ≤ P.centerDilatedAlgebra := centerOn_mono _ (le_adjoin _ _)
theorem chartLocalRing_le_point (hP : P.IsAdapted xs) : P.centerDilatedAlgebra ≤ P.R' := centerOn_le (centerAlgebra_le_point hP)
theorem chartLocalRing_le_genericPoint (hP : P.IsAdapted xs) : P.centerDilatedAlgebra ≤ X.ξ := (chartLocalRing_le_point hP).trans hP.le
theorem base_le_chartAlgebra : P.R ≤ P.unitFractionAlgebra := (le_adjoin _ _).trans (le_centerOn _ _)
theorem isLocalSubalgebra_chartLocalRing (hP : P.IsAdapted xs) : IsLocalSubalgebra P.centerDilatedAlgebra := isLocalSubalgebra_centerOn (isLocalSubalgebra_point hP) (centerAlgebra_le_point hP)

theorem isUnitIn_one_sub_of_mem_nonunitsIn (hP : P.IsAdapted xs) {b : X.L.FormField} (hb : b ∈ P.centerDilatedAlgebra) (hn : b ∈ nonunitsIn X.ξ) : IsUnitIn P.centerDilatedAlgebra (1 - b) := by
  rcases isLocalSubalgebra_chartLocalRing hP b hb with h | h
  · exact absurd (IsUnitIn.mono (chartLocalRing_le_genericPoint hP) h) hn.2
  · exact h

theorem isUnitIn_chartLocalRing_of_lift_isUnitIn (hρ : IsResidueMap X.L X.ξ X.ρ) (hP : P.IsAdapted xs) {u : X.L.FormField} {ū : X.K'} (hu : u ∈ P.centerDilatedAlgebra) (hl : X.IsLiftOf u ū) (hū : Desingularization.LogRegularModels.IsUnitIn P.residueImage ū) :
    IsUnitIn P.centerDilatedAlgebra u := by
  obtain ⟨w, hw, hwl⟩ := (mem_residueImage_iff_exists_lift hρ).1 hū.2.2
  have h1 : X.IsLiftOf (1 - u * w) 0 := by
    have := lift_sub lift_one (lift_mul hl hwl)
    rwa [mul_inv_cancel₀ hū.2.1, sub_self] at this
  have h2 := isUnitIn_one_sub_of_mem_nonunitsIn hP (sub_mem (one_mem _) (mul_mem hu hw)) ((lift_zero_iff_mem_nonunitsIn hρ).1 h1)
  rw [sub_sub_cancel] at h2
  exact IsUnitIn.of_mul_left h2 hu hw
end

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
