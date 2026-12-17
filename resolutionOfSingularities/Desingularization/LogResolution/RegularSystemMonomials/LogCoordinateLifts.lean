import Desingularization.LogResolution.RegularSystemMonomials.Transversalization
import Desingularization.SemistableReduction.SncBlowups.SncLogCoordinatesFromResidue
import Desingularization.Statements
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.RegularSystemMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.SemistableReduction.SingularLocusIdeals.ExistsSncLogCoordOfResidue
universe u

theorem logCoordinatesLiftFromResidue_of_snc {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hS : Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties k) : Desingularization.LogResolution.RegularSystemMonomials.LogCoordinatesLiftFromResidue k := by
  intro K K' _ _ _ _ B ξ A' ρ πB π' r c x y φ hB hξ hBξ hA'B hρ hfin hx hcl htr hres hφA hφu hdiv hC₀ hπ' hπB
  obtain ⟨C₀, hC₀⟩ := hC₀
  have hφB : (φ : K) ∈ B := hA'B hφA
  have hσφ : restrictTo ρ hBξ ⟨φ, hφB⟩ = ρ φ := by
    rw [restrictTo_apply]
  have hφR : ρ φ ∈ residueImage ρ B := hσφ ▸ restrictTo_mem_residueImage hBξ _
  have hφ0 : ρ φ ≠ 0 := fun h => ((hρ.2 φ).1 h) hφu
  let C' : LogRegularModels.LogCoordinates (residueImage ρ B) {ρ φ} :=
    { C₀ with
      bdry := by
        obtain ⟨a₀, h₁, h₂, h₃⟩ := C₀.bdry
        exact ⟨a₀, h₁, h₂, hπ'.symm.trans h₃⟩ }
  have hC' : IsSncLogCoord C' := hC₀
  obtain ⟨he', hy', hW', hmax', -⟩ := hS.mem C' hfin hC'
  have lift : ∀ z ∈ residueImage ρ B, ∃ b : B, (b : K) ∈ A' ∧ restrictTo ρ hBξ b = z := by
    intro z hz
    obtain ⟨a, ha⟩ := (mem_residueImage_iff (hA'B.trans hBξ)).1 (hres hz)
    refine ⟨⟨a, hA'B a.2⟩, a.2, ?_⟩
    rw [restrictTo_apply] at ha ⊢
    exact ha
  choose E hEA hEσ using fun j => lift _ (he' j).1
  choose Y hYA hYσ using fun l => lift _ (hy' l).1
  choose W hWA hWσ using fun l => lift _ (hW' l)
  have hE0 : ∀ j, (E j : K) ≠ 0 := by
    intro j h
    have h0 : E j = 0 := Subtype.ext h
    have h2 := hEσ j
    rw [h0, map_zero] at h2
    exact (C'.e j).ne_zero h2.symm
  obtain ⟨a, ha⟩ := hS.mono C' hfin hC' (ρ φ) hφR hφ0 (by
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hφR, 1, by rw [pow_one]; exact Submodule.subset_span (Set.mem_singleton _)⟩)
  have hpos := exponent_pos_of_radical_eq hS C' hfin hC' hφR rfl a ha
  obtain ⟨u, huA, huσ⟩ := lift _ ha.1
  have hu : LogRegularModels.IsUnitIn B (u : K) :=
    isUnitIn_of_isUnitIn_restrictTo hB hρ hBξ u (huσ ▸ ha)
  have hne : ∏ j, ((C'.e j : K'ˣ) : K') ^ a j ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (C'.e j).ne_zero
  obtain ⟨zb, hzb⟩ : ∃ zb : B, zb = ⟨φ, hφB⟩ - u * ∏ j, E j ^ a j := ⟨_, rfl⟩
  have hzσ : restrictTo ρ hBξ zb = 0 := by
    rw [hzb, map_sub, map_mul, map_prod, hσφ, huσ]
    simp only [map_pow, hEσ]
    rw [div_mul_cancel₀ _ hne, sub_self]
  have hzK : (zb : K) = φ - u * ∏ j, (E j : K) ^ a j := by
    rw [hzb]; simp
  have hzA : (zb : K) ∈ A' := by
    rw [hzK]
    exact A'.sub_mem hφA (A'.mul_mem huA (A'.prod_mem fun j _ => A'.pow_mem (hEA j) _))
  have hzξ : (zb : K) ∈ LogRegularModels.nonUnits ξ := (restrictTo_eq_zero_iff hρ hBξ zb).1 hzσ
  have hqB := closureIdeal_subset_nonUnits hBξ (hdiv _ hzA hzξ)
  have hw : LogRegularModels.IsUnitIn B (1 - (zb : K) / φ) := (hB _ hqB.1).resolve_left hqB.2
  have hφ0K : (φ : K) ≠ 0 := hφu.2.1
  have heq : (φ : K) * (1 - (zb : K) / φ) = (u : K) * ∏ j, (E j : K) ^ a j := by
    rw [hzK]
    field_simp
    ring
  have hxcl : ∀ i, x i ∈ closureIdeal ξ B := fun i => by
    rw [hcl]; exact Submodule.subset_span (Or.inl ⟨i, rfl⟩)
  have hycl : ∀ l, y l ∈ closureIdeal ξ B := fun l => by
    rw [hcl]; exact Submodule.subset_span (Or.inr ⟨l, rfl⟩)
  have hxB : ∀ i, x i ∈ B := fun i => (closureIdeal_subset_nonUnits hBξ (hxcl i)).1
  let e : Fin (r + C'.r) → Kˣ :=
    Fin.append (fun i => Units.mk0 (x i) (hx i)) (fun j => Units.mk0 (E j : K) (hE0 j))
  let yy : Fin (c + C'.c) → K := Fin.append y (fun l => (Y l : K))
  have hre : Set.range (fun i => (e i : K)) = Set.range x ∪ Set.range (fun j => (E j : K)) := by
    ext z
    simp only [Set.mem_range, Set.mem_union]
    constructor
    · rintro ⟨i, rfl⟩
      induction i using Fin.addCases with
      | left i => exact Or.inl ⟨i, by simp [e]⟩
      | right j => exact Or.inr ⟨j, by simp [e]⟩
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨Fin.castAdd _ i, by simp [e]⟩
      · exact ⟨Fin.natAdd _ j, by simp [e]⟩
  have hry : Set.range yy = Set.range y ∪ Set.range (fun l => (Y l : K)) := by
    ext z
    simp only [Set.mem_range, Set.mem_union]
    constructor
    · rintro ⟨i, rfl⟩
      induction i using Fin.addCases with
      | left i => exact Or.inl ⟨i, by simp [yy]⟩
      | right j => exact Or.inr ⟨j, by simp [yy]⟩
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨Fin.castAdd _ i, by simp [yy]⟩
      · exact ⟨Fin.natAdd _ j, by simp [yy]⟩
  have hmaxl : LogRegularModels.nonUnits B =
      LogRegularModels.spanIn B (Set.range (fun i => (e i : K)) ∪ Set.range yy) := by
    rw [hre, hry]
    apply Set.Subset.antisymm
    · intro f hf
      have hb := restrictTo_mem_nonUnits hB hρ hBξ ⟨f, hf.1⟩ hf
      have himg : restrictTo ρ hBξ '' (Set.range E ∪ Set.range Y) =
          Set.range (fun j => ((C'.e j : K'ˣ) : K')) ∪ Set.range C'.y := by
        rw [Set.image_union, ← Set.range_comp, ← Set.range_comp]
        congr 1
        · congr 1; funext j; exact hEσ j
        · congr 1; funext l; exact hYσ l
      rw [hmax', ← himg] at hb
      obtain ⟨g, hg, hgb⟩ := exists_preimage_of_mem_spanIn_image hBξ _ hb
      have hd : restrictTo ρ hBξ (⟨f, hf.1⟩ - g) = 0 := by rw [map_sub, hgb, sub_self]
      have hdcl : (((⟨f, hf.1⟩ : B) - g : B) : K) ∈ closureIdeal ξ B :=
        (mem_closureIdeal_iff hBξ).2 ⟨(_ - g : B).2, (restrictTo_eq_zero_iff hρ hBξ _).1 hd⟩
      rw [hcl] at hdcl
      have hf' : f = (((⟨f, hf.1⟩ : B) - g : B) : K) + g := by simp
      rw [hf']
      simp only [LogRegularModels.spanIn, SetLike.mem_coe] at hdcl hg ⊢
      apply Submodule.add_mem
      · exact Submodule.span_mono (Set.union_subset_union Set.subset_union_left Set.subset_union_left) hdcl
      · refine Submodule.span_mono ?_ hg
        rw [Set.image_union, ← Set.range_comp, ← Set.range_comp]
        exact Set.union_subset_union Set.subset_union_right Set.subset_union_right
    · refine subset_trans ?_ (Localizations.spanIn_nonUnits_eq hB).subset
      apply Submodule.span_mono
      rintro z ((⟨i, rfl⟩ | ⟨j, rfl⟩) | (⟨l, rfl⟩ | ⟨l, rfl⟩))
      · exact closureIdeal_subset_nonUnits hBξ (hxcl i)
      · exact mem_nonUnits_of_restrictTo_mem_nonUnits hρ hBξ (E j) (by rw [hEσ]; exact he' j)
      · exact closureIdeal_subset_nonUnits hBξ (hycl l)
      · exact mem_nonUnits_of_restrictTo_mem_nonUnits hρ hBξ (Y l) (by rw [hYσ]; exact hy' l)
  have hresW : LogRegularModels.IsResidueTranscendenceBasis B (fun l => (W l : K)) :=
    isResidueTranscendenceBasis_of_restrictTo hB hρ hBξ W (by simpa only [hWσ] using C'.res)
  have hsep := exists_simpleRoot_poly_of_restrictTo hB hρ hBξ W (by simpa only [hWσ] using C'.sep)
  have hdim : Algebra.trdeg k K = ((r + C'.r + (c + C'.c) + C'.d : ℕ) : Cardinal) := by
    rw [htr, C'.dim, ← Nat.cast_add]
    congr 1
    omega
  have hrad : LogRegularModels.radical B πB = LogRegularModels.radical B {∏ i, (e i : K)} := by
    rw [hπB, Fin.prod_univ_add]
    simp only [e, Fin.append_left, Fin.append_right, Units.val_mk0]
    exact radical_mul_eq_radical_mul_prod (fun j => (E j : K)) a hpos
      (Subalgebra.prod_mem B fun i _ => hxB i) (fun j => (E j).2) hφB hw hu heq
  obtain ⟨C, hC, -, h₂, -, hCy⟩ :=
    exists_isSncLogCoord_of_regularParameters (R := B) (πR := πB) e yy (fun l => (W l : K))
      hmaxl hresW hsep hdim hrad
  refine ⟨C, hC, ⟨fun l => Fin.cast h₂.symm (Fin.castAdd C'.c l), fun l₁ l₂ h => by simpa [Fin.ext_iff] using h⟩, fun l => ?_⟩
  rw [hCy]
  show yy (Fin.cast h₂ (Fin.cast h₂.symm (Fin.castAdd C'.c l))) = y l
  simp [yy]

end Desingularization.LogResolution.RegularSystemMonomials
