import Desingularization.SemistableReduction.SncBlowups.ResidueTranscendenceBasis
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals.ExistsSncLogCoordOfResidue
universe u
variable {k : Type u} [Field k]

theorem existsSncLogCoordOfResidue_of_sncLogCoordProperties (hS : SncLogCoordProperties k) : ExistsSncLogCoordOfResidue k := by
  intro K K' _ _ _ _ B ξ A' ρ πB π' r c x y φ hB hξ hBξ hA'B hρ hE hx0 hcl hdim hAim hφA hφU hdiv
    hC' hrad' hradB
  obtain ⟨C', hC'⟩ := hC'
  obtain ⟨hv, hy', hW', hmax', -⟩ := hS.mem C' hE hC'
  have hL : ∀ z ∈ residueImage ρ B, ∃ b : B, (b : K) ∈ A' ∧ restrictTo ρ hBξ b = z := by
    intro z hz
    obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 (hAim hz)
    exact ⟨⟨f, hA'B hf⟩, hf, rfl⟩
  choose! L hLA hLρ using hL
  have hφB : (φ : K) ∈ B := hA'B hφA
  have hφρ : restrictTo ρ hBξ ⟨φ, hφB⟩ = ρ φ := rfl
  have hmS : ρ φ ∈ residueImage ρ B := hφρ ▸ restrictTo_mem_residueImage hBξ _
  have hm0 : ρ φ ≠ 0 := fun h0 => ((restrictTo_eq_zero_iff hρ hBξ ⟨φ, hφB⟩).1 (hφρ.trans h0)).2 hφU
  have hbdry : ∃ a₀ ∈ C'.Q, (∀ a ∈ C'.Q, ∃ n : ℕ, n • a₀ - a ∈ C'.Q) ∧
      Desingularization.LogRegularModels.radical (residueImage ρ B) {ρ φ} = Desingularization.LogRegularModels.radical (residueImage ρ B) {((∏ i, C'.e i ^ a₀ i : K'ˣ) : K')} := by
    obtain ⟨a0, h1, h2, h3⟩ := C'.bdry; exact ⟨a0, h1, h2, hrad'.symm.trans h3⟩
  let C'' : Desingularization.LogRegularModels.LogCoordinates (residueImage ρ B) {ρ φ} := { C' with bdry := hbdry }
  obtain ⟨a, hu⟩ := hS.mono C'' hE hC' (ρ φ) hmS hm0 (by
    rintro _ rfl; exact ⟨hmS, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩)
  have hu' : Desingularization.LogRegularModels.IsUnitIn (residueImage ρ B) (ρ φ / ∏ i, (C'.e i : K') ^ a i) := hu
  have hapos := exponent_pos_of_radical_eq hS C' hE hC' hmS hrad' a hu'
  have hP0 : (∏ i, (C'.e i : K') ^ a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (Units.ne_zero _)
  obtain ⟨vt, hvtA, hvtρ⟩ : ∃ vt : Fin C'.r → B, (∀ i, (vt i : K) ∈ A') ∧ ∀ i, restrictTo ρ hBξ (vt i) = C'.e i :=
    ⟨fun i => L _, fun i => hLA _ (hv i).1, fun i => hLρ _ (hv i).1⟩
  obtain ⟨yt, -, hytρ⟩ : ∃ yt : Fin C'.c → B, (∀ i, (yt i : K) ∈ A') ∧ ∀ i, restrictTo ρ hBξ (yt i) = C'.y i :=
    ⟨fun i => L _, fun i => hLA _ (hy' i).1, fun i => hLρ _ (hy' i).1⟩
  obtain ⟨Wt, -, hWtρ⟩ : ∃ Wt : Fin C'.d → B, (∀ i, (Wt i : K) ∈ A') ∧ ∀ i, restrictTo ρ hBξ (Wt i) = C'.W i :=
    ⟨fun i => L _, fun i => hLA _ (hW' i), fun i => hLρ _ (hW' i)⟩
  obtain ⟨ut, hutA, hutρ⟩ : ∃ ut : B, (ut : K) ∈ A' ∧ restrictTo ρ hBξ ut = ρ φ / ∏ i, (C'.e i : K') ^ a i :=
    ⟨L _, hLA _ hu'.1, hLρ _ hu'.1⟩
  have hzK : ((⟨φ, hφB⟩ - ut * ∏ i, vt i ^ a i : B) : K) = φ - ut * ∏ i, (vt i : K) ^ a i := by
    push_cast; rfl
  have hzA : ((⟨φ, hφB⟩ - ut * ∏ i, vt i ^ a i : B) : K) ∈ A' := by
    rw [hzK]; exact A'.sub_mem hφA (A'.mul_mem hutA (prod_mem fun i _ => pow_mem (hvtA i) _))
  have hz0 : restrictTo ρ hBξ (⟨φ, hφB⟩ - ut * ∏ i, vt i ^ a i) = 0 := by
    rw [map_sub, map_mul, map_prod]; simp only [map_pow, hvtρ, hutρ, hφρ]
    rw [div_mul_cancel₀ _ hP0, sub_self]
  have hz' := hdiv _ hzA ((restrictTo_eq_zero_iff hρ hBξ _).1 hz0)
  have hz'N := closureIdeal_subset_nonUnits hBξ hz'
  rw [hzK] at hz'N
  have hw : Desingularization.LogRegularModels.IsUnitIn B (1 - (φ - ut * ∏ i, (vt i : K) ^ a i) / φ) := by
    rcases hB _ hz'N.1 with h | h
    · exact absurd h hz'N.2
    · exact h
  have hutU : Desingularization.LogRegularModels.IsUnitIn B ut := isUnitIn_of_isUnitIn_restrictTo hB hρ hBξ ut (by rw [hutρ]; exact hu')
  have hφ0 : (φ : K) ≠ 0 := hφU.2.1
  have heq : (φ : K) * (1 - (φ - ut * ∏ i, (vt i : K) ^ a i) / φ) = ut * ∏ i, (vt i : K) ^ a i := by
    field_simp; ring
  have hxcl : ∀ i, x i ∈ closureIdeal ξ B := fun i => by
    rw [hcl]; exact Submodule.subset_span (Or.inl ⟨i, rfl⟩)
  have hycl : ∀ l, y l ∈ closureIdeal ξ B := fun l => by
    rw [hcl]; exact Submodule.subset_span (Or.inr ⟨l, rfl⟩)
  have hbd := radical_mul_eq_radical_mul_prod (R := B) (X := ∏ i, x i) (fun i => (vt i : K)) a hapos
    (prod_mem fun i _ => (hxcl i).1) (fun i => (vt i).2) hφB hw hutU heq
  have hvt0 : ∀ i, (vt i : K) ≠ 0 := fun i h0 => Units.ne_zero (C'.e i) (by
    rw [← hvtρ i, show vt i = 0 from Subtype.ext h0, map_zero])
  let e : Fin (r + C'.r) → Kˣ :=
    Fin.append (fun i => Units.mk0 (x i) (hx0 i)) (fun i => Units.mk0 (vt i : K) (hvt0 i))
  let yy : Fin (c + C'.c) → K := Fin.append y (fun l => (yt l : K))
  have hprod : ∏ j, (e j : K) = (∏ i, x i) * ∏ i, (vt i : K) := by
    rw [Fin.prod_univ_add]; simp [e]
  have hWfun : (fun l => restrictTo ρ hBξ (Wt l)) = C'.W := funext hWtρ
  have hres := isResidueTranscendenceBasis_of_restrictTo hB hρ hBξ Wt (by rw [hWfun]; exact C'.res)
  have hsep := exists_simpleRoot_poly_of_restrictTo hB hρ hBξ Wt (by rw [hWfun]; exact C'.sep)
  have hdim2 : Algebra.trdeg k K = ((r + C'.r) + (c + C'.c) + C'.d : ℕ) := by
    rw [hdim, C'.dim]; push_cast; ring
  have hxG : ∀ i, x i ∈ Set.range (fun j => (e j : K)) ∪ Set.range yy :=
    fun i => Or.inl ⟨Fin.castAdd _ i, by simp [e]⟩
  have hvG : ∀ i, (vt i : K) ∈ Set.range (fun j => (e j : K)) ∪ Set.range yy :=
    fun i => Or.inl ⟨Fin.natAdd _ i, by simp [e]⟩
  have hyG : ∀ l, y l ∈ Set.range (fun j => (e j : K)) ∪ Set.range yy :=
    fun l => Or.inr ⟨Fin.castAdd _ l, by simp [yy]⟩
  have hytG : ∀ l, (yt l : K) ∈ Set.range (fun j => (e j : K)) ∪ Set.range yy :=
    fun l => Or.inr ⟨Fin.natAdd _ l, by simp [yy]⟩
  have hGN : Set.range (fun j => (e j : K)) ∪ Set.range yy ⊆ Desingularization.LogRegularModels.nonUnits B := by
    rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · induction j using Fin.addCases with
      | left i => simpa [e] using closureIdeal_subset_nonUnits hBξ (hxcl i)
      | right i => simpa [e] using mem_nonUnits_of_restrictTo_mem_nonUnits hρ hBξ (vt i) (by rw [hvtρ]; exact hv i)
    · induction j using Fin.addCases with
      | left l => simpa [yy] using closureIdeal_subset_nonUnits hBξ (hycl l)
      | right l => simpa [yy] using mem_nonUnits_of_restrictTo_mem_nonUnits hρ hBξ (yt l) (by rw [hytρ]; exact hy' l)
  have hmaxB : Desingularization.LogRegularModels.nonUnits B = Desingularization.LogRegularModels.spanIn B (Set.range (fun j => (e j : K)) ∪ Set.range yy) := by
    apply Set.Subset.antisymm
    · intro f hf
      have hρf := restrictTo_mem_nonUnits hB hρ hBξ ⟨f, hf.1⟩ hf
      rw [hmax'] at hρf
      have h1 : (fun i => (C'.e i : K')) = restrictTo ρ hBξ ∘ vt := funext fun i => (hvtρ i).symm
      have h2 : C'.y = restrictTo ρ hBξ ∘ yt := funext fun i => (hytρ i).symm
      have hset : Set.range (fun i => (C'.e i : K')) ∪ Set.range C'.y =
          restrictTo ρ hBξ '' (Set.range vt ∪ Set.range yt) := by
        rw [Set.image_union, ← Set.range_comp, ← Set.range_comp, ← h1, ← h2]
      rw [hset] at hρf
      obtain ⟨g, hg, hgρ⟩ := exists_preimage_of_mem_spanIn_image hBξ _ hρf
      have hd : (((⟨f, hf.1⟩ : B) - g : B) : K) ∈ Desingularization.LogRegularModels.spanIn B (Set.range x ∪ Set.range y) := by
        rw [← hcl, mem_closureIdeal_iff hBξ]
        refine ⟨(_ - g).2, (restrictTo_eq_zero_iff hρ hBξ _).1 ?_⟩
        rw [map_sub, hgρ, sub_self]
      have hf' : f = (((⟨f, hf.1⟩ : B) - g : B) : K) + g := by push_cast; ring
      rw [hf']
      refine Submodule.add_mem _ (Submodule.span_mono ?_ hd) (Submodule.span_mono ?_ hg)
      · rintro _ (⟨i, rfl⟩ | ⟨l, rfl⟩); exacts [hxG i, hyG l]
      · rintro _ ⟨t, (⟨i, rfl⟩ | ⟨l, rfl⟩), rfl⟩; exacts [hvG i, hytG l]
    · intro f hf
      rw [← Desingularization.SemistableReduction.BirationalAlgebra.Localizations.spanIn_nonUnits_eq hB]
      exact Submodule.span_mono hGN hf
  obtain ⟨C, hC, -⟩ := exists_isSncLogCoord_of_regularParameters e yy (fun l => (Wt l : K)) hmaxB hres hsep hdim2 (by rw [hradB, hbd, hprod])
  exact ⟨C, hC⟩
end Desingularization.SemistableReduction.SingularLocusIdeals
