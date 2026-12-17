import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.StandardSimplexMonomials
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

namespace StandardSimplexMonoids
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isUnitIn_addMonoidHom_of_single {R : Subalgebra vk.integer K} {r : ℕ} (Ψ : (Fin r → ℤ) →+ Additive Kˣ)
    (h : ∀ j, IsUnitIn R (((Ψ (Pi.single j 1)).toMul : Kˣ) : K)) (a : Fin r → ℤ) : IsUnitIn R (((Ψ a).toMul : Kˣ) : K) := by
  let U : AddSubgroup (Additive Kˣ) :=
    { carrier := {x | IsUnitIn R ((x.toMul : Kˣ) : K)}
      zero_mem' := MonomialNonunits.isUnitIn_one R
      add_mem' := fun {x y} hx hy => by
        show IsUnitIn R (((x.toMul * y.toMul : Kˣ)) : K)
        rw [Units.val_mul]; exact isUnitIn_mul hx hy
      neg_mem' := fun {x} hx => by
        show IsUnitIn R (((x.toMul)⁻¹ : Kˣ) : K)
        rw [Units.val_inv_eq_inv_val]; exact isUnitIn_inv hx }
  have ha : a = ∑ j, a j • (Pi.single j 1 : Fin r → ℤ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have hU : Ψ a ∈ U := by
    rw [ha, map_sum]
    exact U.sum_mem fun j _ => by rw [map_zsmul]; exact U.zsmul_mem (h j) _
  exact hU

section
variable (hMonomialEqUnitMulTerm : MonomialEqUnitMulTerm vk) (hTermMemMonomialsNonUnitIff : TermMemMonomialsAndNonUnitIff vk) (hExponentEqZeroOfIsUnitTerm : ExponentEqZeroOfIsUnitTerm vk) {R : Subalgebra vk.integer K} [IsLocalRing R] (hR : IsPoint R)
  {T : Set K} (hT : T ⊆ R)

include hMonomialEqUnitMulTerm hTermMemMonomialsNonUnitIff hR hT in
theorem exists_isUnitIn_monomialUnit_div_monomialTerm (C C' : LogCoordinates R T) (a : Fin C.r → ℤ) :
    ∃ q' : k × (Fin C'.r → ℤ), q'.1 ≠ 0 ∧ IsUnitIn R ((monomialUnit C.e a : K) / monomialTerm C'.e q') := by
  obtain ⟨ϖ, hϖ0, hϖ1, -⟩ := C.bdry
  obtain ⟨M, hM⟩ := MonomialNonunits.exists_pow_mul_mem_polytopeMonoid C.t hϖ1 (1, a)
  have hx : ϖ ^ M * 1 ≠ 0 := mul_ne_zero (pow_ne_zero _ hϖ0) one_ne_zero
  obtain ⟨hMo, -⟩ := hTermMemMonomialsNonUnitIff K (fun _ => T) R hR hT C _ hM hx
  obtain ⟨q₁, -, h10, hu⟩ := hMonomialEqUnitMulTerm K (fun _ => T) R hR C' _ hMo
  refine ⟨(q₁.1 / (ϖ ^ M * 1), q₁.2), div_ne_zero h10 hx, ?_⟩
  have e : (monomialUnit C.e a : K) / monomialTerm C'.e (q₁.1 / (ϖ ^ M * 1), q₁.2) = monomialTerm C.e (ϖ ^ M * 1, a) / monomialTerm C'.e q₁ := by
    rw [monomialTerm_eq, monomialTerm_eq, monomialTerm_eq]
    dsimp only
    rw [map_div₀, div_mul_eq_mul_div, div_div_eq_mul_div, mul_comm (monomialUnit C.e a : K)]
  rw [e]; exact hu

include hMonomialEqUnitMulTerm hTermMemMonomialsNonUnitIff hR hT in
theorem exists_hom_isUnitIn_div_monomialTerm (C C' : LogCoordinates R T) :
    ∃ (γ : Fin C.r → kˣ) (g : (Fin C.r → ℤ) →+ (Fin C'.r → ℤ)),
      ∀ a, IsUnitIn R ((monomialUnit C.e a : K) / monomialTerm C'.e (((monomialUnit γ a : kˣ) : k), g a)) := by
  choose q' h0 hu using fun j => exists_isUnitIn_monomialUnit_div_monomialTerm hMonomialEqUnitMulTerm hTermMemMonomialsNonUnitIff hR hT C C' (Pi.single j 1)
  let γ : Fin C.r → kˣ := fun j => Units.mk0 (q' j).1 (h0 j)
  let g : (Fin C.r → ℤ) →+ (Fin C'.r → ℤ) :=
    { toFun := fun a => ∑ j, a j • (q' j).2
      map_zero' := by simp
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib] }
  have hg1 : ∀ j, g (Pi.single j 1) = (q' j).2 := fun j => by
    show ∑ l, (Pi.single j (1 : ℤ) : Fin C.r → ℤ) l • (q' l).2 = _
    rw [Finset.sum_eq_single j (fun l _ hl => by simp [hl]) (by simp)]; simp
  let Ψ : (Fin C.r → ℤ) →+ Additive Kˣ :=
    monomialAddHom C.e - (monomialAddHom (fun j => (constUnits (γ j) : Kˣ)) + (monomialAddHom C'.e).comp g)
  have hΨ : ∀ a, (((Ψ a).toMul : Kˣ) : K) = (monomialUnit C.e a : K) / monomialTerm C'.e (((monomialUnit γ a : kˣ) : k), g a) := by
    intro a
    show ((monomialUnit C.e a / (monomialUnit (fun j => (constUnits (γ j) : Kˣ)) a * monomialUnit C'.e (g a)) : Kˣ) : K) = _
    rw [Units.val_div_eq_div_val, Units.val_mul, monomialUnit_constUnits, constUnits_coe]; rfl
  refine ⟨γ, g, fun a => ?_⟩
  rw [← hΨ]
  refine isUnitIn_addMonoidHom_of_single Ψ (fun j => ?_) a
  rw [hΨ, hg1, monomialUnit_single γ j]; exact hu j

include hMonomialEqUnitMulTerm hExponentEqZeroOfIsUnitTerm hR hT in
theorem mem_monoid_iff_monomialTerm_mem (D : LogCoordinates R T) (q : k × (Fin D.r → ℤ)) : q ∈ D.monoid ↔ monomialTerm D.e q ∈ R := by
  refine ⟨MonomialNonunits.monomialTerm_mem_of_mem_monoid D, fun h => ?_⟩
  by_cases h0 : q.1 = 0
  · obtain ⟨c, a⟩ := q
    simp only at h0
    subst h0; exact PolytopeMonoids.zero_mem_polytopeMonoid a
  have hM : monomialTerm D.e q ∈ monomials (fun _ => T) R := ⟨h, PolytopeMonoids.monomialTerm_ne_zero _ h0, MonomialNonunits.subset_radical_monomialTerm D hT h0⟩
  obtain ⟨q₁, hq₁, h10, hu⟩ := hMonomialEqUnitMulTerm K (fun _ => T) R hR D _ hM
  rw [← PolytopeMonoids.monomialTerm_div] at hu
  have e2 : q.2 - q₁.2 = 0 := hExponentEqZeroOfIsUnitTerm K (fun _ => T) R hR D _ (div_ne_zero h0 h10) hu
  by_cases hk : ∀ c : k, algebraMap k K c ∈ R
  · have hm := RegularityOfSemistableCharts.numVertices_eq_zero R D hk
    exact (fun s => by have := s.2; omega : q ∈ polytopeMonoid vk D.t)
  · rw [e2, PolytopeMonoids.monomialTerm_const] at hu
    have hv : vk (q.1 / q₁.1) ≤ 1 := by
      by_contra hlt
      have h3 : vk (q.1 / q₁.1)⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (not_le.1 hlt)
      have h5 := isUnitIn_inv hu
      rw [← map_inv₀] at h5
      exact (RegularityOfSemistableCharts.algebraMap_mem_nonunitsIn_of_valuation_lt_one R hk h3).2 h5
    have hq : q = ((q.1 / q₁.1) * q₁.1, q₁.2) := Prod.ext (div_mul_cancel₀ _ h10).symm (sub_eq_zero.1 e2)
    rw [hq]
    exact PolytopeMonoids.integral_mul_mem_polytopeMonoid (show (q₁.1, q₁.2) ∈ polytopeMonoid vk D.t from hq₁) hv

include hMonomialEqUnitMulTerm hExponentEqZeroOfIsUnitTerm hR hT in
theorem mem_monoid_iff_mem_monoid_of_isUnitIn (C C' : LogCoordinates R T) (γ : Fin C.r → kˣ) (g : (Fin C.r → ℤ) →+ (Fin C'.r → ℤ))
    (hg : ∀ a, IsUnitIn R ((monomialUnit C.e a : K) / monomialTerm C'.e (((monomialUnit γ a : kˣ) : k), g a))) (q : k × (Fin C.r → ℤ)) :
    q ∈ C.monoid ↔ (q.1 * ((monomialUnit γ q.2 : kˣ) : k), g q.2) ∈ C'.monoid := by
  rw [mem_monoid_iff_monomialTerm_mem hMonomialEqUnitMulTerm hExponentEqZeroOfIsUnitTerm hR hT C, mem_monoid_iff_monomialTerm_mem hMonomialEqUnitMulTerm hExponentEqZeroOfIsUnitTerm hR hT C']
  have hu := hg q.2
  have hne : monomialTerm C'.e (((monomialUnit γ q.2 : kˣ) : k), g q.2) ≠ 0 := PolytopeMonoids.monomialTerm_ne_zero _ (Units.ne_zero _)
  have e : monomialTerm C.e q = (monomialUnit C.e q.2 : K) / monomialTerm C'.e (((monomialUnit γ q.2 : kˣ) : k), g q.2) *
      monomialTerm C'.e (q.1 * ((monomialUnit γ q.2 : kˣ) : k), g q.2) := by
    have e1 : monomialTerm C'.e (q.1 * ((monomialUnit γ q.2 : kˣ) : k), g q.2) =
        algebraMap k K q.1 * monomialTerm C'.e (((monomialUnit γ q.2 : kˣ) : k), g q.2) := by
      simp only [monomialTerm, map_mul]; ring
    rw [e1, mul_left_comm, div_mul_cancel₀ _ hne, monomialTerm_eq]
  rw [e]
  exact ⟨fun h => by
    have h2 := R.mul_mem hu.2.2 h
    rwa [← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul] at h2, fun h => R.mul_mem hu.1 h⟩

include hExponentEqZeroOfIsUnitTerm hR in
theorem leftInverse_of_isUnitIn_div_monomialTerm (C C' : LogCoordinates R T) (γ : Fin C.r → kˣ) (g : (Fin C.r → ℤ) →+ (Fin C'.r → ℤ))
    (hg : ∀ a, IsUnitIn R ((monomialUnit C.e a : K) / monomialTerm C'.e (((monomialUnit γ a : kˣ) : k), g a)))
    (γ' : Fin C'.r → kˣ) (h : (Fin C'.r → ℤ) →+ (Fin C.r → ℤ))
    (hh : ∀ b, IsUnitIn R ((monomialUnit C'.e b : K) / monomialTerm C.e (((monomialUnit γ' b : kˣ) : k), h b))) (a : Fin C.r → ℤ) :
    h (g a) = a := by
  have h3 := isUnitIn_mul (hg a) (hh (g a))
  have hA : algebraMap k K ((monomialUnit γ a : kˣ) : k) ≠ 0 := (map_ne_zero _).2 (Units.ne_zero _)
  have hB : algebraMap k K ((monomialUnit γ' (g a) : kˣ) : k) ≠ 0 := (map_ne_zero _).2 (Units.ne_zero _)
  have hm' : (monomialUnit C'.e (g a) : K) ≠ 0 := Units.ne_zero _
  have hmh : (monomialUnit C.e (h (g a)) : K) ≠ 0 := Units.ne_zero _
  have e : (monomialUnit C.e a : K) / monomialTerm C'.e (((monomialUnit γ a : kˣ) : k), g a) *
      ((monomialUnit C'.e (g a) : K) / monomialTerm C.e (((monomialUnit γ' (g a) : kˣ) : k), h (g a))) =
      monomialTerm C.e ((((monomialUnit γ a : kˣ) : k) * ((monomialUnit γ' (g a) : kˣ) : k))⁻¹, a - h (g a)) := by
    have hs : (monomialUnit C.e (a - h (g a)) : K) = (monomialUnit C.e a : K) / (monomialUnit C.e (h (g a)) : K) := laurentMonomial_sub C.e a (h (g a))
    rw [monomialTerm_eq, monomialTerm_eq, monomialTerm_eq]
    dsimp only
    rw [hs, map_inv₀, map_mul, div_mul_div_comm, inv_mul_eq_div, div_div,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hA hm') (mul_ne_zero hB hmh)) (mul_ne_zero hmh (mul_ne_zero hA hB))]
    ring
  rw [e] at h3
  exact (sub_eq_zero.1 (hExponentEqZeroOfIsUnitTerm K (fun _ => T) R hR C _
    (inv_ne_zero (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _))) h3)).symm

end

theorem monoid_eq_standardSimplex_of_isSemistable (hMonomialEqUnitMulTerm : MonomialEqUnitMulTerm vk) (hTermMemMonomialsNonUnitIff : TermMemMonomialsAndNonUnitIff vk) (hExponentEqZeroOfIsUnitTerm : ExponentEqZeroOfIsUnitTerm vk) {R : Subalgebra vk.integer K} [IsLocalRing R]
    (hR : IsPoint R) {S : Set K} (C C' : LogCoordinates R S) (hC' : C'.IsSemistable) :
    C.m = 0 ∨ ∃ (f : (Fin C.r → ℤ) ≃+ (Fin C.r → ℤ)) (χ : Fin C.r → kˣ) (ϖ : k), ϖ ≠ 0 ∧ vk ϖ < 1 ∧
      ∀ q : k × (Fin C.r → ℤ), q ∈ C.monoid ↔ vk (q.1 * ((∏ i, χ i ^ f q.2 i : kˣ) : k)) ≤ 1 ∧
        ∀ i, vk (q.1 * ((∏ l, χ l ^ f q.2 l : kˣ) : k) * ϖ ^ f q.2 i) ≤ 1 := by
  rcases hC' with h0 | ⟨ϖ, hϖ0, hϖ1, hQ'⟩
  · exact Or.inl (RegularityOfSemistableCharts.numVertices_eq_zero R C (C'.hor h0).2)
  right
  obtain ⟨ϖc, -, hc1, hr⟩ := C.bdry
  have hT : ({algebraMap k K ϖc} : Set K) ⊆ R := by
    rintro x rfl; exact RegularityOfSemistableCharts.algebraMap_mem_of_valuation_le_one R hc1.le
  obtain ⟨γ, g, hg⟩ := exists_hom_isUnitIn_div_monomialTerm hMonomialEqUnitMulTerm hTermMemMonomialsNonUnitIff hR hT (logCoordOfRadicalEq C hr) (logCoordOfRadicalEq C' hr)
  obtain ⟨γ', h, hh⟩ := exists_hom_isUnitIn_div_monomialTerm hMonomialEqUnitMulTerm hTermMemMonomialsNonUnitIff hR hT (logCoordOfRadicalEq C' hr) (logCoordOfRadicalEq C hr)
  have hgh := leftInverse_of_isUnitIn_div_monomialTerm hExponentEqZeroOfIsUnitTerm hR (logCoordOfRadicalEq C hr) (logCoordOfRadicalEq C' hr) γ g hg γ' h hh
  have hhg := leftInverse_of_isUnitIn_div_monomialTerm hExponentEqZeroOfIsUnitTerm hR (logCoordOfRadicalEq C' hr) (logCoordOfRadicalEq C hr) γ' h hh γ g hg
  let φ : (Fin C.r → ℤ) ≃+ (Fin C'.r → ℤ) :=
    { toFun := g, invFun := h, left_inv := hgh, right_inv := hhg, map_add' := g.map_add }
  have hrr : C'.r = C.r := by
    have := (φ.toIntLinearEquiv).finrank_eq
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at this
    exact this.symm
  let e : Fin C.r ≃ Fin C'.r := finCongr hrr.symm
  let ψ : (Fin C'.r → ℤ) ≃+ (Fin C.r → ℤ) := (LinearEquiv.funCongrLeft ℤ ℤ e).toAddEquiv
  let f : (Fin C.r → ℤ) ≃+ (Fin C.r → ℤ) := φ.trans ψ
  let γ₀ : Fin C.r → kˣ := γ
  refine ⟨f, coordsAlong γ₀ f.symm.toAddMonoidHom, ϖ, hϖ0, hϖ1, fun q => ?_⟩
  have h1 : q ∈ C.monoid ↔ (q.1 * ((monomialUnit γ₀ q.2 : kˣ) : k), φ q.2) ∈ C'.monoid :=
    mem_monoid_iff_mem_monoid_of_isUnitIn hMonomialEqUnitMulTerm hExponentEqZeroOfIsUnitTerm hR hT (logCoordOfRadicalEq C hr) (logCoordOfRadicalEq C' hr) γ g hg q
  have h2 : (∏ i, coordsAlong γ₀ f.symm.toAddMonoidHom i ^ f q.2 i : kˣ) = monomialUnit γ₀ q.2 := by
    have h4 := monomialUnit_coordsAlong γ₀ f.symm.toAddMonoidHom (f q.2)
    rw [show f.symm.toAddMonoidHom (f q.2) = q.2 from f.symm_apply_apply _] at h4
    exact h4
  rw [h1, hQ', h2]
  have h3 : ∀ i, f q.2 i = φ q.2 (e i) := fun i => rfl
  simp only [h3]
  exact and_congr_right fun _ => ⟨fun h i => h _, fun h j => by simpa using h (e.symm j)⟩

end StandardSimplexMonoids
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
