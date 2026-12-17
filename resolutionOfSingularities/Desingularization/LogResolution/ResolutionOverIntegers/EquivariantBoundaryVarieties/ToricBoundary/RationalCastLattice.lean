import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ExposedFaces
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality
open Desingularization.LogResolution.BirationalAlgebra.ToricFans Desingularization.CommutativeAlgebraAndCones.RationalCones

def castToRat {r : ℕ} (x : Fin r → ℤ) : Fin r → ℚ := fun l => (x l : ℚ)

theorem castToRat_add {r : ℕ} (x y : Fin r → ℤ) : castToRat (x + y) = castToRat x + castToRat y := by
  funext l; simp [castToRat]
theorem castToRat_zsmul {r : ℕ} (n : ℤ) (x : Fin r → ℤ) : castToRat (n • x) = (n : ℚ) • castToRat x := by
  funext l; simp [castToRat]
theorem castToRat_nsmul {r : ℕ} (n : ℕ) (x : Fin r → ℤ) : castToRat (n • x) = (n : ℚ) • castToRat x := by
  funext l; simp [castToRat]
theorem castToRat_sum {r : ℕ} {ι : Type*} (t : Finset ι) (f : ι → Fin r → ℤ) :
    castToRat (∑ i ∈ t, f i) = ∑ i ∈ t, castToRat (f i) := by
  funext l; simp [castToRat, Finset.sum_apply]
theorem castToRat_injective {r : ℕ} : Function.Injective (castToRat (r := r)) := fun x y h => by
  funext l; have := congrFun h l; simpa [castToRat] using this
theorem castToRat_neg {r : ℕ} (x : Fin r → ℤ) : castToRat (-x) = -castToRat x := by funext l; simp [castToRat]

theorem exists_pos_nat_mul_eq_int {ι : Type*} [Fintype ι] (c : ι → ℚ) : ∃ d : ℕ, 0 < d ∧ ∃ z : ι → ℤ, ∀ i, (z i : ℚ) = d * c i := by
  let e := Fintype.equivFin ι
  obtain ⟨d, hd, z, hz⟩ := StarSubdivision.exists_pos_intCast_eq_mul (fun j => c (e.symm j))
  exact ⟨d, hd, fun i => z (e i), fun i => by simp [hz]⟩

theorem mem_of_castToRat_eq_nonneg_sum {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} (hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q)
    (t : Finset (Fin r → ℤ)) (ht : ↑t ⊆ (Q : Set (Fin r → ℤ))) (c : (Fin r → ℤ) → ℚ) (hc : ∀ h ∈ t, 0 ≤ c h)
    {v : Fin r → ℤ} (hv : castToRat v = ∑ h ∈ t, c h • castToRat h) : v ∈ Q := by
  classical
  obtain ⟨d, hd, z, hz⟩ := exists_pos_nat_mul_eq_int (fun h : t => c h)
  have hz0 : ∀ h : t, 0 ≤ z h := fun h => by
    have : (0 : ℚ) ≤ z h := by rw [hz]; exact mul_nonneg (by positivity) (hc h h.2)
    exact_mod_cast this
  apply hsat v d hd
  have heq : d • v = ∑ h : t, z h • (h : Fin r → ℤ) := by
    apply castToRat_injective
    rw [castToRat_nsmul, hv, castToRat_sum, Finset.smul_sum, ← Finset.sum_attach t]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [castToRat_zsmul, hz, smul_smul]
  rw [heq]
  exact Q.sum_mem fun h _ => StarSubdivision.zsmul_mem_of_nonneg (hz0 h) (ht h.2)

theorem exists_nsmul_add_mem_faceSubmonoid_of_nonneg {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (U : Set (Fin r → ℤ)) (h0 : (0 : Fin r → ℤ) ∈ U)
    (hF : ∀ a ∈ Q, ∀ b ∈ Q, (a + b ∈ U ↔ a ∈ U ∧ b ∈ U)) (s : Finset (Fin r → ℤ))
    (hs : ↑s ⊆ (Q : Set (Fin r → ℤ))) (a : Fin r → ℤ)
    (hne : ∀ lam : (Fin r → ℤ) →+ ℤ, (∀ x ∈ s, 0 ≤ lam x) → (∀ x ∈ s, x ∈ U → lam x = 0) → 0 ≤ lam a) :
    ∃ d : ℕ, 0 < d ∧ ∃ P ∈ Q, ∃ N ∈ faceSubmonoid Q U h0 hF, d • a + N = P := by
  classical
  let φ : Bool × s → (Fin r → ℤ) →+ ℤ := fun i =>
    if i.1 then dotProductHom (i.2 : Fin r → ℤ) else if (i.2 : Fin r → ℤ) ∈ U then -dotProductHom (i.2 : Fin r → ℤ) else 0
  let u : (Fin r → ℤ) →+ ℚ := (Int.castAddHom ℚ).comp (dotProductHom a)
  have hu : ∀ y, (∀ i, 0 ≤ φ i y) → 0 ≤ u y := by
    intro y hy
    have h1 : ∀ x ∈ s, 0 ≤ dotProductHom y x := fun x hx => by
      have := hy (true, ⟨x, hx⟩); simpa [φ, dotProductHom_comm] using this
    have h2 : ∀ x ∈ s, x ∈ U → dotProductHom y x = 0 := fun x hx hxU => by
      have a1 := h1 x hx
      have a2 := hy (false, ⟨x, hx⟩)
      simp only [φ, hxU, if_true, Bool.false_eq_true, if_false, AddMonoidHom.neg_apply] at a2
      rw [dotProductHom_comm] at a2; omega
    have := hne (dotProductHom y) h1 h2
    simp only [u, AddMonoidHom.comp_apply, Int.coe_castAddHom]
    rw [dotProductHom_comm]; exact_mod_cast this
  obtain ⟨c, hc0, hc⟩ := StarSubdivision.exists_nonneg_coeffs_of_farkasLemma Desingularization.CommutativeAlgebraAndCones.RationalCones.farkasLemma φ u hu
  obtain ⟨d, hd, zz, hzz⟩ := exists_pos_nat_mul_eq_int c
  have hzz0 : ∀ i, 0 ≤ zz i := fun i => by
    have : (0 : ℚ) ≤ zz i := by rw [hzz]; exact mul_nonneg (by positivity) (hc0 i)
    exact_mod_cast this
  have hid : ∀ y, (d : ℤ) * dotProductHom a y = ∑ i, zz i * φ i y := by
    intro y
    have h := hc y
    have h' : (((d : ℤ) * dotProductHom a y : ℤ) : ℚ) = ((∑ i, zz i * φ i y : ℤ) : ℚ) := by
      push_cast
      simp only [hzz]
      simp only [u, AddMonoidHom.comp_apply, Int.coe_castAddHom] at h
      rw [h, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    exact_mod_cast h'
  let P : Fin r → ℤ := ∑ x : s, zz (true, x) • (x : Fin r → ℤ)
  let N : Fin r → ℤ := ∑ x : s, (if (x : Fin r → ℤ) ∈ U then zz (false, x) • (x : Fin r → ℤ) else 0)
  have hw : d • a + N = P := by
    funext l
    have h := hid (Pi.single l 1)
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, φ, if_true, Bool.false_eq_true, if_false] at h
    simp only [P, N, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
    simp only [dotProductHom_single] at h
    have h3 : ∀ x : s, zz (false, x) * ((if (x : Fin r → ℤ) ∈ U then -dotProductHom (x : Fin r → ℤ) else 0 :
        (Fin r → ℤ) →+ ℤ) (Pi.single l 1)) = -((if (x : Fin r → ℤ) ∈ U then zz (false, x) • (x : Fin r → ℤ)
        else 0) l) := fun x => by
      split_ifs <;> simp [dotProductHom_single]
    simp only [h3, Finset.sum_neg_distrib] at h
    simp only [Pi.mul_apply, Pi.natCast_apply]
    linarith
  let FS := faceSubmonoid Q U h0 hF
  refine ⟨d, hd, P, Q.sum_mem fun x _ => StarSubdivision.zsmul_mem_of_nonneg (hzz0 _) (hs x.2), N, FS.sum_mem fun x _ => ?_, hw⟩
  split_ifs with hx
  · exact StarSubdivision.zsmul_mem_of_nonneg (hzz0 _) (⟨hs x.2, hx⟩ : (x : Fin r → ℤ) ∈ FS)
  · exact FS.zero_mem

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality
