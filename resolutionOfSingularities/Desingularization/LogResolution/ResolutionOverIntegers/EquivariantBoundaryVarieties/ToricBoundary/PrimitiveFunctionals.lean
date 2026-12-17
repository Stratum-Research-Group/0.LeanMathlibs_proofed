import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SeparatingFunctionals
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality
open Desingularization.LogResolution.BirationalAlgebra.ToricFans Desingularization.CommutativeAlgebraAndCones.RationalCones

section
variable {r : ℕ}

theorem span_castToRat_eq_top_of_closure_eq_top {Q : AddSubmonoid (Fin r → ℤ)} {s : Finset (Fin r → ℤ)}
    (hs : AddSubmonoid.closure (s : Set (Fin r → ℤ)) = Q) (hgp : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) :
    Submodule.span ℚ (castToRat '' (s : Set (Fin r → ℤ))) = ⊤ := by
  have h0 : castToRat (0 : Fin r → ℤ) = 0 := by funext l; simp [castToRat]
  have hint : ∀ x : Fin r → ℤ, castToRat x ∈ Submodule.span ℚ (castToRat '' (s : Set (Fin r → ℤ))) := by
    intro x
    have hx : x ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := by rw [hgp]; exact AddSubgroup.mem_top x
    induction hx using AddSubgroup.closure_induction with
    | mem q hq =>
      rw [← hs] at hq
      induction hq using AddSubmonoid.closure_induction with
      | mem g hg => exact Submodule.subset_span ⟨g, hg, rfl⟩
      | zero => rw [h0]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [castToRat_add]; exact Submodule.add_mem _ ha hb
    | zero => rw [h0]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [castToRat_add]; exact Submodule.add_mem _ ha hb
    | neg a _ ha => rw [castToRat_neg]; exact Submodule.neg_mem _ ha
  rw [eq_top_iff]
  intro y _
  have hy : y = ∑ l, y l • castToRat (Pi.single l 1) := by
    funext m; simp [castToRat, Finset.sum_apply, Pi.single_apply]
  rw [hy]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hint _)

theorem exists_add_nsmul_sum_mem_of_nonneg {Q : AddSubmonoid (Fin r → ℤ)} (hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q)
    {s : Finset (Fin r → ℤ)} (hsQ : ↑s ⊆ (Q : Set (Fin r → ℤ))) {lam : (Fin r → ℤ) →+ ℤ}
    {Z : Finset (Fin r → ℤ)} (hZs : Z ⊆ s) (hZ0 : ∀ z ∈ Z, lam z = 0)
    (hspan : ∀ y, ratLinearExtension lam y = 0 → y ∈ Submodule.span ℚ (castToRat '' (Z : Set (Fin r → ℤ))))
    {g₀ : Fin r → ℤ} (hg₀s : g₀ ∈ s) (hg₀ : 0 < lam g₀) (x : Fin r → ℤ) (hx : 0 ≤ lam x) :
    ∃ N : ℕ, x + N • (∑ z ∈ Z, z) ∈ Q := by
  classical
  have hg₀q : (0 : ℚ) < lam g₀ := by exact_mod_cast hg₀
  set t : ℚ := (lam x : ℚ) / lam g₀ with htdef
  have ht : 0 ≤ t := div_nonneg (by exact_mod_cast hx) hg₀q.le
  set y := castToRat x - t • castToRat g₀ with hydef
  have hy : ratLinearExtension lam y = 0 := by
    rw [hydef, map_sub, map_smul, ratLinearExtension_castToRat, ratLinearExtension_castToRat, smul_eq_mul, htdef]
    field_simp; ring
  have hyZ := hspan y hy
  rw [← Finset.coe_image] at hyZ
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hyZ
  rw [Finset.sum_image (fun a _ b _ h => castToRat_injective h)] at hf
  set N : ℕ := ⌈∑ z ∈ Z, |f (castToRat z)|⌉₊ with hNdef
  have hN : ∀ z ∈ Z, 0 ≤ f (castToRat z) + N := fun z hz => by
    have h1 : |f (castToRat z)| ≤ ∑ z ∈ Z, |f (castToRat z)| :=
      Finset.single_le_sum (f := fun z => |f (castToRat z)|) (fun _ _ => abs_nonneg _) hz
    have h2 := Nat.le_ceil (∑ z ∈ Z, |f (castToRat z)|)
    have h3 := neg_abs_le (f (castToRat z))
    rw [← hNdef] at h2
    linarith
  have hg₀Z : g₀ ∉ Z := fun h => by have := hZ0 g₀ h; omega
  refine ⟨N, mem_of_castToRat_eq_nonneg_sum hsat (insert g₀ Z) ?_ (fun h => if h = g₀ then t else f (castToRat h) + N) ?_ ?_⟩
  · intro h hh
    rcases Finset.mem_insert.1 hh with rfl | hh
    · exact hsQ hg₀s
    · exact hsQ (hZs hh)
  · intro h hh
    rcases Finset.mem_insert.1 hh with rfl | hh
    · simp [ht]
    · rw [if_neg (fun e : h = g₀ => hg₀Z (e ▸ hh))]; exact hN h hh
  · rw [Finset.sum_insert hg₀Z, if_pos rfl, castToRat_add, castToRat_nsmul, castToRat_sum]
    have : ∑ h ∈ Z, (if h = g₀ then t else f (castToRat h) + N) • castToRat h =
        ∑ h ∈ Z, f (castToRat h) • castToRat h + (N : ℚ) • ∑ h ∈ Z, castToRat h := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h hh => ?_
      rw [if_neg (fun e : h = g₀ => hg₀Z (e ▸ hh)), add_smul]
    rw [this, hf, hydef]
    abel

theorem exists_eq_mul_primitive_of_exists_pos (lam : (Fin r → ℤ) →+ ℤ) (hpos : ∃ x, 0 < lam x) :
    ∃ ψ : (Fin r → ℤ) →+ ℤ, ∃ d : ℤ, 0 < d ∧ (∀ x, lam x = d * ψ x) ∧ ∃ x, ψ x = 1 := by
  classical
  have hP : ∃ n : ℕ, 0 < n ∧ ∃ x, lam x = n := by
    obtain ⟨x, hx⟩ := hpos
    exact ⟨(lam x).toNat, by omega, x, by omega⟩
  set d := Nat.find hP with hd
  obtain ⟨hd0, xd, hxd⟩ := Nat.find_spec hP
  rw [← hd] at hd0 hxd
  have hdiv : ∀ x, (d : ℤ) ∣ lam x := by
    intro x
    set q := lam x / d
    have hrem : lam (x - q • xd) = lam x % d := by
      rw [map_sub, map_zsmul, hxd, smul_eq_mul, Int.emod_def]; ring
    have h0 : 0 ≤ lam x % d := Int.emod_nonneg _ (by omega)
    have h1 : lam x % d < d := Int.emod_lt_of_pos _ (by omega)
    rcases eq_or_lt_of_le h0 with h | h
    · exact Int.dvd_of_emod_eq_zero h.symm
    · exfalso
      have := Nat.find_min' hP (m := (lam x % d).toNat) ⟨by omega, x - q • xd, by rw [hrem]; omega⟩
      rw [← hd] at this
      omega
  let ψ : (Fin r → ℤ) →+ ℤ := AddMonoidHom.mk' (fun x => lam x / d) (fun x y => by
    rw [map_add]; exact Int.add_ediv_of_dvd_left (hdiv x))
  refine ⟨ψ, d, by omega, fun x => ?_, xd, ?_⟩
  · show lam x = d * (lam x / d)
    exact (Int.mul_ediv_cancel' (hdiv x)).symm
  · show lam xd / d = 1
    rw [hxd]; exact Int.ediv_self (by omega)

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality
