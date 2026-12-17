import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RationalCastLattice
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality
open Desingularization.LogResolution.BirationalAlgebra.ToricFans Desingularization.CommutativeAlgebraAndCones.RationalCones

section
variable {r : ℕ}

def IsSeparatingFunctional (s : Finset (Fin r → ℤ)) (U : Set (Fin r → ℤ)) (a : Fin r → ℤ) (lam : (Fin r → ℤ) →+ ℤ) : Prop :=
  (∀ g ∈ s, 0 ≤ lam g) ∧ (∀ g ∈ s, g ∈ U → lam g = 0) ∧ lam a < 0

def vanishingGenerators (s : Finset (Fin r → ℤ)) (lam : (Fin r → ℤ) →+ ℤ) : Finset (Fin r → ℤ) := s.filter (fun g => lam g = 0)

def ratLinearExtension (lam : (Fin r → ℤ) →+ ℤ) : (Fin r → ℚ) →ₗ[ℚ] ℚ := StarSubdivision.linearExtension ((Int.castAddHom ℚ).comp lam)

theorem ratLinearExtension_castToRat (lam : (Fin r → ℤ) →+ ℤ) (x : Fin r → ℤ) : ratLinearExtension lam (castToRat x) = lam x := by
  unfold ratLinearExtension castToRat
  rw [StarSubdivision.linearExtension_intCast]; simp

theorem castToRat_eq_sum_single (x : Fin r → ℤ) : castToRat x = ∑ l, (x l : ℚ) • castToRat (Pi.single l 1) := by
  funext m
  simp [castToRat, Finset.sum_apply, Pi.single_apply]

theorem exists_int_functional_eq_nat_mul (L : (Fin r → ℚ) →ₗ[ℚ] ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ lam : (Fin r → ℤ) →+ ℤ, ∀ x, (lam x : ℚ) = D * L (castToRat x) := by
  obtain ⟨D, hD, z, hz⟩ := exists_pos_nat_mul_eq_int (fun l => L (castToRat (Pi.single l 1)))
  refine ⟨D, hD, dotProductHom z, fun x => ?_⟩
  rw [dotProductHom_apply, castToRat_eq_sum_single x, map_sum]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hz, map_smul, smul_eq_mul]; ring

theorem exists_isSeparatingFunctional_card_vanishingGenerators_lt {s : Finset (Fin r → ℤ)} {U : Set (Fin r → ℤ)} {a : Fin r → ℤ}
    (hgen : Submodule.span ℚ (castToRat '' (s : Set (Fin r → ℤ))) = ⊤) {lam : (Fin r → ℤ) →+ ℤ}
    (hlam : IsSeparatingFunctional s U a lam) {y : Fin r → ℚ} (hy : ratLinearExtension lam y = 0)
    (hyZ : y ∉ Submodule.span ℚ (castToRat '' (vanishingGenerators s lam : Set (Fin r → ℤ)))) :
    ∃ lam', IsSeparatingFunctional s U a lam' ∧ (vanishingGenerators s lam).card < (vanishingGenerators s lam').card := by
  classical
  set Z := vanishingGenerators s lam with hZdef
  set W := Submodule.span ℚ (castToRat '' (Z : Set (Fin r → ℤ)) ∪ {castToRat a}) with hWdef
  have hZW : ∀ z ∈ Z, castToRat z ∈ W := fun z hz => Submodule.subset_span (Or.inl ⟨z, hz, rfl⟩)
  have haW : castToRat a ∈ W := Submodule.subset_span (Or.inr rfl)
  have hZk : Submodule.span ℚ (castToRat '' (Z : Set (Fin r → ℤ))) ≤ LinearMap.ker (ratLinearExtension lam) := by
    rw [Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ratLinearExtension_castToRat]
    exact_mod_cast (Finset.mem_filter.1 hz).2
  have ha0 : (lam a : ℚ) ≠ 0 := by exact_mod_cast hlam.2.2.ne
  obtain ⟨g, hgs, hgW⟩ : ∃ g ∈ s, castToRat g ∉ W := by
    by_contra hall
    push Not at hall
    have htop : W = ⊤ := by
      rw [eq_top_iff, ← hgen]
      exact Submodule.span_le.2 (by rintro _ ⟨g, hg, rfl⟩; exact hall g hg)
    have hyW : y ∈ W := htop ▸ Submodule.mem_top
    rw [hWdef, Submodule.span_union, Submodule.mem_sup] at hyW
    obtain ⟨w0, hw0, w1, hw1, rfl⟩ := hyW
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hw1
    have hw0k : ratLinearExtension lam w0 = 0 := hZk hw0
    rw [map_add, hw0k, map_smul, ratLinearExtension_castToRat, zero_add, smul_eq_mul] at hy
    have ht : t = 0 := by
      rcases mul_eq_zero.1 hy with h | h
      · exact h
      · exact absurd h ha0
    apply hyZ
    rw [ht, zero_smul, add_zero]; exact hw0
  obtain ⟨f, hfg, hfW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hgW inferInstance
  have hf0 : ∀ w ∈ W, f w = 0 := fun w hw => by
    have := (LinearMap.le_ker_iff_map (f := f) (p := W)).2 hfW hw
    simpa using this
  let ν : (Fin r → ℚ) →ₗ[ℚ] ℚ := if f (castToRat g) < 0 then f else -f
  have hνg : ν (castToRat g) < 0 := by
    simp only [ν]; split_ifs with h
    · exact h
    · simp only [LinearMap.neg_apply]
      rcases lt_or_gt_of_ne hfg with h' | h'
      · exact absurd h' h
      · linarith
  have hν0 : ∀ w ∈ W, ν w = 0 := fun w hw => by
    simp only [ν]; split_ifs
    · exact hf0 w hw
    · simp [hf0 w hw]
  let T := s.filter (fun h => ν (castToRat h) < 0)
  have hgT : g ∈ T := Finset.mem_filter.2 ⟨hgs, hνg⟩
  have hTpos : ∀ h ∈ T, 0 < lam h := fun h hT => by
    have hh := Finset.mem_filter.1 hT
    rcases lt_or_eq_of_le (hlam.1 h hh.1) with hp | hp
    · exact hp
    · exfalso
      have : h ∈ Z := Finset.mem_filter.2 ⟨hh.1, hp.symm⟩
      have := hν0 _ (hZW h this)
      linarith [hh.2]
  obtain ⟨hs₀, hsT, hmin⟩ := T.exists_min_image (fun h => (lam h : ℚ) / (-ν (castToRat h))) ⟨g, hgT⟩
  set t := (lam hs₀ : ℚ) / (-ν (castToRat hs₀)) with htdef
  have hνs : ν (castToRat hs₀) < 0 := (Finset.mem_filter.1 hsT).2
  have ht0 : 0 ≤ t := div_nonneg (by exact_mod_cast (hTpos hs₀ hsT).le) (by linarith)
  obtain ⟨D, hD, lam', hlam'⟩ := exists_int_functional_eq_nat_mul (ratLinearExtension lam + t • ν)
  have key : ∀ x, (lam' x : ℚ) = D * (lam x + t * ν (castToRat x)) := fun x => by
    rw [hlam']; simp [ratLinearExtension_castToRat]
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have hzero : ∀ x ∈ Z, lam' x = 0 := fun x hx => by
    have h1 : (lam x : ℚ) = 0 := by exact_mod_cast (Finset.mem_filter.1 hx).2
    have h2 := hν0 _ (hZW x hx)
    have : (lam' x : ℚ) = 0 := by rw [key, h1, h2]; ring
    exact_mod_cast this
  have hs₀z : (lam' hs₀ : ℚ) = 0 := by
    have hne := hνs.ne
    rw [key, htdef]; field_simp; ring
  refine ⟨lam', ⟨fun h hh => ?_, fun h hh hU => hzero h (Finset.mem_filter.2 ⟨hh, hlam.2.1 h hh hU⟩), ?_⟩, ?_⟩
  · have : (0 : ℚ) ≤ lam' h := by
      rw [key]
      apply mul_nonneg hDq.le
      by_cases hν : ν (castToRat h) < 0
      · have hm := hmin h (Finset.mem_filter.2 ⟨hh, hν⟩)
        rw [le_div_iff₀ (by linarith)] at hm
        linarith
      · push Not at hν
        have := hlam.1 h hh
        have : (0 : ℚ) ≤ lam h := by exact_mod_cast this
        nlinarith
    exact_mod_cast this
  · have : (lam' a : ℚ) < 0 := by
      rw [key, hν0 _ haW, mul_zero, add_zero]
      have : (lam a : ℚ) < 0 := by exact_mod_cast hlam.2.2
      nlinarith
    exact_mod_cast this
  · apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨hs₀, Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hsT).1, by exact_mod_cast hs₀z⟩, fun hZ => ?_⟩
      have := (Finset.mem_filter.1 hZ).2
      have := hTpos hs₀ hsT
      omega
    · intro x hx
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, hzero x hx⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality
