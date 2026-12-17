import Mathlib

namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.CotangentSpaceRank
open IsLocalRing

theorem finrank_cotangentSpace_localization_eq_height {k σ : Type*} [Field k] [Finite σ] (q : Ideal (MvPolynomial σ k)) [q.IsPrime] {c : ℕ}
    (hht : q.height = c) :
    Module.finrank (ResidueField (Localization.AtPrime q)) (CotangentSpace (Localization.AtPrime q)) = c := by
  have hreg : IsRegularLocalRing (Localization.AtPrime q) := IsRegularRing.isRegularLocalRing_localization q
  have hdim := IsLocalization.AtPrime.ringKrullDim_eq_height q (Localization.AtPrime q)
  have := (IsRegularLocalRing.iff_finrank_cotangentSpace (R := Localization.AtPrime q)).1 hreg
  rw [hdim, hht] at this
  exact_mod_cast this

theorem linearIndependent_toCotangent {k σ : Type*} [Field k] [Finite σ] (q : Ideal (MvPolynomial σ k)) [q.IsPrime] {c : ℕ}
    (f : Fin c → MvPolynomial σ k)
    (hind : ∀ (a : Fin c → MvPolynomial σ k) (u : MvPolynomial σ k), u ∉ q →
      u * ∑ i, a i * f i ∈ q ^ 2 → ∀ i, a i ∈ q)
    (hmem : ∀ i, algebraMap _ (Localization.AtPrime q) (f i) ∈ maximalIdeal (Localization.AtPrime q)) :
    LinearIndependent (ResidueField (Localization.AtPrime q))
      (fun i => (maximalIdeal (Localization.AtPrime q)).toCotangent ⟨_, hmem i⟩) := by
  classical
  set R := Localization.AtPrime q
  set vv : Fin c → CotangentSpace R := fun i => (maximalIdeal R).toCotangent ⟨_, hmem i⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  choose r hr using fun i => IsLocalRing.residue_surjective (g i)
  obtain ⟨b, hb'⟩ := IsLocalization.exist_integer_multiples q.primeCompl Finset.univ r
  choose a ha using fun i => hb' i (Finset.mem_univ i)
  let w : maximalIdeal R := ∑ i, algebraMap _ R (a i) • (⟨_, hmem i⟩ : maximalIdeal R)
  have hwv : (w : R) = algebraMap _ R (∑ i, a i * f i) := by
    simp only [w, Submodule.coe_sum, Submodule.coe_smul, map_sum, map_mul, smul_eq_mul]
    rfl
  have e : ∀ i, algebraMap _ R (a i) • vv i = (residue R (algebraMap (MvPolynomial σ k) R (b : MvPolynomial σ k)) * g i) • vv i := by
    intro i
    rw [← algebraMap_smul (ResidueField R) (algebraMap _ R (a i)) (vv i),
      IsLocalRing.ResidueField.algebraMap_eq, ha i, Algebra.smul_def, map_mul, hr i]
  have hw : (maximalIdeal R).toCotangent w = 0 := by
    simp only [w, map_sum, map_smul]
    rw [Finset.sum_congr rfl (fun i _ => e i)]
    simp_rw [mul_smul]
    rw [← Finset.smul_sum, hg, smul_zero]
  rw [Ideal.toCotangent_eq_zero, hwv, ← IsLocalization.AtPrime.map_eq_maximalIdeal q R,
    ← Ideal.map_pow, IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl] at hw
  obtain ⟨m, hm, hm2⟩ := hw
  have hq := hind a m hm hm2
  intro i
  have hb0 : residue R (algebraMap (MvPolynomial σ k) R (b : MvPolynomial σ k)) ≠ 0 := by
    rw [Ne, residue_eq_zero_iff, IsLocalization.AtPrime.to_map_mem_maximal_iff R q _]
    exact b.2
  have h1 : residue R (algebraMap (MvPolynomial σ k) R (b : MvPolynomial σ k)) * g i = 0 := by
    rw [← hr i, ← map_mul, ← Algebra.smul_def, ← ha i, residue_eq_zero_iff,
      IsLocalization.AtPrime.to_map_mem_maximal_iff R q _]
    exact hq i
  exact (mul_eq_zero.1 h1).resolve_left hb0

theorem exists_mul_mem_span_of_height_eq {k σ : Type*} [Field k] [Finite σ] (q : Ideal (MvPolynomial σ k)) [q.IsPrime] {c : ℕ}
    (f : Fin c → MvPolynomial σ k) (hf : ∀ i, f i ∈ q) (hht : q.height = c)
    (hind : ∀ (a : Fin c → MvPolynomial σ k) (u : MvPolynomial σ k), u ∉ q →
      u * ∑ i, a i * f i ∈ q ^ 2 → ∀ i, a i ∈ q) :
    ∀ g ∈ q, ∃ t ∉ q, t * g ∈ Ideal.span (Set.range f) := by
  classical
  have hmem : ∀ i, algebraMap _ (Localization.AtPrime q) (f i) ∈ maximalIdeal (Localization.AtPrime q) :=
    fun i => (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q _).2 (hf i)
  have hli := linearIndependent_toCotangent q f hind hmem
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by rw [finrank_cotangentSpace_localization_eq_height q hht, Fintype.card_fin])
  rw [Set.range_comp' (maximalIdeal (Localization.AtPrime q)).toCotangent
    (fun i => (⟨_, hmem i⟩ : maximalIdeal (Localization.AtPrime q)))] at hspan
  have hs := (IsLocalRing.CotangentSpace.span_image_eq_top_iff).1 hspan
  intro g hg
  have hx : algebraMap _ (Localization.AtPrime q) g ∈ maximalIdeal (Localization.AtPrime q) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q _).2 hg
  have h2 : (⟨_, hx⟩ : maximalIdeal (Localization.AtPrime q)) ∈ Submodule.span (Localization.AtPrime q)
      (Set.range (fun i => (⟨_, hmem i⟩ : maximalIdeal (Localization.AtPrime q)))) := by
    rw [hs]; trivial
  have h3 := Submodule.apply_mem_span_image_of_mem_span (maximalIdeal (Localization.AtPrime q)).subtype h2
  have h4 : algebraMap _ (Localization.AtPrime q) g ∈
      (Ideal.span (Set.range f)).map (algebraMap _ (Localization.AtPrime q)) := by
    rw [Ideal.map_span, show (algebraMap _ (Localization.AtPrime q)) '' Set.range f =
      (maximalIdeal (Localization.AtPrime q)).subtype '' Set.range
        (fun i => (⟨_, hmem i⟩ : maximalIdeal (Localization.AtPrime q))) by
      rw [← Set.range_comp, ← Set.range_comp]; rfl]
    exact h3
  obtain ⟨m, hm, hm2⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (S := Localization.AtPrime q) q.primeCompl _ _).1 h4
  exact ⟨m, hm, hm2⟩

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.CotangentSpaceRank
