import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ResidueMap
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.InitialForms

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.ImmediateOrthogonality

variable {p : ℕ} [hp : Fact p.Prime] {K : Type u} [Field K] [CharP K p] {v : Valuation K ℝ≥0}

theorem isOrthogonal_of_residue [CharP (localizationAway v) p] {b : ℕ} {Y : Fin b → K} (hY : ∀ i, v (Y i) = 1)
    (hO : Orthogonal (initialWeight (localizationAway v)) (powerMap p ⊤) (fun I : Fin b → Fin p => monomial (fun i => restrictScalars v (Y i)) I)) :
    Orthogonal v (powerMap p (⊤ : Subfield K)) (fun I : Fin b → Fin p => monomial Y I) := by
  refine ⟨fun I => (Valuation.ne_zero_iff v).1 (by rw [valuation_monomial v hY I]; exact one_ne_zero),
    fun c hc J => ?_⟩
  obtain ⟨J0, -, hJ0⟩ := Finset.exists_max_image Finset.univ (fun I => v (c I)) Finset.univ_nonempty
  have hm : ∀ I : Fin b → Fin p, v (c I * monomial Y I) = v (c I) := fun I => by
    rw [map_mul, valuation_monomial v hY I, mul_one]
  rw [hm]
  by_cases h0 : c J0 = 0
  · have : v (c J) = 0 := le_antisymm (by simpa [h0] using hJ0 J (Finset.mem_univ _)) zero_le
    rw [this]; exact zero_le
  choose a _ ha using fun I => mem_powers.1 (hc I)
  have ha0 : a J0 ≠ 0 := fun h => h0 (by rw [← ha J0, h, zero_pow hp.out.ne_zero])
  set d : (Fin b → Fin p) → K := fun I => a I / a J0 with hd
  have hcd : ∀ I, c I = c J0 * d I ^ p := fun I => by
    rw [hd, div_pow, ha, ha]; field_simp
  have hd1 : ∀ I, v (d I) ≤ 1 := fun I => by
    have h1 : v (d I) ^ p ≤ 1 := by
      have := hJ0 I (Finset.mem_univ _)
      rw [hcd I, map_mul, map_pow] at this
      have hpos : 0 < v (c J0) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 h0)
      exact le_of_mul_le_mul_left (by simpa using this) hpos
    exact (pow_le_one_iff_of_nonneg zero_le hp.out.ne_zero).1 h1
  set T := ∑ I, d I ^ p * monomial Y I with hT
  have hsum : ∑ I, c I * monomial Y I = c J0 * T := by
    rw [hT, Finset.mul_sum]
    exact Finset.sum_congr rfl fun I _ => by rw [hcd I]; ring
  have hmon1 : ∀ I : Fin b → Fin p, v (monomial Y I) ≤ 1 := fun I => (valuation_monomial v hY I).le
  have hterm : ∀ I, v (d I ^ p * monomial Y I) ≤ 1 := fun I => by
    rw [map_mul, map_pow]; exact mul_le_one' (pow_le_one₀ zero_le (hd1 I)) (hmon1 I)
  have hrsT : restrictScalars v T = ∑ I, restrictScalars v (d I) ^ p * monomial (fun i => restrictScalars v (Y i)) I := by
    rw [hT, residue_sum _ _ fun I _ => hterm I]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [residue_mul (by rw [map_pow]; exact pow_le_one₀ zero_le (hd1 I)) (hmon1 I), residue_pow (hd1 I),
      residue_monomial (fun i => (hY i).le)]
  have hdJ0 : d J0 = 1 := by rw [hd]; exact div_self ha0
  have hw := hO.2 (fun I => restrictScalars v (d I) ^ p) (fun I => pow_mem_powers (S := ⊤) trivial) J0
  rw [← hrsT, hdJ0, residue_one, one_pow, one_mul, weight_of_ne (hO.1 J0)] at hw
  have hT0 : restrictScalars v T ≠ 0 := fun h => by
    rw [h, map_zero] at hw; exact absurd hw (not_le.2 one_pos)
  have hT1 : v T = 1 := valuation_eq_one (Valuation.map_sum_le v fun I _ => hterm I) hT0
  rw [hsum, map_mul, hT1, mul_one]
  exact hJ0 J (Finset.mem_univ _)

lemma isOrthogonal_empty {L : Type u} [Field L] [CharP L p] {w : Valuation L ℝ≥0} (y : Fin 0 → L) :
    Orthogonal w (powerMap p (⊤ : Subfield L)) (fun I : Fin 0 → Fin p => monomial y I) := by
  refine ⟨fun I => by simp [monomial], fun c _ i => ?_⟩
  have : i = default := Subsingleton.elim _ _
  subst this
  rw [Fintype.sum_unique]
  apply le_of_eq
  congr 3 <;> exact Subsingleton.elim _ _

theorem valuation_sum_eq_min {k : Type u} [Field k] [Algebra k K] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] [CharP k p] (N : ℕ)
    (hN : ∀ (m : ℕ) (W : Fin m → K), IsResidueAlgIndependent k v W → m ≤ N) :
    ∃ (b : ℕ) (W : Fin b → K), (∀ i, v (W i) = 1) ∧
      Orthogonal v (powerMap p (⊤ : Subfield K)) (fun I : Fin b → Fin p => monomial W I) ∧
      ∀ u, v u ≤ 1 → ∃ a : (Fin b → Fin p) → K, (∀ I, v (a I) ≤ 1) ∧
        v (u - ∑ I, monomial W I * a I ^ p) < 1 := by
  have := charP_residueField (p := p) v
  choose lf hlf1 hlf2 using fun ξ : localizationAway v => residue_surjective ξ
  have hlift : ∀ {m : ℕ} (z : Fin m → localizationAway v),
      Orthogonal (initialWeight (localizationAway v)) (powerMap p ⊤) (fun I : Fin m → Fin p => monomial z I) →
      (∀ i, v (lf (z i)) = 1) ∧
        Orthogonal v (powerMap p (⊤ : Subfield K)) (fun I : Fin m → Fin p => monomial (fun i => lf (z i)) I) := by
    intro m z hz
    have h1 : ∀ i, v (lf (z i)) = 1 := fun i =>
      valuation_eq_one (hlf1 _) (by rw [hlf2]; exact ne_zero_of_isOrthogonal hz i)
    refine ⟨h1, isOrthogonal_of_residue h1 ?_⟩
    simpa only [hlf2] using hz
  have hB : ∀ (m : ℕ) (z : Fin m → localizationAway v),
      Orthogonal (initialWeight (localizationAway v)) (powerMap p ⊤) (fun I : Fin m → Fin p => monomial z I) → m ≤ N := fun m z hz => by
    obtain ⟨h1, h2⟩ := hlift z hz
    exact hN m _ (algebraicIndependent_residue_of_isOrthogonal (p := p) v h1 h2)
  obtain ⟨b, z, -, -, hOz, hspan⟩ :=
    exists_max_valuation (p := p) N hB N 0 Fin.elim0 (by omega) (isOrthogonal_empty _)
  obtain ⟨h1, h2⟩ := hlift z hOz
  refine ⟨b, fun i => lf (z i), h1, h2, fun u hu => ?_⟩
  obtain ⟨c, hc, hcu⟩ := hspan (restrictScalars v u)
  choose e _ he using fun I => mem_powers.1 (hc I)
  refine ⟨fun I => lf (e I), fun I => hlf1 _, ?_⟩
  have hterm : ∀ I, v (monomial (fun i => lf (z i)) I * lf (e I) ^ p) ≤ 1 := fun I => by
    rw [map_mul, map_pow, valuation_monomial v h1 I, one_mul]; exact pow_le_one₀ zero_le (hlf1 _)
  have hS := Valuation.map_sum_le v fun I (_ : I ∈ Finset.univ) => hterm I
  rw [← residue_eq_zero_iff ((v.map_sub _ _).trans (max_le hu hS)), residue_sub hu hS, hcu,
    residue_sum _ _ fun I _ => hterm I, sub_eq_zero]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [residue_mul ((valuation_monomial v h1 I).le) (by rw [map_pow]; exact pow_le_one₀ zero_le (hlf1 _)),
    residue_pow (hlf1 _), hlf2, residue_monomial (fun i => (h1 i).le), ← he I, mul_comm]
  simp only [hlf2]

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.InitialForms
