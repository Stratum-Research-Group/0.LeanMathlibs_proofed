import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.SeriesPoleLocalHenselization
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.CoordinateIdealExtension
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem sub_sum_range_eq_pow_mul_div_pow {z aj s : Ω} {d : ℕ → Ω} (hsum : HasSum (fun e => d e * (z * aj) ^ e) s) (E : ℕ) :
    s - ∑ e ∈ Finset.range E, d e * (z * aj) ^ e =
      z ^ E * ((s - ∑ e ∈ Finset.range E, d e * (z * aj) ^ e) / z ^ E) := by
  by_cases hz : z = 0
  · rcases E with _ | E
    · simp
    · have h1 : HasSum (fun e => d e * (z * aj) ^ e) (d 0) := by
        have := hasSum_single (f := fun e => d e * (z * aj) ^ e) 0 (fun e he => by
          simp [hz, zero_pow he])
        simpa using this
      have hs : s = d 0 := hsum.unique h1
      have hS : ∑ e ∈ Finset.range (E + 1), d e * (z * aj) ^ e = d 0 := by
        rw [Finset.sum_eq_single 0 (fun e _ he => by simp [hz, zero_pow he]) (fun h => absurd
          (Finset.mem_range.2 (Nat.succ_pos E)) h)]
        simp
      rw [hs, hS, sub_self, zero_div, mul_zero]
  · rw [mul_div_cancel₀ _ (pow_ne_zero _ hz)]

theorem coeff_sum_C_mul_X_pow_single {R : Type*} [CommRing R] {N : ℕ} (j : Fin N) (g : ℕ → R) (E e0 : ℕ) (he : e0 < E) :
    (∑ e ∈ Finset.range E, MvPolynomial.C (g e) * (X j : MvPolynomial (Fin N) R) ^ e).coeff
      (Finsupp.single j e0) = g e0 := by
  classical
  rw [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single e0]
  · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow, if_pos rfl, mul_one]
  · intro e _ hne
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow, if_neg, mul_zero]
    intro h
    exact hne (Finsupp.single_injective j h)
  · intro h; exact absurd (Finset.mem_range.2 he) h

theorem norm_map_scaledCoeff_le_norm_map [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k] (hB : LargeField k Ω) (C : MonomialChart (normValuation Ω) L) {N : ℕ}
    {a : Fin N → Ω} (j : Fin N) (hGa : IsGaussTuple (normValuation Ω) L.val a 1) {z : Ω} (hz : z ∈ C.R) (hz1 : ‖z‖ < 1)
    {d : ℕ → Ω} {s : Ω} (hd : ∀ e, d e ∈ C.R) (hsum : HasSum (fun e => d e * (z * a j) ^ e) s)
    (htail : ∀ E, (s - ∑ e ∈ Finset.range E, d e * (z * a j) ^ e) / z ^ E ∈
      localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a)))
    {ν x : Ω} (hν : ν ∈ C.R) (hx : x ∈ C.R)
    (hF : s / (ν * x) ∈ localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a)))
    (hg : ∀ e, z ^ e * d e / ν ∈ C.R) (Q : C.R →ₐ[k] Ω) (hQ : ∀ f : C.R, ‖Q f - f‖ < 1)
    (hQν : Q ⟨ν, hν⟩ ≠ 0) (hQx : Q ⟨x, hx⟩ ≠ 0) (e0 : ℕ) :
    ‖Q ⟨z ^ e0 * d e0 / ν, hg e0⟩‖ ≤ ‖Q ⟨x, hx⟩‖ := by
  classical
  have hw := normValuation_algebraMap_eq_one_of_largeField hB
  obtain ⟨M, hM, hQM⟩ := exists_intermediateField_trdeg_finite_containing_range C Q hQ
  obtain ⟨b, hb⟩ := hB.gauss M hM N (fun _ => 1) (fun _ => one_pos)
  obtain ⟨S, hRS, hSe, haS, π, hπ1, hπR, hπa⟩ := exists_algHom_localHenselization_extending hw C hGa Q hQ M hQM hb
  have memS : ∀ y ∈ localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a)), y ∈ S := fun y hy => by
    rw [← SetLike.mem_coe, hSe]; exact hy
  have hν0 : ν ≠ 0 := fun h0 => hQν (by
    have : (⟨ν, hν⟩ : C.R) = 0 := Subtype.ext h0
    rw [this, map_zero])
  have hx0 : x ≠ 0 := fun h0 => hQx (by
    have : (⟨x, hx⟩ : C.R) = 0 := Subtype.ext h0
    rw [this, map_zero])
  set Zq := Q ⟨z, hz⟩ with hZq
  set A := Q ⟨ν, hν⟩ with hA
  set Xq := Q ⟨x, hx⟩ with hXq
  have hZ : ‖Zq‖ < 1 := norm_lt_one_of_norm_sub_lt_one hz1 (hQ _)
  have hpos : 0 < ‖A‖ * ‖Xq‖ := mul_pos (norm_pos_iff.2 hQν) (norm_pos_iff.2 hQx)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos hZ
  set E := max n (e0 + 1) with hE
  have hZE : ‖Zq‖ ^ E < ‖A‖ * ‖Xq‖ :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (norm_nonneg _) hZ.le (le_max_left _ _)) hn
  let FS : S := ⟨s / (ν * x), memS _ hF⟩
  let TS : S := ⟨(s - ∑ e ∈ Finset.range E, d e * (z * a j) ^ e) / z ^ E, memS _ (htail E)⟩
  let aS : S := ⟨a j, haS j⟩
  have e1 : FS * Subalgebra.inclusion hRS ⟨ν, hν⟩ * Subalgebra.inclusion hRS ⟨x, hx⟩ =
      ∑ e ∈ Finset.range E, Subalgebra.inclusion hRS ⟨d e, hd e⟩ * (Subalgebra.inclusion hRS ⟨z, hz⟩ * aS) ^ e + Subalgebra.inclusion hRS ⟨z, hz⟩ ^ E * TS := by
    apply Subtype.ext
    push_cast
    have ht := sub_sum_range_eq_pow_mul_div_pow hsum E
    change s / (ν * x) * ν * x = ∑ e ∈ Finset.range E, d e * (z * a j) ^ e +
      z ^ E * ((s - ∑ e ∈ Finset.range E, d e * (z * a j) ^ e) / z ^ E)
    rw [← ht]
    field_simp
    ring
  have e2 := congrArg π e1
  simp only [map_mul, map_add, map_sum, map_pow, hπR] at e2
  rw [hπa j aS rfl] at e2
  have hge : ∀ e, Q ⟨d e, hd e⟩ * (Zq * b j) ^ e = A * (Q ⟨z ^ e * d e / ν, hg e⟩ * b j ^ e) := by
    intro e
    have em : (⟨z, hz⟩ : C.R) ^ e * ⟨d e, hd e⟩ = ⟨z ^ e * d e / ν, hg e⟩ * ⟨ν, hν⟩ :=
      Subtype.ext (by
        change z ^ e * d e = z ^ e * d e / ν * ν
        rw [div_mul_cancel₀ _ hν0])
    have := congrArg Q em
    rw [map_mul, map_mul, map_pow] at this
    rw [mul_pow]
    linear_combination (b j ^ e) * this
  try rw [← hZq] at e2
  try rw [← hA] at e2
  try rw [← hXq] at e2
  simp only [hge] at e2
  rw [← Finset.mul_sum] at e2
  set Sg := ∑ e ∈ Finset.range E, Q ⟨z ^ e * d e / ν, hg e⟩ * b j ^ e with hSg
  have e3 : A * Sg = π FS * A * Xq - Zq ^ E * π TS := by rw [e2]; ring
  have hb1 : ‖A‖ * ‖Sg‖ ≤ ‖A‖ * ‖Xq‖ := by
    rw [← norm_mul, e3]
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_mul]
      have := hπ1 FS
      calc ‖π FS‖ * ‖A‖ * ‖Xq‖ ≤ 1 * ‖A‖ * ‖Xq‖ := by gcongr
        _ = ‖A‖ * ‖Xq‖ := by ring
    · rw [norm_neg, norm_mul, norm_pow]
      have := hπ1 TS
      calc ‖Zq‖ ^ E * ‖π TS‖ ≤ ‖Zq‖ ^ E * 1 := by gcongr
        _ ≤ ‖A‖ * ‖Xq‖ := by rw [mul_one]; exact hZE.le
  have hSgX : ‖Sg‖ ≤ ‖Xq‖ := le_of_mul_le_mul_left hb1 (norm_pos_iff.2 hQν)
  let p : MvPolynomial (Fin N) C.R :=
    ∑ e ∈ Finset.range E, MvPolynomial.C (⟨z ^ e * d e / ν, hg e⟩ : C.R) * X j ^ e
  have hp : eval₂ (Q : C.R →+* Ω) b p = Sg := by
    simp [p, hSg, MvPolynomial.eval₂_sum]
  have hc := coeff_sum_C_mul_X_pow_single j (fun e => (⟨z ^ e * d e / ν, hg e⟩ : C.R)) E e0
    (lt_of_lt_of_le (Nat.lt_succ_self e0) (le_max_right _ _))
  have hG := norm_coeff_le_norm_eval₂_of_isGaussTuple C.R M hb Q hQM p (Finsupp.single j e0)
  rw [hp] at hG
  change ‖Q (p.coeff (Finsupp.single j e0))‖ ≤ ‖Sg‖ at hG
  have hc' : p.coeff (Finsupp.single j e0) = ⟨z ^ e0 * d e0 / ν, hg e0⟩ := hc
  rw [hc'] at hG
  exact hG.trans hSgX

end Desingularization.SemistableReduction.FormalFlows.CoordinateIdealExtension
