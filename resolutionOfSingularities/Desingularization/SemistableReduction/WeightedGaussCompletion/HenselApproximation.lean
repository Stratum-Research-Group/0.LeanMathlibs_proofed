import Desingularization.SemistableReduction.WeightedGaussCompletion.ResiduePolynomial
open Polynomial
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K]

def CoeffsMem (H : Subfield K) (F : K[X]) : Prop := ∀ i, F.coeff i ∈ H

theorem coeffsMem_add {H : Subfield K} {F G : K[X]} (hF : CoeffsMem H F) (hG : CoeffsMem H G) : CoeffsMem H (F + G) :=
  fun i => by rw [coeff_add]; exact H.add_mem (hF i) (hG i)

theorem coeffsMem_sub {H : Subfield K} {F G : K[X]} (hF : CoeffsMem H F) (hG : CoeffsMem H G) : CoeffsMem H (F - G) :=
  fun i => by rw [coeff_sub]; exact H.sub_mem (hF i) (hG i)

theorem coeffsMem_mul {H : Subfield K} {F G : K[X]} (hF : CoeffsMem H F) (hG : CoeffsMem H G) : CoeffsMem H (F * G) :=
  fun i => by rw [coeff_mul]; exact H.sum_mem fun x _ => H.mul_mem (hF _) (hG _)

theorem mem_lifts_of_coeffsMem {H : Subfield K} {F : K[X]} (hF : CoeffsMem H F) : F ∈ lifts H.subtype :=
  (lifts_iff_coeff_lifts F).2 fun n => ⟨⟨_, hF n⟩, rfl⟩

theorem coeffsMem_map_subtype (H : Subfield K) (F : H[X]) : CoeffsMem H (F.map H.subtype) := fun i => by
  rw [coeff_map]; exact (F.coeff i).2

theorem coeffsMem_modByMonic {H : Subfield K} {F G : K[X]} (hF : CoeffsMem H F) (hG : CoeffsMem H G) (hm : G.Monic) :
    CoeffsMem H (F %ₘ G) := by
  obtain ⟨F', hF'⟩ := mem_lifts_of_coeffsMem hF
  obtain ⟨G', hG', -, hm'⟩ := lifts_and_degree_eq_and_monic (mem_lifts_of_coeffsMem hG) hm
  rw [← hF', coe_mapRingHom, ← hG', ← map_modByMonic _ hm']
  exact coeffsMem_map_subtype H _

theorem coeffsMem_divByMonic {H : Subfield K} {F G : K[X]} (hF : CoeffsMem H F) (hG : CoeffsMem H G) (hm : G.Monic) :
    CoeffsMem H (F /ₘ G) := by
  obtain ⟨F', hF'⟩ := mem_lifts_of_coeffsMem hF
  obtain ⟨G', hG', -, hm'⟩ := lifts_and_degree_eq_and_monic (mem_lifts_of_coeffsMem hG) hm
  rw [← hF', coe_mapRingHom, ← hG', ← map_divByMonic _ hm']
  exact coeffsMem_map_subtype H _

theorem exists_coeffNormLe_lt_one (F : K[X]) (h : ∀ i, ‖F.coeff i‖ < 1) : ∃ q, 0 ≤ q ∧ q < 1 ∧ CoeffNormLe F q := by
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image (Finset.range (F.natDegree + 1))
    (fun i => ‖F.coeff i‖) ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
  refine ⟨‖F.coeff i₀‖, norm_nonneg _, h i₀, fun i => ?_⟩
  by_cases hi : i ≤ F.natDegree
  · exact hi₀ i (Finset.mem_range.2 (by omega))
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]; exact norm_nonneg _

noncomputable def henselStep (g a b : K[X]) (x : K[X] × K[X]) : K[X] × K[X] :=
  (x.1 + (b * (g - x.1 * x.2)) %ₘ x.1, x.2 + (a * (g - x.1 * x.2)) %ₘ x.2)

theorem coeffNormLe_one_of_sub {F F₀ : K[X]} {q : ℝ} (hq : q ≤ 1) (h0 : CoeffNormLe F₀ 1) (h : CoeffNormLe (F - F₀) q) : CoeffNormLe F 1 := by
  have : F = F₀ + (F - F₀) := by ring
  rw [this]; exact coeffNormLe_add h0 (coeffNormLe_mono h hq)

structure HenselApproximation (H : Subfield K) (g μ₀ ν₀ : K[X]) (q : ℝ) (n : ℕ) (x : K[X] × K[X]) : Prop where
  m1 : x.1.Monic
  m2 : x.2.Monic
  d1 : x.1.natDegree = μ₀.natDegree
  d2 : x.2.natDegree = ν₀.natDegree
  h1 : CoeffsMem H x.1
  h2 : CoeffsMem H x.2
  s1 : CoeffNormLe (x.1 - μ₀) q
  s2 : CoeffNormLe (x.2 - ν₀) q
  se : CoeffNormLe (g - x.1 * x.2) (q ^ (n + 1))

theorem degree_mul_lt_degree_mul {R μ ν : K[X]} (h : R.degree < μ.degree) (hν : ν ≠ 0) :
    (R * ν).degree < (μ * ν).degree := by
  have hμ0 : μ ≠ 0 := by rintro rfl; rw [degree_zero] at h; exact absurd h (not_lt_bot)
  by_cases hR0 : R = 0
  · rw [hR0, zero_mul, degree_zero]
    exact bot_lt_iff_ne_bot.2 (by rw [Ne, degree_eq_bot]; exact mul_ne_zero hμ0 hν)
  · rw [degree_eq_natDegree (mul_ne_zero hR0 hν), degree_eq_natDegree (mul_ne_zero hμ0 hν),
      natDegree_mul hR0 hν, natDegree_mul hμ0 hν]
    have := natDegree_lt_natDegree hR0 h
    exact_mod_cast (by omega : R.natDegree + ν.natDegree < μ.natDegree + ν.natDegree)

theorem henselStep_spec {H : Subfield K} {g μ₀ ν₀ a b : K[X]} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hg : g.Monic) (hdeg : g.natDegree = μ₀.natDegree + ν₀.natDegree) (hgH : CoeffsMem H g)
    (haH : CoeffsMem H a) (hbH : CoeffsMem H b) (hμ₀ : CoeffNormLe μ₀ 1) (hν₀ : CoeffNormLe ν₀ 1) (ha : CoeffNormLe a 1) (hb : CoeffNormLe b 1)
    (hr : CoeffNormLe (a * μ₀ + b * ν₀ - 1) q) {n : ℕ} {x : K[X] × K[X]} (hx : HenselApproximation H g μ₀ ν₀ q n x) :
    HenselApproximation H g μ₀ ν₀ q (n + 1) (henselStep g a b x) ∧ CoeffNormLe ((henselStep g a b x).1 - x.1) (q ^ (n + 1)) ∧
      CoeffNormLe ((henselStep g a b x).2 - x.2) (q ^ (n + 1)) := by
  obtain ⟨μ, ν⟩ := x
  obtain ⟨m1, m2, d1, d2, h1, h2, s1, s2, se⟩ := hx
  simp only at m1 m2 d1 d2 h1 h2 s1 s2 se
  have hμ1 : CoeffNormLe μ 1 := coeffNormLe_one_of_sub hq1 hμ₀ s1
  have hν1 : CoeffNormLe ν 1 := coeffNormLe_one_of_sub hq1 hν₀ s2
  obtain ⟨e, he⟩ : ∃ e, e = g - μ * ν := ⟨_, rfl⟩
  rw [← he] at se
  have heH : CoeffsMem H e := he ▸ coeffsMem_sub hgH (coeffsMem_mul h1 h2)
  have hqn : 0 ≤ q ^ (n + 1) := pow_nonneg hq0 _
  have hmn : (μ * ν).Monic := m1.mul m2
  have hmnd : (μ * ν).natDegree = g.natDegree := by rw [m1.natDegree_mul m2, d1, d2, hdeg]
  have hed : e.degree < (μ * ν).degree := by
    rcases eq_or_ne e 0 with h0 | h0
    · rw [h0, degree_zero]; exact bot_lt_iff_ne_bot.2 (by rw [Ne, degree_eq_bot]; exact hmn.ne_zero)
    · have := degree_sub_lt (p := g) (q := μ * ν)
        (by rw [degree_eq_natDegree hg.ne_zero, degree_eq_natDegree hmn.ne_zero, hmnd])
        hg.ne_zero (by rw [hg.leadingCoeff, hmn.leadingCoeff])
      rwa [← he, degree_eq_natDegree hg.ne_zero, ← hmnd, ← degree_eq_natDegree hmn.ne_zero] at this
  have hst : henselStep g a b (μ, ν) = (μ + (b * e) %ₘ μ, ν + (a * e) %ₘ ν) := by
    simp only [henselStep, he]
  rw [hst]
  have eq1 := modByMonic_add_div (b * e) μ
  have eq2 := modByMonic_add_div (a * e) ν
  have hRd : ((b * e) %ₘ μ).degree < μ.degree := degree_modByMonic_lt _ m1
  have hSd : ((a * e) %ₘ ν).degree < ν.degree := degree_modByMonic_lt _ m2
  have hRH : CoeffsMem H ((b * e) %ₘ μ) := coeffsMem_modByMonic (coeffsMem_mul hbH heH) h1 m1
  have hSH : CoeffsMem H ((a * e) %ₘ ν) := coeffsMem_modByMonic (coeffsMem_mul haH heH) h2 m2
  generalize (b * e) %ₘ μ = R at eq1 hRd hRH ⊢
  generalize (b * e) /ₘ μ = Q₁ at eq1
  generalize (a * e) %ₘ ν = S at eq2 hSd hSH ⊢
  generalize (a * e) /ₘ ν = Q₂ at eq2
  have hbe : CoeffNormLe (b * e) (q ^ (n + 1)) := by simpa using coeffNormLe_mul hb se
  have hae : CoeffNormLe (a * e) (q ^ (n + 1)) := by simpa using coeffNormLe_mul ha se
  obtain ⟨-, hRs⟩ := coeffNormLe_quotient_and_remainder m1 hμ1 (Q := Q₁) (R := R) (by linear_combination -eq1) hRd hqn hbe
  obtain ⟨-, hSs⟩ := coeffNormLe_quotient_and_remainder m2 hν1 (Q := Q₂) (R := S) (by linear_combination -eq2) hSd hqn hae
  have hrn : CoeffNormLe (a * μ + b * ν - 1) q := by
    have : a * μ + b * ν - 1 = (a * μ₀ + b * ν₀ - 1) + (a * (μ - μ₀) + b * (ν - ν₀)) := by ring
    rw [this]
    exact coeffNormLe_add hr (coeffNormLe_add (by simpa using coeffNormLe_mul ha s1) (by simpa using coeffNormLe_mul hb s2))
  have hkey : e * (a * μ + b * ν - 1) = (Q₁ + Q₂) * (μ * ν) + -(e - (R * ν + S * μ)) := by
    linear_combination (-ν) * eq1 + (-μ) * eq2
  have hDd : (-(e - (R * ν + S * μ))).degree < (μ * ν).degree := by
    rw [degree_neg]
    refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt hed (lt_of_le_of_lt (degree_add_le _ _)
      (max_lt (degree_mul_lt_degree_mul hRd m2.ne_zero) ?_)))
    rw [mul_comm μ ν]; exact degree_mul_lt_degree_mul hSd m1.ne_zero
  obtain ⟨-, hDs⟩ := coeffNormLe_quotient_and_remainder hmn (by simpa using coeffNormLe_mul hμ1 hν1) hkey hDd
    (mul_nonneg hqn hq0) (coeffNormLe_mul se hrn)
  have hq2 : q ^ (n + 1) * q ^ (n + 1) ≤ q ^ (n + 1 + 1) := by
    rw [← pow_add]; exact pow_le_pow_of_le_one hq0 hq1 (by omega)
  have hqq : q ^ (n + 1) ≤ q := pow_le_of_le_one hq0 hq1 (by omega)
  have hResidualEq : g - (μ + R) * (ν + S) = (e - (R * ν + S * μ)) - R * S := by
    rw [he]; ring
  simp only
  refine ⟨⟨m1.add_of_left hRd, m2.add_of_left hSd, (natDegree_add_eq_left_of_degree_lt hRd).trans d1,
    (natDegree_add_eq_left_of_degree_lt hSd).trans d2, coeffsMem_add h1 hRH, coeffsMem_add h2 hSH, ?_, ?_, ?_⟩,
    ?_, ?_⟩
  · rw [show μ + R - μ₀ = (μ - μ₀) + R by ring]; exact coeffNormLe_add s1 (coeffNormLe_mono hRs hqq)
  · rw [show ν + S - ν₀ = (ν - ν₀) + S by ring]; exact coeffNormLe_add s2 (coeffNormLe_mono hSs hqq)
  · rw [hResidualEq]
    have h3 := coeffNormLe_neg hDs
    rw [neg_neg] at h3
    exact coeffNormLe_sub (coeffNormLe_mono h3 (le_of_eq (pow_succ q (n + 1)).symm)) (coeffNormLe_mono (coeffNormLe_mul hRs hSs) hq2)
  · rw [add_sub_cancel_left]; exact hRs
  · rw [add_sub_cancel_left]; exact hSs

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
