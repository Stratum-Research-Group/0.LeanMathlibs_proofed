import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.FormRatios.FormRatio
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.RootAdjunction
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableModels.ValuationRoot
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.SemistableModel
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.ChartExpansion
open Desingularization.SemistableReduction.RegularModels.LocalUniformization
open Desingularization.SemistableReduction.RegularModels.ChartExpansion.ChartReduction hiding exists_valuation_root
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.SemistableModel.ValuationRoots

def semistableReductionData (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ) : Prop :=
  ∀ (l : IntermediateField k Ω) (U c a0 : Ω) (j : ℕ) (ψ : Finset (Polynomial Ω)), LocalUniformizationAbove w l → Desingularization.SemistableReduction.RegularModels.ChartExpansion.StandardForm w l U → LeadingTermNeZero ψ →
    CoefficientFamily l ψ → 0 < j → c ∈ l → (∀ b ∈ l, w b ≠ w (U - c)) → (c = 0 ∨ (w c = w U ∧ w (U - c) < w U)) →
    a0 ∈ l → w ((U - c) ^ p ^ j - a0) < dist w U l ^ p ^ j →
    LiesBelow k Ω w l (fun _ d => p * d ≤ listPotential w l U ψ) →
    OutsidePrimeLocus w l U ψ fun _ C => MemValueSet w C ((U - c) ^ p ^ j - a0) (dist w U l ^ p ^ j) ∧ (c = 0 → C.monomial U)

theorem exists_semistableReduction {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    {p : ℕ} [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] [Fact p.Prime] [IsAlgClosed k] (_hw : ValuedFieldExtensions.trivialValuation k Ω w) (hS : ValuationCharts.IsStandardChart k Ω w)
    (hX : TorusCoordinates k Ω w) (hE : Expansion k Ω w) (hP : ExpansionComparison k Ω w p) (hRec : ExpansionRecursion k Ω w p)
    (hN : RefinedStandardForm k Ω w) (hU : ExpansionDescentCondition k Ω w) (hR : IsRefinement k Ω w) : semistableReductionData k Ω w p := by
  classical
  have hp := (Fact.out : p.Prime)
  intro l U c a0 j ψ hLocalUniformization hSt hψ hCf hj hcl hc0 hcc ha0l hAlt hBelow K hK A hA Ψ hΨ
  subst hK
  have hc0l := hcl
  obtain ⟨hmin, hdist⟩ := dist_eq hc0l hc0
  have hU1 := valuation_unit_lt_one hc0l hc0 hSt
  obtain ⟨hl, hUt, hRS, -⟩ := hSt
  rw [hdist] at hAlt ⊢
  set u := U - c with hu
  set q := p ^ j with hq
  have hut : Transcendental l u := PotentialDecrease.transcendental_sub hUt hcl
  have hu0 : u ≠ 0 := fun h => hut (h ▸ isAlgebraic_zero)
  have hwu : w u = w (U - c) := rfl
  have hwu1 : w u < 1 := by
    rcases hcc with h | h
    · rw [hu, h, sub_zero]; exact hU1
    · exact h.2.trans hU1
  have hq0 : 0 < q := pow_pos hp.pos j
  have hwa0 : w a0 = w u ^ q := by
    have : a0 = u ^ q - (u ^ q - a0) := by ring
    rw [this, Valuation.map_sub_eq_of_lt_left _ (by rw [map_pow, hwu]; exact hAlt), map_pow]
  have hwu0 : 0 < w u := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hu0)
  have ha00 : a0 ≠ 0 := by
    intro h; rw [h, map_zero] at hwa0; exact (pow_pos hwu0 q).ne' hwa0.symm
  have hnov : ∀ b ∈ l, w b ≠ w u := fun b hb h => hc0 b hb (h.trans hwu)
  obtain ⟨g1, hg1, h1, hh1, hcgh⟩ := (hA.2.2 c).1 hcl
  obtain ⟨hd, hdA, hd0, hcd⟩ : ∃ hd ∈ A, hd ≠ 0 ∧ c * hd ∈ A := by
    by_cases h0 : h1 = 0
    · refine ⟨1, one_mem _, one_ne_zero, ?_⟩
      rw [hcgh, h0, div_zero, zero_mul]; exact zero_mem _
    · refine ⟨h1, hh1, h0, ?_⟩
      rw [hcgh, div_mul_cancel₀ _ h0]; exact hg1
  have hAl : ∀ f ∈ A, f ∈ l := fun f hf => (hA.2.2 f).2 ⟨f, hf, 1, one_mem _, by simp⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = taylorCoefficients c ψ := ⟨_, rfl⟩
  have hmemΦ : ∀ φ, φ ∈ Φ ↔ ∃ P ∈ ψ, taylor c P = φ := fun φ => by
    rw [hΦ]; unfold taylorCoefficients; exact Finset.mem_image
  have hΦ0 : ∀ φ ∈ Φ, φ ≠ 0 := by
    intro φ hφ
    obtain ⟨P, hP, rfl⟩ := (hmemΦ φ).1 hφ
    rw [Ne, taylor_eq_zero]; exact hψ P hP
  have hΦcf : ∀ φ ∈ Φ, ∀ n, φ.coeff n ∈ l := by
    intro φ hφ n
    obtain ⟨P, hP, rfl⟩ := (hmemΦ φ).1 hφ
    exact taylor_coeff_mem l P (hCf P hP) hcl n
  have hΦeval : ∀ P, (taylor c P).eval u = P.eval U := fun P => by rw [taylor_eval, hu, sub_add_cancel]
  have hψU : ∀ P ∈ ψ, P.eval U ≠ 0 := fun P hP h0 =>
    hUt (PotentialDecrease.isIntegral_root (hψ P hP) (hCf P hP) ((mem_roots (hψ P hP)).2 h0)).isAlgebraic
  let Ψ0 := (insert c (insert hd (insert a0 (Ψ ∪ Φ.biUnion fun φ => φ.coeffs)))).filter (· ≠ 0)
  have hΨ0 : ∀ b ∈ Ψ0, b ∈ l ∧ b ≠ 0 := by
    intro b hb
    obtain ⟨hb, hb0⟩ := Finset.mem_filter.1 hb
    refine ⟨?_, hb0⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact hcl
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact hAl _ hdA
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact ha0l
    rcases Finset.mem_union.1 hb with hb | hb
    · exact (hΨ b hb).1
    · obtain ⟨φ, hφ, hb⟩ := Finset.mem_biUnion.1 hb
      obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hb
      exact hΦcf φ hφ n
  obtain ⟨S, hSden, hSsees⟩ := hLocalUniformization _ hA Ψ0 hΨ0
  have hMonomial : ∀ b, b ≠ 0 → b ∈ insert c (insert hd (insert a0 (Ψ ∪ Φ.biUnion fun φ => φ.coeffs))) → S.monomial b :=
    fun b hb0 hb => (hSsees b (Finset.mem_filter.2 ⟨hb, hb0⟩)).1
  have hxS0 : ∀ i, S.x i ≠ 0 := fun i => S.x_ne_zero i
  have hmono : ∀ (φ : Polynomial Ω) (n : ℕ), ∃ (γ : k) (v : Ω) (b : Fin S.r → ℤ), φ ∈ Φ → φ.coeff n ≠ 0 →
      γ ≠ 0 ∧ v ∈ S.R ∧ w v = 1 ∧ φ.coeff n = v * (algebraMap k Ω γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x b) := by
    intro φ n
    by_cases h : φ ∈ Φ ∧ φ.coeff n ≠ 0
    · obtain ⟨γ, hγ, v, hv, hv1, b, hb⟩ := hMonomial _ h.2 (by
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion]
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨φ, h.1, coeff_mem_coeffs h.2⟩))))
      exact ⟨γ, v, b, fun _ _ => ⟨hγ, hv, hv1, by rw [hb, Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial]; ring⟩⟩
    · exact ⟨1, 1, 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose γf vf af hmf using hmono
  have hdomx : ∀ φ : Polynomial Ω, ∃ j0 : ℕ, φ ∈ Φ → j0 ∈ φ.support ∧
      ∀ n ∈ φ.support, w (φ.coeff n * u ^ n) ≤ w (φ.coeff j0 * u ^ j0) := by
    intro φ
    by_cases hφ : φ ∈ Φ
    · obtain ⟨j0, hj0, hdom⟩ := Finset.exists_max_image φ.support (fun n => w (φ.coeff n * u ^ n))
        (Polynomial.support_nonempty.2 (hΦ0 φ hφ))
      exact ⟨j0, fun _ => ⟨hj0, hdom⟩⟩
    · exact ⟨0, fun h => absurd h hφ⟩
  choose J hJ using hdomx
  let Λ : Finset (k × (Fin S.r → ℤ) × ℤ) := Φ.biUnion fun φ =>
    (φ.support.filter fun n => w (φ.coeff n * u ^ n) < w (φ.coeff (J φ) * u ^ J φ)).image
      fun n => (γf φ n / γf φ (J φ), af φ n - af φ (J φ), (n : ℤ) - J φ)
  have hvf0 : ∀ φ ∈ Φ, ∀ n, φ.coeff n ≠ 0 → vf φ n ≠ 0 := fun φ hφ n hn h => by
    have := (hmf φ n hφ hn).2.2.1; rw [h, map_zero] at this; exact zero_ne_one this
  have hratio : ∀ φ ∈ Φ, ∀ n, φ.coeff n ≠ 0 →
      φ.coeff n * u ^ n / (φ.coeff (J φ) * u ^ J φ) =
        vf φ n / vf φ (J φ) * (algebraMap k Ω (γf φ n / γf φ (J φ)) * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x (af φ n - af φ (J φ)) *
          u ^ ((n : ℤ) - J φ)) := by
    intro φ hφ n hn
    have hJ0 : φ.coeff (J φ) ≠ 0 := Polynomial.mem_support_iff.1 (hJ φ hφ).1
    rw [(hmf φ n hφ hn).2.2.2, (hmf φ (J φ) hφ hJ0).2.2.2]
    exact eq_ratio hxS0 hu0 (hvf0 φ hφ _ hJ0) (hmf φ (J φ) hφ hJ0).1 _ _ n (J φ)
  have hwratio : ∀ φ ∈ Φ, ∀ n, φ.coeff n ≠ 0 →
      w (algebraMap k Ω (γf φ n / γf φ (J φ)) * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x (af φ n - af φ (J φ)) * u ^ ((n : ℤ) - J φ)) =
        w (φ.coeff n * u ^ n) / w (φ.coeff (J φ) * u ^ J φ) := by
    intro φ hφ n hn
    have hJ0 : φ.coeff (J φ) ≠ 0 := Polynomial.mem_support_iff.1 (hJ φ hφ).1
    rw [← map_div₀, hratio φ hφ n hn, map_mul w (vf φ n / vf φ (J φ)), map_div₀ w,
      (hmf φ n hφ hn).2.2.1, (hmf φ (J φ) hφ hJ0).2.2.1, div_one, one_mul]
  have hpos0 : ∀ φ ∈ Φ, 0 < w (φ.coeff (J φ) * u ^ J φ) := by
    intro φ hφ
    have hJ0 : φ.coeff (J φ) ≠ 0 := Polynomial.mem_support_iff.1 (hJ φ hφ).1
    rw [map_mul, map_pow]
    exact mul_pos (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hJ0)) (pow_pos hwu0 _)
  have hΛ : ∀ m ∈ Λ, m.1 ≠ 0 ∧ w (algebraMap k Ω m.1 * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x m.2.1 * u ^ m.2.2) < 1 := by
    intro m hm
    obtain ⟨φ, hφ, hm⟩ := Finset.mem_biUnion.1 hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨hn, hlt⟩ := Finset.mem_filter.1 hn
    have hn0 := Polynomial.mem_support_iff.1 hn
    have hJ0 : φ.coeff (J φ) ≠ 0 := Polynomial.mem_support_iff.1 (hJ φ hφ).1
    refine ⟨div_ne_zero (hmf φ n hφ hn0).1 (hmf φ (J φ) hφ hJ0).1, ?_⟩
    rw [hwratio φ hφ n hn0]
    exact (div_lt_one (hpos0 φ hφ)).2 hlt
  have hRSu : HasSameRationalRankAndResidueTranscendenceDegree w l (l ⊔ k⟮u⟯) := by rw [hu, PotentialDecrease.sup_sub hcl]; exact hRS
  obtain ⟨e, ν, γz, π', ϖ, x0', x', ζ, he, hγz, hζ, hζ1, hπ0, hπ1, hprod, hx01, hϖ0, hϖ1, hx', hvi, htor,
    hΛT, hxT, huT⟩ := hX l S u S.essFiniteType hu0 hRSu Λ hΛ
  obtain ⟨γ0, hγ0, v0, hv0, hv01, ν', hν'⟩ := hMonomial a0 ha00 (by simp)
  have hν'' : a0 = algebraMap k Ω γ0 * v0 * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x ν' := hν'
  have hmonν' : Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x ν' ≠ 0 := monomial_ne_zero hxS0 ν'
  have hwmon : w (algebraMap k Ω γ0) * w (Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x ν') = w u ^ q := by
    rw [← hwa0, hν'', map_mul, map_mul, hv01, mul_one]
  obtain ⟨γ', α, β, hγ'0, heq, hone⟩ := htor (-ν') (q : ℤ)
  have hw1 : w (Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x (-ν') * u ^ (q : ℤ)) = w (algebraMap k Ω γ0) := by
    have hm0 : w (Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x ν') ≠ 0 := (Valuation.ne_zero_iff w).2 hmonν'
    rw [Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial_neg, map_mul, map_inv₀, zpow_natCast, map_pow, ← hwmon, mul_comm (w (algebraMap k Ω γ0)),
      inv_mul_cancel_left₀ hm0]
  obtain ⟨hα0, hqeβ⟩ := hone ⟨γ0, hγ0, hw1⟩
  rw [hα0, monomial_zero, mul_one] at heq
  have hβ0 : 0 ≤ β := by
    by_contra hβ
    have h1 : (e : ℤ) * β ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
    have h2 : (0 : ℤ) < q := by exact_mod_cast hq0
    omega
  set bq := β.toNat with hbqdef
  have hbq : (bq : ℤ) = β := Int.toNat_of_nonneg hβ0
  have hγ'Ω : algebraMap k Ω γ' ≠ 0 := (_root_.map_ne_zero _).2 hγ'0
  have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, map_zero] at hζ1; exact zero_ne_one hζ1
  have hζbq : ζ ^ bq = u ^ q / (algebraMap k Ω γ' * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x ν') := by
    have h1 : ζ ^ β = (algebraMap k Ω γ')⁻¹ * (Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x (-ν') * u ^ (q : ℤ)) := by
      rw [heq, ← mul_assoc, inv_mul_cancel₀ hγ'Ω, one_mul]
    rw [← zpow_natCast, hbq, h1, Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial_neg, zpow_natCast, div_eq_mul_inv, mul_inv]; ring
  have hdvd : e ∣ q := Int.natCast_dvd_natCast.1 ⟨β, hqeβ⟩
  obtain ⟨i, -, hei⟩ := (Nat.dvd_prime_pow hp).1 hdvd
  have hmν : ∀ (γ : k) (b : Fin S.r → ℤ), algebraMap k Ω γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x b ∈ l := fun γ b =>
    mul_mem (IntermediateField.algebraMap_mem l γ) (monomial_mem_field l (fun i => S.mem_field (S.x_mem i).1) b)
  have hwζu : w u ^ e = w (algebraMap k Ω γz * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x ν) := by
    have h0 : w (algebraMap k Ω γz * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x ν) ≠ 0 := (Valuation.ne_zero_iff w).2
      (mul_ne_zero ((_root_.map_ne_zero _).2 hγz) (monomial_ne_zero hxS0 ν))
    have h1 := hζ1
    rw [hζ, map_div₀, map_pow] at h1
    exact (div_eq_one_iff_eq h0).1 h1
  have hi : i ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hei
    rw [hei, pow_one] at hwζu
    exact hnov _ (hmν γz ν) hwζu.symm
  have hpe : p ∣ e := by rw [hei]; exact dvd_pow_self p hi
  have hrS : 0 < S.r := by
    by_contra h0
    have h0 : S.r = 0 := by omega
    have : IsEmpty (Fin S.r) := by rw [h0]; infer_instance
    have hm1 : Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x ν = 1 := by simp [Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial]
    rw [hm1, mul_one, hei] at hwζu
    obtain ⟨δ, hδ⟩ := Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.SemistableModel.ValuationRoots.exists_valuation_root (w := w) (p := p) i hwζu
    exact hnov _ (IntermediateField.algebraMap_mem l δ) hδ.symm
  have hqe : (q : ℤ) = (e : ℤ) * (bq : ℤ) := by rw [hbq]; exact hqeβ
  have hqe' : q = e * bq := by exact_mod_cast hqe
  obtain ⟨i', -, hbqi⟩ := (Nat.dvd_prime_pow hp).1 (Dvd.intro_left e hqe'.symm)
  have hMemSupAdjoin : U ∈ (l ⊔ k⟮U⟯ : IntermediateField k Ω) := PotentialDecrease.mem_sup_adjoin l U
  have hlK : l ≤ l ⊔ k⟮U⟯ := le_sup_left
  have huK : u ∈ (l ⊔ k⟮U⟯ : IntermediateField k Ω) := sub_mem hMemSupAdjoin (hlK hcl)
  set g := 1 - a0 / u ^ q with hgdef
  have huq0 : u ^ q ≠ 0 := pow_ne_zero q hu0
  have hgK : g ∈ (l ⊔ k⟮U⟯ : IntermediateField k Ω) :=
    sub_mem (one_mem _) (div_mem (hlK ha0l) (pow_mem huK q))
  set v0' := algebraMap k Ω (γ0 / γ') * v0 with hv0'
  have hgζ : g * ζ ^ bq = ζ ^ bq - v0' := by
    rw [hζbq, hgdef, hν'', hv0', map_div₀]
    field_simp
  have hf : u ^ q - a0 = u ^ q * g := by rw [hgdef]; field_simp
  have hg1 : w (ζ ^ bq - v0') < 1 := by
    rw [← hgζ, map_mul, map_pow, hζ1, one_pow, mul_one]
    have : w g = w (u ^ q - a0) / w (u ^ q) := by
      rw [← map_div₀, hf, mul_div_cancel_left₀ _ huq0]
    rw [this, map_pow, hwu]
    exact (div_lt_one (pow_pos (hwu ▸ hwu0) q)).2 hAlt
  have hwv0' : w v0' ≤ 1 := by
    have : v0' = ζ ^ bq - (ζ ^ bq - v0') := by ring
    rw [this]
    exact Valuation.map_sub_le _ (by rw [map_pow, hζ1, one_pow]) hg1.le
  have hv0'R : v0' ∈ S.R := by
    refine mul_mem (ValuationSubringAdjoin.algebraMap_mem_of_le S.R ?_) hv0
    rw [hv0', map_mul, hv01, mul_one] at hwv0'; exact hwv0'
  have hzx : ∀ z ∈ insert S.x0 (insert u (Set.range S.x)), ∃ (γ : k) (α : Fin S.r → ℤ) (β : ℤ), γ ≠ 0 ∧
      z = algebraMap k Ω γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α * ζ ^ β ∧
      ∃ g ∈ PositiveTypeCondition (k := k) w x0' x', algebraMap k Ω γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α = algebraMap k Ω ϖ * g := by
    intro z hz
    rcases Set.mem_insert_iff.1 hz with rfl | hz
    · exact hxT _ (Set.mem_insert _ _)
    rcases Set.mem_insert_iff.1 hz with rfl | hz
    · exact huT hwu1
    · exact hxT _ (Set.mem_insert_of_mem _ hz)
  have hφdom : ∀ φ ∈ Φ, ∃ j0, φ.coeff j0 ≠ 0 ∧ ∃ v1 ∈ S.R, w v1 = 1 ∧ ∃ (γ1 : k) (a1 : Fin S.r → ℤ), γ1 ≠ 0 ∧
      φ.coeff j0 = v1 * (algebraMap k Ω γ1 * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x a1) ∧
      ∀ j, φ.coeff j ≠ 0 → ∃ v ∈ S.R, ∃ (γ : k) (α : Fin S.r → ℤ) (β : ℤ), γ ≠ 0 ∧ w v = 1 ∧
        φ.coeff j * u ^ j / (φ.coeff j0 * u ^ j0) = v * (algebraMap k Ω γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α * ζ ^ β) ∧
        ((∃ g ∈ PositiveTypeCondition (k := k) w x0' x', algebraMap k Ω γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α = algebraMap k Ω ϖ * g) ∨
          (α = 0 ∧ w (algebraMap k Ω γ) = 1 ∧ (j : ℤ) - j0 = e * β)) := by
    intro φ hφ
    have hJ0 : φ.coeff (J φ) ≠ 0 := Polynomial.mem_support_iff.1 (hJ φ hφ).1
    obtain ⟨hγJ, hvJ, hvJ1, hcJ⟩ := hmf φ (J φ) hφ hJ0
    refine ⟨J φ, hJ0, vf φ (J φ), hvJ, hvJ1, γf φ (J φ), af φ (J φ), hγJ, hcJ, fun n hn => ?_⟩
    obtain ⟨hγn, hvn, hvn1, -⟩ := hmf φ n hφ hn
    exact form_eq S (γf φ) (vf φ) (af φ) hζ1 (hJ φ hφ).2 (hpos0 φ hφ) hn hγn hγJ
      (by rw [div_eq_mul_inv]; exact mul_mem hvn (S.inv_mem hvJ hvJ1)) (by rw [map_div₀, hvn1, hvJ1, div_one])
      (hratio φ hφ n hn) (hwratio φ hφ n hn) (htor _ _)
      (fun hlt => hΛT _ (Finset.mem_biUnion.2 ⟨φ, hφ, Finset.mem_image_of_mem _
        (Finset.mem_filter.2 ⟨Polynomial.mem_support_iff.2 hn, hlt⟩)⟩))
  have hcntΦ : ∑ φ ∈ Φ, count φ (fun τ => w (u - τ) < w u) ≤ listPotential w l U ψ := by
    have h2 : count (∏ φ ∈ Φ, φ) (fun τ => w (u - τ) < w u) = ∑ φ ∈ Φ, count φ (fun τ => w (u - τ) < w u) :=
      count_prod Φ (fun φ => φ) hΦ0 _
    have h1 : (∏ φ ∈ Φ, φ) = taylor c (productOfFactors ψ) := by rw [hΦ]; exact productOfFactors_taylorCoefficients c ψ
    rw [← h2, h1]
    exact count_le_potential (productOfFactors ψ) hmin rfl
  have hyK : ∀ P ∈ ψ, P.eval U ∈ (l ⊔ k⟮U⟯ : IntermediateField k Ω) := fun P hP => by
    rw [eval_eq_sum_range]
    exact sum_mem fun i _ => mul_mem (hlK (hCf P hP i)) (pow_mem hMemSupAdjoin _)
  have hΨ0S : ∀ b ∈ Ψ0, b ∈ l ∧ S.monomial b := fun b hb => ⟨(hΨ0 b hb).1, (hSsees b hb).1⟩
  obtain ⟨C, hC1, hC2, hC3, hC4, hC5⟩ := exists_chart_reduction (p := p) hS hE hP hRec hN hU (K := l ⊔ k⟮U⟯) S Φ
    (e := e) (ν := ν) (γz := γz) (π' := π') (ϖ := ϖ) (x0' := x0') (x' := x') (ζ := ζ) (bq := bq)
    (d := listPotential w l U ψ) (v0 := v0') (g := g) hl hUt hRS hcl hu rfl hrS hpe he hγz hζ hζ1 hπ0 hπ1 hprod hx01
    hϖ0 hϖ1 hx' hvi hzx hφdom hu0
    (fun φ hφ => by obtain ⟨P, hP, rfl⟩ := (hmemΦ φ).1 hφ; rw [hΦeval]; exact hψU P hP)
    (fun φ hφ => by obtain ⟨P, hP, rfl⟩ := (hmemΦ φ).1 hφ; rw [hΦeval]; exact hyK P hP)
    hcntΦ hBelow hv0'R ⟨i', hbqi⟩ hgK hgζ hg1 A hSden Ψ0 hΨ0S
  have hmem0 : ∀ b, b ≠ 0 → b ∈ insert c (insert hd (insert a0 (Ψ ∪ Φ.biUnion fun φ => φ.coeffs))) → b ∈ Ψ0 :=
    fun b hb0 hb => Finset.mem_filter.2 ⟨hb, hb0⟩
  have hCy : ∀ P ∈ ψ, C.monomial (P.eval U) := fun P hP => by
    have h := hC3 (taylor c P) ((hmemΦ _).2 ⟨P, hP, rfl⟩)
    rwa [hΦeval] at h
  by_cases hcz : c = 0
  · have hCy' : ∀ P ∈ insert (X : Polynomial Ω) ψ, C.monomial (P.eval U) := by
      intro P hP
      rcases Finset.mem_insert.1 hP with rfl | hP
      · rw [eval_X]
        have hUu : u = U := by rw [hu, hcz, sub_zero]
        have h4 := hC4
        rw [hUu] at h4; exact h4
      · exact hCy P hP
    obtain ⟨C', hgood, hbeta⟩ := exists_center_of_reduction (ψ := insert (X : Polynomial Ω) ψ) hR A Ψ C hu hU1 hcc hdA hcd hC1
      (fun b hb => hC2 b (hmem0 b (hΨ b hb).2 (by simp [hb])))
      (fun h0 => hC2 c (hmem0 c h0 (by simp)))
      (hC2 hd (hmem0 hd hd0 (by simp))).1 hCy' hC4 hC5 hf
    refine ⟨C', ⟨hgood.1, hgood.2.1, fun P hP => hgood.2.2.1 P (Finset.mem_insert_of_mem hP), hgood.2.2.2⟩, ?_, fun _ => ?_⟩
    · rw [← hwu]; exact hbeta
    · have := hgood.2.2.1 X (Finset.mem_insert_self _ _)
      rwa [eval_X] at this
  · obtain ⟨C', hgood, hbeta⟩ := exists_center_of_reduction (ψ := ψ) hR A Ψ C hu hU1 hcc hdA hcd hC1
      (fun b hb => hC2 b (hmem0 b (hΨ b hb).2 (by simp [hb])))
      (fun h0 => hC2 c (hmem0 c h0 (by simp)))
      (hC2 hd (hmem0 hd hd0 (by simp))).1 hCy hC4 hC5 hf
    refine ⟨C', hgood, ?_, fun h => absurd h hcz⟩
    rw [← hwu]; exact hbeta

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.SemistableModel
