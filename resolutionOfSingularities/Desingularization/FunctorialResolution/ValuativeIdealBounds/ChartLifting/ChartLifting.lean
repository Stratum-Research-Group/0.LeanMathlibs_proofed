import Desingularization.FunctorialResolution.ValuativeIdealBounds.EmbeddingRelation
import Desingularization.FunctorialResolution.NormalizedChartCompatibility.ChartSets
import Desingularization.FunctorialResolution.NormalizedChartIdeals.ChartImage
import Desingularization.FunctorialResolution.FormalTubes.ArcNorms.LocalizedArcs
import Desingularization.FunctorialResolution.ChainConstruction.LocalDescentRegularity
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ValuativeIdealBounds.ChartLifting

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.ChainConstruction Desingularization.FunctorialResolution.FormalTubes.HahnNorm

noncomputable section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K)

lemma pow_mem_graded {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) (j : ℕ) : x ^ j ∈ Q.piece (j • ν) := by
  induction j with
  | zero => simpa using Q.one_mem_piece
  | succ j ih =>
    rw [pow_succ, succ_nsmul]
    exact Q.mul_mem_piece _ _ _ _ ih hx

lemma homogeneousElement_pow {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) (j : ℕ) : Q.generator hx ^ j = Q.generator (pow_mem_graded Q hx j) := by
  apply Subtype.ext
  simp only [BigradedData.generator, bigradedMonomial, SubmonoidClass.coe_pow, AddMonoidAlgebra.single_pow]

lemma homogeneousElement_mul_eq {ν₁ ν₂ μ₁ μ₂ : ℕ × ℕ} {x₁ x₂ y₁ y₂ : K} (h₁ : x₁ ∈ Q.piece ν₁) (h₂ : x₂ ∈ Q.piece ν₂) (h₃ : y₁ ∈ Q.piece μ₁)
    (h₄ : y₂ ∈ Q.piece μ₂) (hν : ν₁ + ν₂ = μ₁ + μ₂) (hx : x₁ * x₂ = y₁ * y₂) :
    Q.generator h₁ * Q.generator h₂ = Q.generator h₃ * Q.generator h₄ := by
  apply Subtype.ext
  simp only [BigradedData.generator, bigradedMonomial, MulMemClass.coe_mul, AddMonoidAlgebra.single_mul_single, hν, hx]

lemma product_pow_mem_diagonal {c c' : A} (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0)) (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1)) (j : ℕ) :
    algebraMap A K (c * c') ^ j ∈ Q.piece (j, j) := by
  have h := Q.mul_mem_piece _ _ _ _ hc hc'
  rw [← map_mul] at h
  have e : ((j, j) : ℕ × ℕ) = j • ((0 + 1, 0) + (0, 0 + 1)) := by ext <;> simp
  rw [e]
  exact pow_mem_graded Q h j

lemma homogeneousElement_product_pow {c c' : A} (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0)) (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1)) (j : ℕ) :
    Q.generator (product_pow_mem_diagonal Q hc hc' j) = (Q.generator hc * Q.generator hc') ^ j := by
  apply Subtype.ext
  rw [coe_reesMonomial_pow_diagonal hc hc' j]
  rfl

lemma eval_inverse_mul {c c' : K} (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1)) {κ : Type u} [Field κ]
    (P : Q.FibrePoint (HahnRing κ)) (φ : Q.Chart hc hc' →+* HahnRing κ) (hφ : ∀ s, P.eval s = φ (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') s)) :
    φ (IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc')) * P.eval (Q.generator hc * Q.generator hc') = 1 := by
  rw [hφ, ← map_mul, mul_comm (IsLocalization.Away.invSelf _), IsLocalization.Away.mul_invSelf, map_one]

lemma eval_chartElement {c c' : K} (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1)) {κ : Type u} [Field κ]
    (P : Q.FibrePoint (HahnRing κ)) (φ : Q.Chart hc hc' →+* HahnRing κ) (hφ : ∀ s, P.eval s = φ (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') s))
    {j : ℕ} {x : K} (hx : x ∈ Q.piece (j, j)) {z : Q.Chart hc hc'}
    (hz : z = algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ j) :
    φ z * P.eval (Q.generator hc * Q.generator hc') ^ j = P.eval (Q.generator hx) := by
  subst hz
  rw [map_mul, map_pow, mul_assoc, ← mul_pow, eval_inverse_mul Q hc hc' P φ hφ, one_pow, mul_one, hφ]

section

variable [IsLocalization (nonZeroDivisors A) K]

lemma isUnit_algebraMap_of_nonZeroDivisor {b : A} (hb : b ∈ nonZeroDivisors A) : IsUnit (algebraMap A K b) := by
  exact IsLocalization.map_units K (⟨b, hb⟩ : nonZeroDivisors A)

private lemma chartLifting_awayToFraction_algebraMap (b : A) (hb : b ∈ nonZeroDivisors A) (z : K) :
    awayToFraction b hb (algebraMap K (Localization.Away (algebraMap A K b)) z) = z := by
  simp [awayToFraction]

lemma chart_lift_base_field {𝔠 IS : Ideal A} (hQ : IsReesData Q 𝔠 IS) {c c' : A} {hc : algebraMap A K c ∈ Q.piece (0 + 1, 0)}
    {hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1)} (hc𝔠 : c ∈ 𝔠) (hc'𝔠 : c' ∈ 𝔠 * IS) (hnz : c * c' ∈ nonZeroDivisors A)
    {ρ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c') →+* Q.Chart hc hc'} (hX : IsInvariantChartEmbedding Q 𝔠 IS c c' hc hc' ρ)
    (y : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c')) :
    ∃ (j : ℕ) (x : K) (hx : x ∈ Q.piece (j, j)),
      ρ y = algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ j ∧
      awayToFraction (c * c') hnz (y : Localization.Away (algebraMap A K (c * c'))) * algebraMap A K (c * c') ^ j = x := by
  have hcc : c * c' ∈ 𝔠 * (𝔠 * IS) := Ideal.mul_mem_mul hc𝔠 hc'𝔠
  obtain ⟨j, x, hxI, hy⟩ :=
    (mem_normalizedBlowupChart_iff' (K := K) _ _ hcc (y : Localization.Away (algebraMap A K (c * c')))).1 y.2
  have hx : x ∈ Q.piece (j, j) := by
    have hset : x ∈ (Q.piece (j, j) : Set K) := by
      rw [hQ.2 (j, j)]
      show IsIntegralOverIdeal _ x
      have e : 𝔠 ^ ((j, j).1 + (j, j).2) * IS ^ (j, j).2 = (𝔠 * (𝔠 * IS)) ^ j := by
        simp only [mul_pow, pow_add, mul_assoc]
      rw [e]
      exact hxI
    exact hset
  refine ⟨j, x, hx, hX.2.1 j x hx y hy, ?_⟩
  rw [hy]
  conv_lhs => rw [← chartLifting_awayToFraction_algebraMap (c * c') hnz (algebraMap A K (c * c') ^ j), ← map_mul]
  rw [map_pow, mul_assoc, ← mul_pow, mul_comm (IsLocalization.Away.invSelf _), IsLocalization.Away.mul_invSelf, one_pow,
    mul_one, chartLifting_awayToFraction_algebraMap]

end

section

variable [IsLocalization (nonZeroDivisors A) K]

private lemma chartLifting_generator_mul {ν ν' μ : ℕ × ℕ} {x y : K} (hx : x ∈ Q.piece ν) (hy : y ∈ Q.piece ν')
    (h : x * y ∈ Q.piece μ) (hμ : μ = ν + ν') : Q.generator h = Q.generator hx * Q.generator hy := by
  subst hμ
  apply Subtype.ext
  simp only [BigradedData.generator, bigradedMonomial, MulMemClass.coe_mul, AddMonoidAlgebra.single_mul_single]

theorem exists_lift_on_chart {𝔠 IS : Ideal A} (hQ : IsReesData Q 𝔠 IS) {mc : ℕ} (cc : Fin mc → A)
    (hspan : Ideal.span (Set.range cc) = 𝔠 * (𝔠 * IS)) {c c' : A} (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0))
    (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1)) (hc𝔠 : c ∈ 𝔠) (hc'𝔠 : c' ∈ 𝔠 * IS) (hnz : c * c' ∈ nonZeroDivisors A)
    {κ : Type u} [Field κ] (P : Q.FibrePoint (HahnRing κ)) {Xs : Subalgebra A K} (hXs : centerChart (K := K) cc (c * c') ≤ Xs)
    (P₀ : Xs →+* HahnRing κ) (hO : PointLiesOver P P₀) : IsUnit (P.eval (Q.generator hc * Q.generator hc')) := by
  obtain ⟨n, n', m₁, m₂, h₁, h₂, hu⟩ := P.eval_spec
  have hdeg : (((n + 1) * (n' + 1), (n + 1) * (n' + 1)) : ℕ × ℕ) = (n' + 1) • (n + 1, 0) + (n + 1) • (0, n' + 1) := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  have hM : m₁ ^ (n' + 1) * m₂ ^ (n + 1) ∈ Q.piece ((n + 1) * (n' + 1), (n + 1) * (n' + 1)) := by
    rw [hdeg]
    exact Q.mul_mem_piece _ _ _ _ (pow_mem_graded Q h₁ (n' + 1)) (pow_mem_graded Q h₂ (n + 1))
  have hPM : P.eval (Q.generator hM) = P.eval (Q.generator h₁) ^ (n' + 1) * P.eval (Q.generator h₂) ^ (n + 1) := by
    rw [chartLifting_generator_mul Q (pow_mem_graded Q h₁ (n' + 1)) (pow_mem_graded Q h₂ (n + 1)) hM hdeg,
      ← homogeneousElement_pow, ← homogeneousElement_pow, map_mul, map_pow, map_pow]
  have hunit : IsUnit (P.eval (Q.generator hM)) := by
    rw [hPM]
    exact ((isUnit_of_mul_isUnit_left hu).pow _).mul ((isUnit_of_mul_isUnit_right hu).pow _)
  have huK : IsUnit (algebraMap A K (c * c')) := isUnit_algebraMap_of_nonZeroDivisor (K := K) hnz
  have hcc : c * c' ∈ 𝔠 * (𝔠 * IS) := Ideal.mul_mem_mul hc𝔠 hc'𝔠
  have hf : m₁ ^ (n' + 1) * m₂ ^ (n + 1) * Ring.inverse (algebraMap A K (c * c')) ^ ((n + 1) * (n' + 1)) ∈ Xs :=
    hXs (NormalizedChartCompatibility.mul_inverse_pow_mem_blowupChartAlgebra Q 𝔠 IS hQ cc hspan (c * c') hnz hcc _ hM)
  obtain ⟨ν, xa, xb, ha, hb, hab, hbne⟩ := hO.2 ⟨_, hf⟩
  have hPa := hO.1 ⟨_, hf⟩ ν xa xb ha hb hab hbne
  have hrel : xa * algebraMap A K (c * c') ^ ((n + 1) * (n' + 1)) = m₁ ^ (n' + 1) * m₂ ^ (n + 1) * xb := by
    have hab' : m₁ ^ (n' + 1) * m₂ ^ (n + 1) * Ring.inverse (algebraMap A K (c * c')) ^ ((n + 1) * (n' + 1)) * xb = xa := hab
    rw [← hab']
    calc _ = m₁ ^ (n' + 1) * m₂ ^ (n + 1) * xb *
          (Ring.inverse (algebraMap A K (c * c')) * algebraMap A K (c * c')) ^ ((n + 1) * (n' + 1)) := by ring
      _ = _ := by rw [Ring.inverse_mul_cancel _ huK, one_pow, mul_one]
  have hgen := homogeneousElement_mul_eq Q ha (product_pow_mem_diagonal Q hc hc' ((n + 1) * (n' + 1))) hM hb
    (add_comm _ _) hrel
  rw [homogeneousElement_product_pow Q hc hc'] at hgen
  have hev := congrArg P.eval hgen
  rw [map_mul, map_mul, hPa] at hev
  have key : P₀ ⟨_, hf⟩ * P.eval ((Q.generator hc * Q.generator hc') ^ ((n + 1) * (n' + 1))) = P.eval (Q.generator hM) := by
    apply mul_right_cancel₀ hbne
    linear_combination hev
  have hw : IsUnit (P.eval (Q.generator hc * Q.generator hc') ^ ((n + 1) * (n' + 1))) := by
    rw [← map_pow]
    rw [← key] at hunit
    exact isUnit_of_mul_isUnit_right hunit
  exact (isUnit_pow_iff (by positivity)).1 hw

theorem chart_lift_relation {𝔠 IS : Ideal A} (hQ : IsReesData Q 𝔠 IS) {c c' : A} {hc : algebraMap A K c ∈ Q.piece (0 + 1, 0)}
    {hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1)} (hc𝔠 : c ∈ 𝔠) (hc'𝔠 : c' ∈ 𝔠 * IS) (hnz : c * c' ∈ nonZeroDivisors A)
    {ρ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c') →+* Q.Chart hc hc'} (hX : IsInvariantChartEmbedding Q 𝔠 IS c c' hc hc' ρ)
    {κ : Type u} [Field κ] (P : Q.FibrePoint (HahnRing κ)) (φ : Q.Chart hc hc' →+* HahnRing κ)
    (hφ : ∀ s, P.eval s = φ (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') s)) (hW : IsUnit (P.eval (Q.generator hc * Q.generator hc')))
    {Xs : Subalgebra A K} (P₀ : Xs →+* HahnRing κ) (hO : PointLiesOver P P₀) (a g : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c'))
    (hgu : IsUnit (awayToFraction (c * c') hnz (g : Localization.Away (algebraMap A K (c * c')))))
    (hu : awayToFraction (c * c') hnz (a : Localization.Away (algebraMap A K (c * c'))) *
      Ring.inverse (awayToFraction (c * c') hnz (g : Localization.Away (algebraMap A K (c * c')))) ∈ Xs) :
    (φ (ρ g) ≠ 0 → φ (ρ a) = P₀ ⟨_, hu⟩ * φ (ρ g)) ∧ (φ (ρ g) = 0 → φ (ρ a) = 0) := by
  obtain ⟨ja, xa, hxa, hρa, hfa⟩ := chart_lift_base_field Q hQ hc𝔠 hc'𝔠 hnz hX a
  obtain ⟨jg, xg, hxg, hρg, hfg⟩ := chart_lift_base_field Q hQ hc𝔠 hc'𝔠 hnz hX g
  have hφa := eval_chartElement Q _ _ P φ hφ hxa hρa
  have hφg := eval_chartElement Q _ _ P φ hφ hxg hρg
  have hpa := product_pow_mem_diagonal Q hc hc' jg
  have hpg := product_pow_mem_diagonal Q hc hc' ja
  have hA : xa * algebraMap A K (c * c') ^ jg ∈ Q.piece (ja + jg, ja + jg) := by
    have h := Q.mul_mem_piece _ _ _ _ hxa hpa
    rwa [Prod.mk_add_mk] at h
  have hB : xg * algebraMap A K (c * c') ^ ja ∈ Q.piece (ja + jg, ja + jg) := by
    have h := Q.mul_mem_piece _ _ _ _ hxg hpg
    rwa [Prod.mk_add_mk, add_comm jg ja] at h
  have hPA : P.eval (Q.generator hA) = φ (ρ a) * P.eval (Q.generator hc * Q.generator hc') ^ ja *
      P.eval (Q.generator hc * Q.generator hc') ^ jg := by
    rw [chartLifting_generator_mul Q hxa hpa hA (by rw [Prod.mk_add_mk]), homogeneousElement_product_pow Q hc hc',
      map_mul P.eval (Q.generator hxa), map_pow, ← hφa]
  have hPB : P.eval (Q.generator hB) = φ (ρ g) * P.eval (Q.generator hc * Q.generator hc') ^ jg *
      P.eval (Q.generator hc * Q.generator hc') ^ ja := by
    rw [chartLifting_generator_mul Q hxg hpg hB (by rw [Prod.mk_add_mk, add_comm jg ja]), homogeneousElement_product_pow Q hc hc',
      map_mul P.eval (Q.generator hxg), map_pow, ← hφg]
  have hrel : (awayToFraction (c * c') hnz (a : Localization.Away (algebraMap A K (c * c'))) *
      Ring.inverse (awayToFraction (c * c') hnz (g : Localization.Away (algebraMap A K (c * c'))))) *
      (xg * algebraMap A K (c * c') ^ ja) = xa * algebraMap A K (c * c') ^ jg := by
    rw [← hfa, ← hfg]
    calc _ = awayToFraction (c * c') hnz (a : Localization.Away (algebraMap A K (c * c'))) *
          algebraMap A K (c * c') ^ ja * algebraMap A K (c * c') ^ jg *
          (Ring.inverse (awayToFraction (c * c') hnz (g : Localization.Away (algebraMap A K (c * c')))) *
            awayToFraction (c * c') hnz (g : Localization.Away (algebraMap A K (c * c')))) := by ring
      _ = _ := by rw [Ring.inverse_mul_cancel _ hgu, mul_one]
  refine ⟨fun hne => ?_, fun hz => ?_⟩
  · have hBne : P.eval (Q.generator hB) ≠ 0 := by
      rw [hPB]
      exact mul_ne_zero (mul_ne_zero hne (hW.pow _).ne_zero) (hW.pow _).ne_zero
    have h := hO.1 ⟨_, hu⟩ (ja + jg, ja + jg) _ _ hA hB hrel hBne
    rw [hPA, hPB] at h
    apply mul_right_cancel₀ ((hW.pow ja).mul (hW.pow jg)).ne_zero
    linear_combination h
  · obtain ⟨ν, ya, yb, hya, hyb, hyab, hybne⟩ := hO.2 ⟨_, hu⟩
    have hyab' : (awayToFraction (c * c') hnz (a : Localization.Away (algebraMap A K (c * c'))) *
        Ring.inverse (awayToFraction (c * c') hnz (g : Localization.Away (algebraMap A K (c * c'))))) * yb = ya := hyab
    have hrel2 : ya * (xg * algebraMap A K (c * c') ^ ja) = yb * (xa * algebraMap A K (c * c') ^ jg) := by
      rw [← hyab', ← hrel]
      ring
    have hgen := homogeneousElement_mul_eq Q hya hB hyb hA rfl hrel2
    have h0 : P.eval (Q.generator hyb) * P.eval (Q.generator hA) = 0 := by
      rw [← map_mul, ← hgen, map_mul, hPB, hz]
      simp
    rw [hPA] at h0
    have h1 := (mul_eq_zero.1 h0).resolve_left hybne
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right (hW.pow _).ne_zero)).resolve_right (hW.pow _).ne_zero

end

end

end Desingularization.FunctorialResolution.ValuativeIdealBounds.ChartLifting
