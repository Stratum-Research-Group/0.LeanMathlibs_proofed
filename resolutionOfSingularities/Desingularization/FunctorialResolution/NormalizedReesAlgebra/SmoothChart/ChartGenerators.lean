import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.SmoothCharts
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.BigradedReesAlgebra
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.DegreeZeroSubring
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.LocalizationLifts
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.MonomialGenerators
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctionsAtPrime
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartGenerators
universe u

section

section
variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.algebraMap_mul_pow_mem_pow (I : Ideal A) (𝔑 : Submodule A K) (v : K) (h : ∀ b ∈ I, algebraMap A K b * v ∈ 𝔑) :
    ∀ k : ℕ, ∀ a ∈ I ^ k, algebraMap A K a * v ^ k ∈ 𝔑 ^ k
  | 0, a, _ => by
    simp only [pow_zero, mul_one]
    rw [Submodule.one_eq_range]; exact ⟨a, rfl⟩
  | k + 1, a, ha => by
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun b hb c hc => ?_) (fun x y hx hy => ?_)
    · rw [map_mul, pow_succ, pow_succ]
      have : algebraMap A K b * algebraMap A K c * (v ^ k * v) = (algebraMap A K b * v ^ k) * (algebraMap A K c * v) := by ring
      rw [this]; exact Submodule.mul_mem_mul (algebraMap_mul_pow_mem_pow I 𝔑 v h k b hb) (h c hc)
    · rw [map_add, add_mul]; exact add_mem hx hy

end

section
set_option synthInstance.maxHeartbeats 400000
variable {A : Type u} [CommRing A] {r : ℕ}

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.integralOverPowers_fractionRingToRationalFunctions_mul (I : Ideal A) (𝔑 : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (v : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)
    (h : ∀ k, ∀ a ∈ I ^ k, algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a * v ^ k ∈ 𝔑 ^ k) {w : FractionRing A} (hw : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.IsIntegralOverIdeal I w) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule 𝔑 (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fractionRingToRationalFunctions A r w * v) := by
  obtain ⟨n, a, ha, he⟩ := hw
  refine ⟨n, fun i => algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (a i) * v ^ i, fun i => h i _ (ha i), ?_⟩
  have h1 := congrArg (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fractionRingToRationalFunctions A r) he
  rw [map_add, map_sum, map_pow, map_zero] at h1
  have h2 : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fractionRingToRationalFunctions A r w * v) ^ (n + 1) + ∑ i ∈ Finset.range (n + 1),
      algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (a (i + 1)) * v ^ (i + 1) * (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fractionRingToRationalFunctions A r w * v) ^ (n - i) =
      v ^ (n + 1) * (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fractionRingToRationalFunctions A r w ^ (n + 1) + ∑ i ∈ Finset.range (n + 1),
        _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fractionRingToRationalFunctions A r (algebraMap A (FractionRing A) (a (i + 1)) * w ^ (n - i))) := by
    rw [mul_add, Finset.mul_sum, mul_pow]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      rw [map_mul, map_pow, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fractionRingToRationalFunctions_algebraMap, mul_pow]
      obtain ⟨k, rfl⟩ : ∃ k, n = i + k := ⟨n - i, by omega⟩
      rw [show i + k - i = k by omega, show i + k + 1 = (i + 1) + k by omega, pow_add]
      ring
  rw [h2, h1, mul_zero]

end

section
set_option synthInstance.maxHeartbeats 400000
variable {A : Type u} [CommRing A] {r : ℕ}

noncomputable abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator (α β : ℕ) (f s : A) (τ : Fin r → Fin 4) (g : Fin r → A) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r :=
  algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (f ^ α * s ^ β) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator τ g

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator_mem (𝔟 𝔞 IS : Ideal A) (𝔡 : Fin r → Ideal A) (d α β : ℕ) {f s : A} (hf : f ∈ 𝔟) (hs : s ∈ IS)
    (τ : Fin r → Fin 4) (g : Fin r → A) (hg : ∀ D, g D ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.idealOfType 𝔞 (𝔡 D) d (τ D)) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule (𝔟 ^ α * IS ^ β) 𝔞 𝔡 d :=
  Submodule.mul_mem_mul (Submodule.mem_map_of_mem (Ideal.mul_mem_mul (Ideal.pow_mem_pow hf α)
    (Ideal.pow_mem_pow hs β))) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator_mem_prod_weightedFactor 𝔞 𝔡 d τ g hg)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator_eq {α : ℕ} (hα : 1 ≤ α) (β : ℕ) (f s : A) (τ : Fin r → Fin 4) (g : Fin r → A) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g = algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) f * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (f ^ (α - 1) * s ^ β) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator τ g) := by
  obtain ⟨k, rfl⟩ : ∃ k, α = k + 1 := ⟨α - 1, by omega⟩
  simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator, map_mul, map_pow, Nat.add_sub_cancel]
  ring

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct {α : ℕ} (hα : 1 ≤ α) (β : ℕ) (m₁ m₂ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (f s : A) (τ : Fin r → Fin 4) (g : Fin r → A) :
    algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) f ∣ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.chartProduct m₁ m₂ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) s) := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator_eq hα]
  exact ⟨m₁ * m₂ * (m₂ * m₁) * ((algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (f ^ (α - 1) * s ^ β) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator τ g) *
    algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) s), by unfold _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.chartProduct; ring⟩

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway_mem_degreeZeroSubring_of_mem_normalizedBlowupChart (𝔟 𝔞 IS : Ideal A) (𝔡 : Fin r → Ideal A) (d α β : ℕ) (hα : 1 ≤ α)
    (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule (𝔟 ^ α * IS ^ β) 𝔞 𝔡 d) IS) {n n' : ℕ} {m₁ m₂ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r}
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) {f s : A} (hf : f ∈ 𝔟) (hs : s ∈ IS)
    (τ : Fin r → Fin 4) (g : Fin r → A) (hg : ∀ D, g D ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.idealOfType 𝔞 (𝔡 D) d (τ D))
    (hy : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) s ∈ Q.piece (0, 1)) {w : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f}
    (hw : w ∈ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔟 f) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) w ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroSubring Q h₁ h₂ hy := by
  have hz : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g ∈ Q.piece (1, 0) := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.mem_degree_one_zero_of_mem hQ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator_mem 𝔟 𝔞 IS 𝔡 d α β hf hs τ g hg)
  obtain ⟨L, w0, hw0, rfl⟩ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.exists_of_mem_normalizedBlowupChart 𝔟 hf hw
  set v₀ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r := algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (f ^ (α - 1) * s ^ β) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator τ g with hv₀
  have hv : ∀ b ∈ 𝔟, algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) b * v₀ ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule (𝔟 ^ α * IS ^ β) 𝔞 𝔡 d := by
    intro b hb
    have hb' : b * (f ^ (α - 1) * s ^ β) ∈ 𝔟 ^ α * IS ^ β := by
      rw [← mul_assoc]
      refine Ideal.mul_mem_mul ?_ (Ideal.pow_mem_pow hs β)
      obtain ⟨k, rfl⟩ : ∃ k, α = k + 1 := ⟨α - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ']
      exact Ideal.mul_mem_mul hb (Ideal.pow_mem_pow hf k)
    rw [hv₀, ← mul_assoc, ← map_mul]
    exact Submodule.mul_mem_mul (Submodule.mem_map_of_mem hb') (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator_mem_prod_weightedFactor 𝔞 𝔡 d τ g hg)
  have hx : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fractionRingToRationalFunctions A r w0 * v₀ ^ L ∈ Q.piece (L, 0) := by
    refine (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_iff hQ (L, 0) _).2 ?_
    show _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule (𝔟 ^ α * IS ^ β) 𝔞 𝔡 d ^ (L + 0) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ 0) _
    rw [add_zero, pow_zero, mul_one]
    refine _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.integralOverPowers_fractionRingToRationalFunctions_mul (𝔟 ^ L) _ (v₀ ^ L) (fun k a ha => ?_) hw0
    rw [← pow_mul] at ha
    rw [← pow_mul, ← pow_mul]
    exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.algebraMap_mul_pow_mem_pow 𝔟 _ v₀ hv (L * k) a ha
  have hmem := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.scaled_mem_degreeZeroSubring Q h₁ h₂ hy hz hx
  convert hmem using 1
  have hfu : IsUnit (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g) s) (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) f)) :=
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isUnit_algebraMap_of_dvd_chartProduct (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g)
  apply (hfu.pow L).mul_left_injective
  have h1 : IsLocalization.mk' (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f) w0
      (⟨algebraMap A (FractionRing A) f ^ L, L, rfl⟩ : Submonoid.powers (algebraMap A (FractionRing A) f)) *
      algebraMap (FractionRing A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f) (algebraMap A (FractionRing A) f ^ L) =
        algebraMap (FractionRing A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f) w0 := IsLocalization.mk'_spec _ _ _
  have h2 := congrArg (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g)) h1
  rw [map_mul, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway_fractionRing, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway_fractionRing, map_pow, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fractionRingToRationalFunctions_algebraMap, map_pow] at h2
  have hzt := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator_mul_generator m₁ m₂ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g) s
  have hk : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator m₁ m₂ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g) s * (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g) s) (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) f) *
      (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g) s) (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (f ^ (α - 1) * s ^ β) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator τ g))) = 1 := by
    rw [← map_mul, ← _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator_eq hα β f s τ g]; exact hzt
  simp only
  rw [h2, map_mul, map_pow, add_zero]
  have e : ∀ (a v t F : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g) s), a * v ^ L * t ^ L * F ^ L = a * (t * (F * v)) ^ L :=
    fun a v t F => by ring
  rw [e, hk, one_pow, mul_one]

end

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartGenerators
