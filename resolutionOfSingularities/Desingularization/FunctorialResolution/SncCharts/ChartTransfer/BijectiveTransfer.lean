import Desingularization.FunctorialResolution.AdicRegularityDescent.AwayPolynomialMap
import Desingularization.FunctorialResolution.AdicRegularityDescent.ModBijectivity
import Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.BlowupCharts
import Desingularization.FunctorialResolution.SncCharts.ChartTransfer.ModSquareCriteria
import Desingularization.FunctorialResolution.SncCharts.Definitions
import Desingularization.FunctorialResolution.SncCharts.Ingredients.NormalCrossingsAndDescent
namespace Desingularization.FunctorialResolution.SncCharts.ChartTransfer.BijectiveTransfer
universe u

open IsLocalRing nonZeroDivisors IsLocalization.Away

section

theorem _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_atPrime_iff_of_bijective {A B : Type u} [CommRing A] [CommRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    (φ : A →+* B) (t : A) (ht : t ∈ A⁰) (ht' : φ t ∈ B⁰) (h : ∀ n, _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.BijectiveModPower φ t n)
    (Q : Ideal A) [Q.IsPrime] (Q' : Ideal B) [Q'.IsPrime] (hQ : Q = Q'.comap φ) (hQ' : φ t ∈ Q') :
    _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime Q) (Ideal.span {algebraMap A (Localization.AtPrime Q) t}) Fin.elim0 ↔
      _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime Q') (Ideal.span {algebraMap B (Localization.AtPrime Q') (φ t)}) Fin.elim0 :=
  _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_atPrime_iff_of_modSquare φ t ht ht' (h 2).1 (h 2).2 Q Q' hQ hQ'

theorem _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.hasNormalCrossingsOnBlowup_map_iff (S S' : Type u) [CommRing S] [CommRing S'] [IsNoetherianRing S] [IsNoetherianRing S']
    (f : S →+* S') (t : S) (ht : t ∈ S⁰) (ht' : f t ∈ S'⁰) (hbij : ∀ n, _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.BijectiveModPower f t n)
    (J : Ideal S) (m : ℕ) (hm : t ^ m ∈ J) : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnBlowup J t ↔ _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnBlowup (J.map f) (f t) := by
  have hs : ∀ (n : ℕ) (x : S'), ∃ s : S, x - f s ∈ Ideal.span {f t ^ n} := fun n => (hbij n).1
  have hi : ∀ (n : ℕ) (s : S), f s ∈ Ideal.span {f t ^ n} → s ∈ Ideal.span {t ^ n} :=
    fun n => (hbij n).2
  constructor
  · intro hsnc j' hj' Q' hQ'
    obtain ⟨j, hj, ρ, hρ⟩ := _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.exists_approx_mod_pow f t hs J (m + 1) j' hj'
    have hm' : f t ^ m ∈ J.map f := by rw [← map_pow]; exact Ideal.mem_map_of_mem f hm
    have hfj : f j ∈ J.map f := Ideal.mem_map_of_mem f hj
    obtain ⟨φ₂, hφ₂a, hφ₂⟩ := _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.exists_blowupChart_change (J.map f) (f t) m hm' hj' hfj
      (Ideal.mem_span_singleton'.mpr ⟨-ρ, by rw [hρ]; ring⟩) (f j * j') (mul_comm _ _)
    obtain ⟨φ₁, hφ₁a, hφ₁⟩ := _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.exists_blowupChart_change (J.map f) (f t) m hm' hfj hj'
      (Ideal.mem_span_singleton'.mpr ⟨ρ, by rw [hρ]; ring⟩) (f j * j') rfl
    obtain ⟨φ, hφa, hφ⟩ := _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.exists_blowupChart_map_of_approx f t hs hi J m hm hj
    obtain ⟨QD, hQDp, hQD, hcomap⟩ := _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.exists_prime_over_of_bijectiveModPower φ₂ _ (hφ₂ 1) Q'.asIdeal hQ'
    have T2 := _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_atPrime_iff_of_bijective φ₂ _ (_root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.algebraMap_blowupChart_mem_nonZeroDivisors _ _ ht') (by rw [hφ₂a]; exact _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.algebraMap_blowupChart_mem_nonZeroDivisors _ _ ht') hφ₂
      Q'.asIdeal QD hcomap.symm hQD
    rw [hφ₂a] at hQD T2
    have hQ₁ : algebraMap S' _ (f t) ∈ QD.comap φ₁ := by rw [Ideal.mem_comap, hφ₁a]; exact hQD
    have T1 := _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_atPrime_iff_of_bijective φ₁ _ (_root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.algebraMap_blowupChart_mem_nonZeroDivisors _ _ ht') (by rw [hφ₁a]; exact _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.algebraMap_blowupChart_mem_nonZeroDivisors _ _ ht') hφ₁
      (QD.comap φ₁) QD rfl (by rw [hφ₁a]; exact hQD)
    rw [hφ₁a] at T1
    have T0 := _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_atPrime_iff_of_bijective φ _ (_root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.algebraMap_blowupChart_mem_nonZeroDivisors _ _ ht) (by rw [hφa]; exact _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.algebraMap_blowupChart_mem_nonZeroDivisors _ _ ht') hφ
      ((QD.comap φ₁).comap φ) (QD.comap φ₁) rfl (by rw [hφa]; exact hQ₁)
    rw [hφa] at T0
    have h0 := hsnc j hj ⟨(QD.comap φ₁).comap φ, inferInstance⟩
      (by rw [Ideal.mem_comap, hφa]; exact hQ₁)
    exact T2.mpr (T1.mp (T0.mp h0))
  · intro hsnc j hj Q hQ
    obtain ⟨φ, hφa, hφ⟩ := _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.exists_blowupChart_map_of_approx f t hs hi J m hm hj
    obtain ⟨Q', hQ'p, hQ't, hcomap⟩ := _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.exists_prime_over_of_bijectiveModPower φ _ (hφ 1) Q.asIdeal hQ
    have T := _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_atPrime_iff_of_bijective φ _ (_root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.algebraMap_blowupChart_mem_nonZeroDivisors _ _ ht) (by rw [hφa]; exact _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.algebraMap_blowupChart_mem_nonZeroDivisors _ _ ht') hφ
      Q.asIdeal Q' hcomap.symm hQ't
    rw [hφa] at hQ't T
    exact T.mpr (hsnc (f j) (Ideal.mem_map_of_mem f hj) ⟨Q', hQ'p⟩ hQ't)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.hasNormalCrossingsOnBlowup_comap_map {S₁ S₂ D : Type u} [CommRing S₁] [CommRing S₂] [CommRing D] [IsNoetherianRing S₁]
    [IsNoetherianRing S₂] [IsNoetherianRing D] (f₁ : S₁ →+* D) (f₂ : S₂ →+* D) (t₁ : S₁) (t₂ : S₂)
    (ht₁ : t₁ ∈ S₁⁰) (ht₂ : t₂ ∈ S₂⁰) (hD : f₁ t₁ = f₂ t₂)
    (hDn : f₁ t₁ ∈ D⁰) (h₁ : ∀ n, _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.BijectiveModPower f₁ t₁ n) (h₂ : ∀ n, _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.BijectiveModPower f₂ t₂ n)
    (J : Ideal S₁) (k₀ : ℕ) (hJ : t₁ ^ k₀ ∈ J) (hsnc : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnBlowup J t₁) :
    _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnBlowup ((J.map f₁).comap f₂) t₂ := by
  have hmem : f₂ t₂ ^ k₀ ∈ J.map f₁ := by rw [← hD, ← map_pow]; exact Ideal.mem_map_of_mem _ hJ
  have eq := _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.map_comap_eq_of_approx f₂ t₂ k₀ (h₂ k₀).1 (J.map f₁) hmem
  have e₁ := _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.hasNormalCrossingsOnBlowup_map_iff S₁ D f₁ t₁ ht₁ hDn h₁ J k₀ hJ
  have ht₂' : t₂ ^ k₀ ∈ (J.map f₁).comap f₂ := by rw [Ideal.mem_comap, map_pow]; exact hmem
  have e₂ := _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.hasNormalCrossingsOnBlowup_map_iff S₂ D f₂ t₂ ht₂ (hD ▸ hDn) h₂ _ k₀ ht₂'
  rw [eq, ← hD] at e₂
  exact e₂.2 (e₁.1 hsnc)

end

end Desingularization.FunctorialResolution.SncCharts.ChartTransfer.BijectiveTransfer
