import Desingularization.FunctorialResolution.ProofSteps.JetNeighborhoodsAndCharts
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.BireesAlgebra
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FiniteGenerationOfNormalBirees
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ExceptionalGenerator
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.SmoothCharts
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartParameter

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

theorem parameter_dvd_eval_of_mem_center {Q : BigradedData A K}
    (hT : ∀ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)),
      Ideal.map (algebraMap A (Q.Chart h₁ h₂)) Q.baseIdeal = Ideal.span {Q.chartParameter h₁ h₂})
    {Λ : Type u} [CommRing Λ] (P : Q.FibrePoint Λ) (t : Λ) (hP : P.HasParameter t) (a : A) (ha : a ∈ Q.baseIdeal) :
    t ∣ P.eval (algebraMap A Q.bigradedAlgebra a) := by
  obtain ⟨n, n', m₁, m₂, h₁, h₂, hu⟩ := P.eval_spec
  set s : Q.bigradedAlgebra := Q.generator h₁ * Q.generator h₂ with hs_def
  have hs : IsUnit (P.eval s) := by rw [hs_def, map_mul]; exact hu
  let φ : Localization.Away s →+* Λ := IsLocalization.Away.lift s hs
  have hφ : ∀ x : Q.bigradedAlgebra, φ (algebraMap Q.bigradedAlgebra (Localization.Away s) x) = P.eval x :=
    fun x => IsLocalization.Away.lift_eq s hs x
  have hinv : φ (IsLocalization.Away.invSelf s) * P.eval s = 1 := by
    rw [← hφ s, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
  have hpar : φ (Q.chartParameter h₁ h₂) = t := by
    change φ (algebraMap Q.bigradedAlgebra (Localization.Away s) (Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁) *
      IsLocalization.Away.invSelf s) = t
    rw [map_mul, hφ, map_mul, hP 0 n' m₂ h₂, mul_assoc, mul_assoc]
    have h' : P.eval (Q.generator h₂) * (P.eval (Q.generator h₁) * φ (IsLocalization.Away.invSelf s)) = 1 := by
      calc P.eval (Q.generator h₂) * (P.eval (Q.generator h₁) * φ (IsLocalization.Away.invSelf s))
          = φ (IsLocalization.Away.invSelf s) * (P.eval (Q.generator h₁) * P.eval (Q.generator h₂)) := by ring
        _ = 1 := by rw [← map_mul, ← hs_def]; exact hinv
    rw [h', mul_one]
  have hmem : algebraMap A (Q.Chart h₁ h₂) a ∈ Ideal.span {Q.chartParameter h₁ h₂} := by
    rw [← hT n n' m₁ m₂ h₁ h₂]
    exact Ideal.mem_map_of_mem _ ha
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
  have hA : φ (algebraMap A (Q.Chart h₁ h₂) a) = P.eval (algebraMap A Q.bigradedAlgebra a) := by
    rw [← hφ]
    rfl
  refine ⟨φ c, ?_⟩
  rw [← hA, ← hc, map_mul, hpar, mul_comm]

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartParameter

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Polynomial

private lemma away_polynomialAlgebra_eq {k C : Type u} [Field k] [CommRing C] {ik : Algebra k C} (c : C) :
    (@OreLocalization.instAlgebra C _ (Submonoid.powers c) _ k[X] _ (Polynomial.aeval c).toRingHom.toAlgebra :
        Algebra k[X] (Localization.Away c)) =
      (Polynomial.aeval (algebraMap C (Localization.Away c) c)).toRingHom.toAlgebra := by
  letI : Algebra k[X] C := (Polynomial.aeval c).toRingHom.toAlgebra
  apply Algebra.algebra_ext
  intro p
  rw [← Localization.mk_algebraMap, RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra,
    Localization.mk_one_eq_algebraMap]
  change algebraMap C (Localization.Away c) (Polynomial.aeval c p) =
    Polynomial.aeval (algebraMap C (Localization.Away c) c) p
  rw [← IsScalarTower.coe_toAlgHom' k C (Localization.Away c), Polynomial.aeval_algHom_apply]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
theorem exists_rees_data_principal_on_charts : Desingularization.FunctorialResolution.ProofSteps.ReesChartsExist.{u} := by
  intro k _ _ A _ _ _ _ 𝔞 IS ea eb hea heb
  have hQ := normalBireesData_isRees (K := FractionRing A) (𝔞 ^ ea * IS ^ eb) IS
  have hbase : (normalBireesData (K := FractionRing A) (𝔞 ^ ea * IS ^ eb) IS).baseIdeal = IS := hQ.1
  have hchart : ∀ (n n' : ℕ) (m₁ m₂ : FractionRing A)
      (h₁ : m₁ ∈ (normalBireesData (K := FractionRing A) (𝔞 ^ ea * IS ^ eb) IS).piece (n + 1, 0))
      (h₂ : m₂ ∈ (normalBireesData (K := FractionRing A) (𝔞 ^ ea * IS ^ eb) IS).piece (0, n' + 1)),
      Ideal.map (algebraMap A (BigradedData.Chart _ h₁ h₂))
          (normalBireesData (K := FractionRing A) (𝔞 ^ ea * IS ^ eb) IS).baseIdeal =
        Ideal.span {BigradedData.chartParameter _ h₁ h₂} := by
    intro n n' m₁ m₂ h₁ h₂
    rw [hbase]
    exact map_centerIdeal_reesChart_eq_span_exceptionalGenerator (hQ := hQ) h₁ h₂
  refine ⟨normalBireesData (𝔞 ^ ea * IS ^ eb) IS, hQ, ?_, ?_, hchart, ?_⟩
  · exact normalBirees_fg k A (FractionRing A) _ IS _ hQ
  · intro Λ _ P t hP a ha
    exact ChartParameter.parameter_dvd_eval_of_mem_center hchart P t hP a ha
  · intro hsm n n' m₁ m₂ h₁ h₂
    have h := normalBirees_smooth_away_from_chartVariable k A (FractionRing A) 𝔞 IS ea eb hea heb hsm _ hQ n n' m₁ m₂ h₁ h₂
    convert h using 1
    exact away_polynomialAlgebra_eq _

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
