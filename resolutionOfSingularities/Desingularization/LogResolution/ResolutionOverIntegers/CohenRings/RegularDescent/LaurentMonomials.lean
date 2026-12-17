import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.BoundaryZariskiCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.LaurentMonomialUnits
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LaurentMonomialCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {p : ℕ} {π : IdealSheaf k K} {U : PointSpace k K}

noncomputable def logCoordinate (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (i : Fin c.n) : K' := algebraMap K K' ((c.xA i : c.A) : K)

noncomputable def laurentMonomial (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {l : ℕ} (v : Fin l → K') (z : (Fin c.n → ℤ) × (Fin l → ℤ)) : K' :=
  (∏ i, (logCoordinate (K' := K') c i) ^ z.1 i) * ∏ j, v j ^ z.2 j

def IsSupportedOnLogCoords (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {l : ℕ} (z : (Fin c.n → ℤ) × (Fin l → ℤ)) : Prop :=
  ∀ i, i ∉ c.C.xs → z.1 i = 0

theorem isLaurentMonomial_iff (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {l : ℕ} (v : Fin l → K') (χ : K') :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsLaurentMonomial c v χ ↔ ∃ z, IsSupportedOnLogCoords c z ∧ χ = laurentMonomial c v z := by
  constructor
  · rintro ⟨a, b, ha, rfl⟩
    exact ⟨(a, b), ha, rfl⟩
  · rintro ⟨⟨a, b⟩, ha, rfl⟩
    exact ⟨a, b, ha, rfl⟩

theorem isSupportedOnLogCoords_add {c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U} {l : ℕ} {z w : (Fin c.n → ℤ) × (Fin l → ℤ)} (hz : IsSupportedOnLogCoords c z)
    (hw : IsSupportedOnLogCoords c w) : IsSupportedOnLogCoords c (z + w) := fun i hi => by
  show z.1 i + w.1 i = 0
  rw [hz i hi, hw i hi, add_zero]

theorem isSupportedOnLogCoords_neg {c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U} {l : ℕ} {z : (Fin c.n → ℤ) × (Fin l → ℤ)} (hz : IsSupportedOnLogCoords c z) :
    IsSupportedOnLogCoords c (-z) := fun i hi => by
  show -z.1 i = 0
  rw [hz i hi, neg_zero]

theorem laurentMonomial_neg (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {l : ℕ} (v : Fin l → K') (z : (Fin c.n → ℤ) × (Fin l → ℤ)) :
    laurentMonomial c v (-z) = (laurentMonomial c v z)⁻¹ := by
  simp only [laurentMonomial, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, mul_inv]

theorem laurentMonomial_add (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {l : ℕ} (v : Fin l → K') {z w : (Fin c.n → ℤ) × (Fin l → ℤ)}
    (hz : laurentMonomial c v z ≠ 0) (hw : laurentMonomial c v w ≠ 0) : laurentMonomial c v (z + w) = laurentMonomial c v z * laurentMonomial c v w := by
  simp only [laurentMonomial, mul_ne_zero_iff] at hz hw ⊢
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
  rw [prod_zpow_add _ _ _ hz.1 hw.1, prod_zpow_add _ _ _ hz.2 hw.2]
  ring

theorem laurentMonomial_sub (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {l : ℕ} (v : Fin l → K') {z w : (Fin c.n → ℤ) × (Fin l → ℤ)}
    (hz : laurentMonomial c v z ≠ 0) (hw : laurentMonomial c v w ≠ 0) : laurentMonomial c v (z - w) = laurentMonomial c v z / laurentMonomial c v w := by
  rw [sub_eq_add_neg, laurentMonomial_add c v hz (by rw [laurentMonomial_neg]; exact inv_ne_zero hw), laurentMonomial_neg, div_eq_mul_inv]

theorem prod_pow_mul_prod_pow_eq_laurentMonomial (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {l : ℕ} (v : Fin l → K') (a : Fin c.n → ℕ) (b : Fin l → ℕ) :
    (∏ i, (logCoordinate (K' := K') c i) ^ a i) * ∏ j, v j ^ b j = laurentMonomial c v (fun i => (a i : ℤ), fun j => (b j : ℤ)) := by
  simp only [laurentMonomial, zpow_natCast]

theorem isHomogeneous_laurentMonomial (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {l : ℕ} (v : Fin l → K') (G : TorusGrading k K' l)
    (hK : ∀ f : K, algebraMap K K' f ∈ G.pc 0) (hv : ∀ i, v i ∈ G.pc (Pi.single i 1))
    (z : (Fin c.n → ℤ) × (Fin l → ℤ)) : IsHomogeneous G (laurentMonomial c v z) := by
  have h1 := prod_mem_piece G Finset.univ (fun i => (logCoordinate (K' := K') c i) ^ z.1 i) (fun _ => (0 : Fin l → ℤ))
    (fun i _ => by
      have := zpow_mem_piece G (hK ((c.xA i : c.A) : K)) (z.1 i)
      rwa [smul_zero] at this)
  have h2 := prod_mem_piece G Finset.univ (fun j => v j ^ z.2 j) (fun j => z.2 j • (Pi.single j 1 : Fin l → ℤ))
    (fun j _ => zpow_mem_piece G (hv j) (z.2 j))
  have := G.mul _ _ _ _ h1 h2
  rw [Finset.sum_const_zero, zero_add] at this
  exact ⟨_, this⟩

theorem isHomogeneous_of_isLaurentMonomial (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {l : ℕ} (v : Fin l → K') (G : TorusGrading k K' l)
    (hK : ∀ f : K, algebraMap K K' f ∈ G.pc 0) (hv : ∀ i, v i ∈ G.pc (Pi.single i 1)) {χ : K'}
    (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsLaurentMonomial c v χ) : IsHomogeneous G χ := by
  obtain ⟨z, -, rfl⟩ := (isLaurentMonomial_iff c v χ).1 h
  exact isHomogeneous_laurentMonomial c v G hK hv z

theorem isLaurentMonomial_variable (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {l : ℕ} (v : Fin l → K') (j : Fin l) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsLaurentMonomial c v (v j) := by
  classical
  refine (isLaurentMonomial_iff c v _).2 ⟨(0, Pi.single j 1), fun _ _ => rfl, ?_⟩
  simp only [laurentMonomial, Pi.zero_apply, zpow_zero, Finset.prod_const_one, one_mul]
  rw [Finset.prod_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zpow_zero])
    (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, zpow_one]

theorem isLaurentMonomial_div (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {l : ℕ} (v : Fin l → K') {χ χ' : K'}
    (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsLaurentMonomial c v χ) (h' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsLaurentMonomial c v χ') (h0 : χ ≠ 0) (h0' : χ' ≠ 0) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsLaurentMonomial c v (χ / χ') := by
  obtain ⟨z, hz, rfl⟩ := (isLaurentMonomial_iff c v _).1 h
  obtain ⟨w, hw, rfl⟩ := (isLaurentMonomial_iff c v _).1 h'
  refine (isLaurentMonomial_iff c v _).2 ⟨z - w, ?_, (laurentMonomial_sub c v h0 h0').symm⟩
  rw [sub_eq_add_neg]
  exact isSupportedOnLogCoords_add hz (isSupportedOnLogCoords_neg hw)

theorem isLaurentMonomial_of_mem_blowupChartMonomials (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {l : ℕ} (v : Fin l → K') (Γ : Finset K') {s : K'}
    (hΓ : ∀ γ ∈ Γ, γ ≠ 0 ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsLaurentMonomial c v γ) (hs : s ∈ Γ) :
    ∀ χ ∈ blowupChartMonomials v Γ s, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsLaurentMonomial c v χ := by
  classical
  intro χ hχ
  simp only [blowupChartMonomials, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hχ
  rcases hχ with ⟨j, rfl⟩ | ⟨γ, hγ, rfl⟩
  · exact isLaurentMonomial_variable c v j
  · exact isLaurentMonomial_div c v (hΓ γ hγ).2 (hΓ s hs).2 (hΓ γ hγ).1 (hΓ s hs).1

theorem prod_pow_mul_prod_pow_mem_polynomialChart (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {l : ℕ} (v : Fin l → K') (a : Fin c.n → ℕ) (b : Fin l → ℕ) :
    (∏ i, (logCoordinate (K' := K') c i) ^ a i) * ∏ j, v j ^ b j ∈ polynomialChart c.A v :=
  mul_mem (prod_mem fun i _ => pow_mem (algebraMap_mem_polynomialChart c.A v (c.xA i)) _)
    (prod_mem fun j _ => pow_mem (var_mem_polynomialChart c.A v j) _)

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LaurentMonomialCharts
