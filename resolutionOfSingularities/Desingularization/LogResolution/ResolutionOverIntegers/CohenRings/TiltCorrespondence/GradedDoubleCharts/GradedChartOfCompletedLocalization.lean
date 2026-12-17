import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.WeightedLimitSubgroup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.CompletedPolynomialChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ZariskiChartOverMixedLaurentExtension
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAdicCompletion MvPolynomial
universe u

def castIdeal {S : Type u} [CommRing S] {I I' : Ideal S} {J : ℕ} (𝒢 : GradedModPowers S I J) (h : I = I') :
    GradedModPowers S I' J :=
  ⟨𝒢.𝒜, by subst h; exact 𝒢.graded, by subst h; exact 𝒢.closed⟩

theorem exists_gradedChart_extend_completedLocalization {p n J : ℕ} [Fact p.Prime] {S T T' : Type u} [CommRing S] [CommRing T] [CommRing T']
    (C : StrictLogChart p n S) (𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) C J) (e₁ e₂ : ℕ) (wZ : Fin (e₁ + e₂) → Fin J → ℤ)
    (hs : S) {d : Fin J → ℤ} (hsd : hs ∈ 𝒢.𝒜 d)
    (ιP : MvPolynomial (Fin (e₁ + e₂)) S →+* T) (hP : IsCompletedPolynomialRing C (e₁ + e₂) T ιP)
    {n₀ : ℕ} (C₀ : StrictLogChart p n₀ T) (h0x : C₀.monomial = ιP (MvPolynomial.C C.monomial)) (ιL : T →+* T')
    (hL : IsCompletedLocalization C₀ (ιP (MvPolynomial.C hs * ∏ k : Fin e₁, X (Fin.castAdd e₂ k))) T' ιL)
    (C' : StrictLogChart p (n + (e₁ + e₂)) T')
    (ht' : ∀ i, C'.coord (Fin.castAdd _ i) = ιL (ιP (MvPolynomial.C (C.coord i))))
    (hz' : ∀ k, C'.coord (Fin.natAdd n k) = ιL (ιP (X k)))
    (h'x : C'.monomial = ιL (ιP (MvPolynomial.C C.monomial))) (h'F : C'.definingEquation p = ιL (ιP (MvPolynomial.C (C.definingEquation p)))) :
    ∃ 𝒢' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) C' J, 𝒢'.wt = Fin.append 𝒢.wt wZ ∧
      (∀ l s, s ∈ 𝒢.𝒜 l → ιL (ιP (MvPolynomial.C s)) ∈ 𝒢'.𝒜 l) ∧ (∀ k, ιL (ιP (X k)) ∈ 𝒢'.𝒜 (wZ k)) ∧
      ∀ (v : T'), ιL (ιP (MvPolynomial.C hs * ∏ k : Fin e₁, X (Fin.castAdd e₂ k))) * v = 1 → ∀ l : Fin J → ℤ,
        (∀ (y : MvPolynomial (Fin (e₁ + e₂)) S) (k : ℕ),
          (∀ μ, y.coeff μ ∈ 𝒢.𝒜 (l + k • (d + ∑ i : Fin e₁, wZ (Fin.castAdd e₂ i)) - WeightedLimitGrading.monomialWeight wZ μ)) →
          ιL (ιP y) * v ^ k ∈ 𝒢'.𝒜 l) ∧
        ∀ z ∈ 𝒢'.𝒜 l, ∀ M : ℕ, ∃ (y : MvPolynomial (Fin (e₁ + e₂)) S) (k : ℕ),
          (∀ μ, y.coeff μ ∈ 𝒢.𝒜 (l + k • (d + ∑ i : Fin e₁, wZ (Fin.castAdd e₂ i)) - WeightedLimitGrading.monomialWeight wZ μ)) ∧
          z - ιL (ιP y) * v ^ k ∈ C'.completionIdeal ^ M := by
  classical
  set dh : Fin J → ℤ := d + ∑ i : Fin e₁, wZ (Fin.castAdd e₂ i) with hdh
  let 𝒢₀ : GradedModPowers S C.completionIdeal J := ⟨𝒢.𝒜, 𝒢.graded, 𝒢.closed⟩
  let ι₁ : S →+* T := ιP.comp MvPolynomial.C
  let bv : Fin (e₁ + e₂) → T := fun k => ιP (X k)
  have hev : ∀ y, eval₂Hom ι₁ bv y = ιP y := fun y =>
    RingHom.congr_fun (ringHom_ext (f := eval₂Hom ι₁ bv) (g := ιP) (fun s => by simp [ι₁]) (fun i => by simp [bv])) y
  have hI1 : C.completionIdeal.map ι₁ = Ideal.span {(p : T), ιP (MvPolynomial.C C.monomial)} := by
    rw [StrictLogChart.completionIdeal, Ideal.map_span, Set.image_pair, map_natCast]; rfl
  have hc3 : ∀ (M : ℕ) (z : T), ∃ y, z - eval₂Hom ι₁ bv y ∈ (C.completionIdeal.map ι₁) ^ M := fun M z => by
    obtain ⟨y, hy⟩ := hP.surj M z
    exact ⟨y, by rw [hev, hI1]; exact hy⟩
  have hinj : ∀ (M : ℕ) (y : MvPolynomial (Fin (e₁ + e₂)) S), eval₂Hom ι₁ bv y ∈ (C.completionIdeal.map ι₁) ^ M →
      y ∈ (C.completionIdeal.map MvPolynomial.C) ^ M := fun M y hy => by
    rw [hev, hI1] at hy; exact hP.inj M y hy
  obtain ⟨𝒢P, hA, hinP, hbv⟩ := WeightedLimitGrading.exists_gradedModPowers_weightedLimitSubgroup 𝒢₀ ι₁ bv wZ hc3 hinj
  have hcc0 : C.completionIdeal.map ι₁ = C₀.completionIdeal := by rw [hI1, StrictLogChart.completionIdeal, h0x]
  let 𝒢P' : GradedModPowers T C₀.completionIdeal J := castIdeal 𝒢P hcc0
  have hprod : ∀ s : Finset (Fin e₁), ∏ k ∈ s, bv (Fin.castAdd e₂ k) ∈ 𝒢P'.𝒜 (∑ k ∈ s, wZ (Fin.castAdd e₂ k)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using GradingModPowers.one_mem_homogeneous_zero 𝒢P'
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact GradingModPowers.mul_mem_homogeneous 𝒢P' (hbv _) ih
  have hh : ιP (MvPolynomial.C hs * ∏ k : Fin e₁, X (Fin.castAdd e₂ k)) ∈ 𝒢P'.𝒜 dh := by
    rw [map_mul, map_prod]
    exact GradingModPowers.mul_mem_homogeneous 𝒢P' (hinP d hs hsd) (hprod Finset.univ)
  obtain ⟨v₀, hv₀⟩ := hL.unit.exists_right_inv
  have hcT : C₀.completionIdeal.map ιL = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.adicIdeal C₀ ιL := by
    rw [StrictLogChart.completionIdeal, Ideal.map_span, Set.image_pair, map_natCast]; rfl
  obtain ⟨𝒢L, hin, hout⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAwayLocalization.exists_gradedModPowers_away 𝒢P' ιL hh hv₀
    (fun M z => by rw [hcT]; exact hL.surj M z) (fun M s hs' => by rw [hcT] at hs'; exact hL.inj M s hs')
  have hcc' : C₀.completionIdeal.map ιL = C'.completionIdeal := by
    rw [hcT, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.adicIdeal, StrictLogChart.completionIdeal, h'x, h0x]
  let 𝒢L' : GradedModPowers T' C'.completionIdeal J := castIdeal 𝒢L hcc'
  have hθ : ∀ l s, s ∈ 𝒢P'.𝒜 l → ιL s ∈ 𝒢L'.𝒜 l := fun l s hs' => by
    have := hin l s 0 (by simpa using hs')
    rw [pow_zero, mul_one] at this; exact this
  let 𝒢' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) C' J :=
    { 𝒜 := 𝒢L'.𝒜, graded := 𝒢L'.graded, closed := 𝒢L'.closed, wt := Fin.append 𝒢.wt wZ,
      ht := fun l => by
        refine Fin.addCases (fun i => ?_) (fun k => ?_) l
        · rw [ht', Fin.append_left]; exact hθ _ _ (hinP _ _ (𝒢.ht i))
        · rw [hz', Fin.append_right]; exact hθ _ _ (hbv k)
      equation_mem_zero := by rw [h'F]; exact hθ _ _ (hinP _ _ 𝒢.equation_mem_zero) }
  refine ⟨𝒢', rfl, fun l s hs' => hθ _ _ (hinP _ _ hs'), fun k => hθ _ _ (hbv k), fun v hv l => ⟨?_, ?_⟩⟩
  · have hvv : v = v₀ := by
      calc v = v * (ιL (ιP (MvPolynomial.C hs * ∏ k : Fin e₁, X (Fin.castAdd e₂ k))) * v₀) := by rw [hv₀, mul_one]
        _ = v₀ := by rw [← mul_assoc, mul_comm v, hv, one_mul]
    intro y k hy
    rw [hvv]
    refine hin l (ιP y) k ?_
    show ιP y ∈ 𝒢P.𝒜 (l + k • dh)
    rw [hA]
    intro M
    exact ⟨y, hy, by rw [hev, sub_self]; exact zero_mem _⟩
  · have hvv : v = v₀ := by
      calc v = v * (ιL (ιP (MvPolynomial.C hs * ∏ k : Fin e₁, X (Fin.castAdd e₂ k))) * v₀) := by rw [hv₀, mul_one]
        _ = v₀ := by rw [← mul_assoc, mul_comm v, hv, one_mul]
    intro z hz M
    obtain ⟨s, k, hs', e⟩ := hout l z hz M
    have hs'' : s ∈ WeightedLimitGrading.weightedLimitSubgroup 𝒢₀ ι₁ bv wZ (l + k • dh) := by rw [← hA]; exact hs'
    obtain ⟨y, hy, e'⟩ := hs'' M
    refine ⟨y, k, hy, ?_⟩
    rw [hvv]
    have h2 : ιL (s - ιP y) ∈ C'.completionIdeal ^ M := by
      rw [← hcc', ← Ideal.map_pow, ← hcc0]
      rw [hev] at e'
      exact Ideal.mem_map_of_mem ιL e'
    have e2 : z - ιL (ιP y) * v₀ ^ k = (z - ιL s * v₀ ^ k) + ιL (s - ιP y) * v₀ ^ k := by rw [map_sub]; ring
    rw [e2, ← hcc']
    refine Ideal.add_mem _ e (Ideal.mul_mem_right _ _ ?_)
    rw [hcc']; exact h2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ZariskiChartOverMixedLaurentExtension
