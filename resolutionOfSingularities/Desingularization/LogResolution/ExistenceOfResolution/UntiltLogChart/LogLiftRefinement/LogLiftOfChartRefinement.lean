import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.LogLiftOfSurjectiveChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverse
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverseChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverseLocalizationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.EtaleBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.EtaleBaseChangeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.MonomialPullback
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.LogLiftOfChartRefinement
section
open MvPolynomial
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.pow_eq_pow_mul_unit {M : Type*} [CommMonoid M] (x : M) (a b : ℕ) (h : a = b ∨ IsUnit x) :
    ∃ e, IsUnit e ∧ x ^ a = x ^ b * e := by
  rcases h with rfl | ⟨u, rfl⟩
  · exact ⟨1, isUnit_one, (mul_one _).symm⟩
  · refine ⟨((u ^ a * u⁻¹ ^ b : Mˣ) : M), Units.isUnit _, ?_⟩
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    group

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.exists_logLift_of_chart_refinement {j : ℕ} (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K j) {U U' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart F.p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) U)
    (c' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart F.p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) U') (A1 : Subalgebra k K) (hA1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A1)
    (hA1sub : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A1 ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c'.A) {S2 : Type u} [CommRing S2]
    (τ2 : MvPolynomial (Fin c'.n) ℤ →+* S2) (hFE : τ2.FormallyEtale) (hEFT : τ2.EssFiniteType)
    (Φ0 : c.S →+* S2) (ρ2 : S2 →+* A1) (hρ2s : Function.Surjective ρ2) (g2 : S2)
    (hker : RingHom.ker ρ2 = Ideal.span {(F.p : S2) - (∏ l, τ2 (X l) ^ c'.C.α l) * g2})
    (hg2 : c'.C.g = 0 → g2 = 0)
    (hρτ : ∀ l, ((ρ2 (τ2 (X l)) : A1) : K) = ((c'.σ (c'.C.coord l) : c'.A) : K))
    (hΦψ : ∀ s, ((ρ2 (Φ0 s) : A1) : K) = ((c.σ s : c.A) : K))
    (a : Fin c.n → Fin c'.n → ℕ) (ha0 : ∀ i ∈ c.C.xs, ∀ l, l ∉ c'.C.xs → a i l = 0) (U2 : Fin c.n → S2)
    (hΦt : ∀ i ∈ c.C.xs, Φ0 (c.C.coord i) = (∏ l, τ2 (X l) ^ a i l) * U2 i)
    (v : S2) (hv : Φ0 (c.C.equation F.p) = v * ((F.p : S2) - (∏ l, τ2 (X l) ^ c'.C.α l) * g2))
    (R' : Subalgebra k K) (q1 : Ideal A1) (hq1 : q1.IsPrime) (hR' : R' = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A1 q1) (hvq : ρ2 v ∉ q1)
    (hU2 : ∀ i ∈ c.C.xs, ρ2 (U2 i) ∉ q1) (hAA1 : c.A ≤ A1)
    (hbad : ∀ l, (∑ i ∈ c.C.xs, c.C.α i * a i l) ≠ c'.C.α l → ρ2 (τ2 (X l)) ∉ q1) :
    ∃ (c'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart F.p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) U') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom F.p c.C c''.C), R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c''.A ∧
      c.A ≤ c''.A ∧ (∀ s, ((c''.σ (L.Φ s) : c''.A) : K) = ((c.σ s : c.A) : K)) ∧
      (c'.C.g = 0 → c''.C.g = 0) ∧ (Φ0.FiniteType → L.Φ.FiniteType) ∧
      ∃ h : c''.n = c'.n, (∀ i, i ∈ c''.C.xs ↔ finCongr h i ∈ c'.C.xs) ∧
        (∀ i, c''.C.α i = c'.C.α (finCongr h i)) ∧
        ∀ i, ((c''.σ (c''.C.coord i) : c''.A) : K) = ((c'.σ (c'.C.coord (finCongr h i)) : c'.A) : K) := by
  classical
  set β : Fin c'.n → ℕ := fun l => ∑ i ∈ c.C.xs, c.C.α i * a i l with hβ
  set bad := Finset.univ.filter (fun l => β l ≠ c'.C.α l) with hbad_def
  let s2 : S2 := v * (∏ i ∈ c.C.xs, U2 i) * ∏ l ∈ bad, τ2 (X l)
  have hs2q : ρ2 s2 ∉ q1 := by
    simp only [s2, map_mul, map_prod]
    intro h
    rcases hq1.mem_or_mem h with h | h
    · rcases hq1.mem_or_mem h with h | h
      · exact hvq h
      · obtain ⟨i, hi, hiq⟩ := (hq1.prod_mem_iff).1 h
        exact hU2 i hi hiq
    · obtain ⟨l, hl, hlq⟩ := (hq1.prod_mem_iff).1 h
      exact hbad l (Finset.mem_filter.1 hl).2 hlq
  have hs2ne : ((ρ2 s2 : A1) : K) ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.coe_ne_zero_of_not_mem hs2q
  obtain ⟨σ3, hσ3s, hσ3k, hσ3c⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.exists_surjective_localization_away_adjoinInv ρ2 hρ2s _ hker s2 hs2ne
  let ι : S2 →+* Localization.Away s2 := algebraMap S2 (Localization.Away s2)
  have hA3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isNormalAffineChart_adjoinInv_and_spec_eq hA1 (ρ2 s2).2 hs2ne
  have hfe3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.formallyEtale_essFiniteType_comp_localization_away τ2 hFE hEFT s2
  have hunit : ∀ x : S2, x ∣ s2 → IsUnit (ι x) := fun x hx =>
    isUnit_of_dvd_unit (map_dvd ι hx) (IsLocalization.Away.algebraMap_isUnit s2)
  have hvU : IsUnit (ι v) :=
    hunit v ⟨(∏ i ∈ c.C.xs, U2 i) * ∏ l ∈ bad, τ2 (X l), by simp only [s2]; ring⟩
  have hUU : ∀ i ∈ c.C.xs, IsUnit (ι (U2 i)) := fun i hi =>
    hunit _ ((Finset.dvd_prod_of_mem U2 hi).trans ⟨v * ∏ l ∈ bad, τ2 (X l), by simp only [s2]; ring⟩)
  have hbadU : ∀ l ∈ bad, IsUnit (ι (τ2 (X l))) := fun l hl =>
    hunit _ ((Finset.dvd_prod_of_mem (fun l => τ2 (X l)) hl).trans
      ⟨v * ∏ i ∈ c.C.xs, U2 i, by simp only [s2]; ring⟩)
  have hE : ∀ l, ∃ e, IsUnit e ∧ ι (τ2 (X l)) ^ β l = ι (τ2 (X l)) ^ c'.C.α l * e := fun l => by
    by_cases hl : β l = c'.C.α l
    · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.pow_eq_pow_mul_unit _ _ _ (Or.inl hl)
    · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.pow_eq_pow_mul_unit _ _ _ (Or.inr (hbadU l (Finset.mem_filter.2 ⟨Finset.mem_univ l, hl⟩)))
  choose E hEU hEe using hE
  let C'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart c'.n (Localization.Away s2) :=
    { xs := c'.C.xs
      τ := ι.comp τ2
      etale := hfe3.1
      eft := hfe3.2
      α := c'.C.α
      α_pos := c'.C.α_pos
      α_zero := c'.C.α_zero
      g := ι g2 }
  have hCt : ∀ l, C''.coord l = ι (τ2 (X l)) := fun l => rfl
  have hmon : Φ0 (∏ i, c.C.coord i ^ c.C.α i) =
      (∏ l, τ2 (X l) ^ β l) * ∏ i ∈ c.C.xs, U2 i ^ c.C.α i := by
    rw [map_prod]; simp_rw [map_pow]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.prod_pow_eq_monomial_mul_prod c.C.xs c.C.α c.C.α_zero a (fun l => τ2 (X l)) U2 (fun i => Φ0 (c.C.coord i)) hΦt
  have hFF'' : C''.equation F.p = ι ((F.p : S2) - (∏ l, τ2 (X l) ^ c'.C.α l) * g2) := by
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, hCt, map_sub, map_mul, map_natCast, map_prod, map_pow]
    rfl
  have hX2 : ((σ3 (∏ l, C''.coord l ^ C''.α l) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv A1 ((ρ2 s2 : A1) : K)) : K) =
      ((c'.σ (∏ l, c'.C.coord l ^ c'.C.α l) : c'.A) : K) := by
    have e : (∏ l, C''.coord l ^ C''.α l) = ι (∏ l, τ2 (X l) ^ c'.C.α l) := by
      simp only [hCt, map_prod, map_pow]; rfl
    rw [e, hσ3c]
    simp only [map_prod, map_pow]; push_cast; simp only [hρτ]
  have hspec : ∀ R2 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv A1 ((ρ2 s2 : A1) : K)), R2 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A1 := fun R2 hR2 => by
    rw [hA3.2] at hR2; exact hR2.1
  let c'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart F.p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) U' :=
    { n := c'.n
      S := Localization.Away s2
      C := C''
      A := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv A1 ((ρ2 s2 : A1) : K)
      chart := hA3.1
      sub := fun R2 hR2 => c'.sub (hA1sub (hspec R2 hR2))
      σ := σ3
      surj := hσ3s
      ker := by
        rw [hσ3k, Ideal.map_span, Set.image_singleton, hFF'']
      pi := fun R2 hR2 => by
        rw [c'.pi R2 (hA1sub (hspec R2 hR2)), hX2] }
  have hwU : IsUnit (ι (∏ i ∈ c.C.xs, U2 i ^ c.C.α i) * ∏ l, E l) := by
    refine IsUnit.mul ?_ (IsUnit.prod_iff.2 (fun l _ => hEU l))
    rw [map_prod]
    exact IsUnit.prod_iff.2 (fun i hi => by rw [map_pow]; exact (hUU i hi).pow _)
  let L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom F.p c.C c''.C :=
    { Φ := ι.comp Φ0
      a := fun i l => if i ∈ c.C.xs then a i l else 0
      a_zero := fun i l hl => by
        split_ifs with hi
        · exact ha0 i hi l hl
        · rfl
      u := fun i => if i ∈ c.C.xs then ι (U2 i) else 1
      u_unit := fun i => by
        split_ifs with hi
        · exact hUU i hi
        · exact isUnit_one
      hx := fun i hi => by
        simp only [hi, if_true, RingHom.comp_apply, hΦt i hi, map_mul, map_prod, map_pow]
        rfl
      v := ι v
      v_unit := hvU
      map_relation := by
        show ι (Φ0 (c.C.equation F.p)) = ι v * C''.equation F.p
        rw [hFF'', hv, map_mul]
      wπ := ι (∏ i ∈ c.C.xs, U2 i ^ c.C.α i) * ∏ l, E l
      wπ_unit := hwU
      hπ := by
        show ι (Φ0 (∏ i, c.C.coord i ^ c.C.α i)) = (∏ l, C''.coord l ^ C''.α l) * _
        rw [hmon, map_mul, map_prod]
        simp only [map_pow, hEe, hCt]
        rw [Finset.prod_mul_distrib]
        ring }
  refine ⟨c'', L, ?_, hAA1.trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.le_adjoinInv A1 _), fun s => ?_, fun h => ?_, fun h => ?_, rfl,
    fun i => ?_, fun i => ?_, fun i => ?_⟩
  · show R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv A1 ((ρ2 s2 : A1) : K))
    rw [hA3.2]
    refine ⟨⟨q1, hq1, hR'⟩, ?_⟩
    rw [hR']; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isUnitIn_localizationAt_of_not_mem hs2q
  · show ((σ3 (ι (Φ0 s)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv A1 ((ρ2 s2 : A1) : K)) : K) = _
    rw [hσ3c, hΦψ]
  · show ι g2 = 0
    rw [hg2 h, map_zero]
  · exact RingHom.FiniteType.comp (RingHom.finiteType_holdsForLocalizationAway (R := S2) _ s2) h
  · simp only [finCongr_refl, Equiv.refl_apply]; exact Iff.rfl
  · simp only [finCongr_refl, Equiv.refl_apply]; rfl
  · simp only [finCongr_refl, Equiv.refl_apply]
    show ((σ3 (ι (τ2 (X i))) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv A1 ((ρ2 s2 : A1) : K)) : K) = _
    rw [hσ3c, hρτ]

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.LogLiftOfChartRefinement
