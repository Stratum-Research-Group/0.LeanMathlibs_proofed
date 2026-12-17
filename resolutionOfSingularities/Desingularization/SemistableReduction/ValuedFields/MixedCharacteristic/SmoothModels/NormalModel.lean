import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.CloseRootsAlgebraicClosure
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SmoothModels.CoefficientBound
import Desingularization.SemistableReduction.ValuedFields.Charts.StandardChartDefs
import Desingularization.SemistableReduction.ValuedFields.Charts.Basic
import Desingularization.SemistableReduction.ValuedFields.LocalUniformizationComposition.ReductionPrinciples
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.StandardModelRefinement
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ValuationProperties
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CountBound
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ChartExpansion Desingularization.SemistableReduction.RegularModels.ChartExpansion.Closeness

theorem existsNormalModel {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    {p : ℕ} [Fact p.Prime] (hS : ValuationCharts.IsStandardChart k Ω w)
    (hDu : ValuationCharts.IsDualBasis k Ω w) (hK1 : ReductionImplications.ReductionSteps.IsResidueReducible k Ω w p) (hT : HighestTermValue Ω w) (hC : ReductionImplications.ReductionSteps.ExistsSmoothModelOfCountable k Ω w p)
    (hE : ExchangeCondition k Ω w) (hTay : TaylorExpansion k Ω w) (hN : RefinedStandardForm k Ω w) (hU : CountDescentCondition k Ω w) (hRef : IsRefinement k Ω w) :
    ReductionImplications.ReductionSteps.ExistsNormalModel k Ω w p := by
  intro l K T a j d κ ψ hLocalUniformization hValuedFunctionField hTr hSame hK hT1 hj ha hal1 hψ0 hpκ hκ1 hpσ hσκ hκ hPmin hcnt hBelow A hA Ψ hΨ
  classical
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hq0 : 0 < p ^ j := pow_pos (by omega) j
  have hTq : T ^ p ^ j ≠ a := by
    intro h
    apply hTr
    refine isAlgebraic_of_isRoot (f := X ^ p ^ j - Polynomial.C a) (fun n => ?_)
      (X_pow_sub_C_ne_zero hq0 a) (by simp [h])
    rw [coeff_sub, coeff_X_pow, coeff_C]
    exact sub_mem (by split_ifs <;> simp) (by split_ifs <;> simp [ha])
  have hσ0 : 0 < w (T ^ p ^ j - a) := (w.pos_iff).2 (sub_ne_zero.2 hTq)
  have hκ0 : 0 < κ := by
    rcases eq_or_lt_of_le (zero_le : 0 ≤ κ) with h | h
    · rw [← h] at hσκ; simp at hσκ
    · exact h
  have ha0 : a ≠ 0 := by
    rintro rfl
    have := hκ 0 l.zero_mem
    rw [zero_pow (by omega), sub_zero, map_zero] at this
    exact absurd hκ0 (not_lt.2 this)
  set CC : Finset Ω := ψ.biUnion fun P => P.coeffs with hCC
  set A1 : Subalgebra (valuationRing k w) Ω := Algebra.adjoin (valuationRing k w) (insert a (CC : Set Ω)) with hA1
  have hcoeffs : ∀ c ∈ CC, c ∈ l ∧ c ≠ 0 ∧ w c ≤ 1 := by
    intro c hc
    obtain ⟨P, hP, hc⟩ := Finset.mem_biUnion.1 hc
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.1 hc
    exact ⟨((hψ0 P hP).2 n).1, mem_support_iff.1 hn, ((hψ0 P hP).2 n).2⟩
  have hA1l : ∀ g ∈ A1, g ∈ l := fun g hg =>
    (Algebra.adjoin_le (S := l.toSubalgebra.restrictScalars (valuationRing k w))
      (Set.insert_subset ha fun c hc => (hcoeffs c hc).1)) hg
  have hψA1 : ∀ P ∈ ψ, ∀ n, P.coeff n ∈ A1 := by
    intro P hP n
    by_cases h : P.coeff n = 0
    · rw [h]; exact A1.zero_mem
    · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _
        (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨P, hP, coeff_mem_coeffs h⟩)))
  have haA1 : a ∈ A1 := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hA11 : ∀ g ∈ A1, w g ≤ 1 := ValuationSubringAdjoin.adjoin_le_one (by
    intro x hx
    rcases hx with rfl | hx
    · exact hal1
    · exact (hcoeffs x hx).2.2)
  choose! NN mm hNN hmm hTopP using fun P (hP : P ∈ ψ) =>
    hC l A1 T a P j κ (fun g hg => ⟨hA1l g hg, hA11 g hg⟩) hT1 haA1 (hψ0 P hP).1 (hψA1 P hP) hTq hj hκ1 hpσ hσκ hPmin
  set NA : Finset Ω := ψ.biUnion NN with hNA
  set LL : Finset Ω := Ψ ∪ NA ∪ {a} ∪ CC with hLL
  obtain ⟨S0, hS0A, hS0⟩ := hLocalUniformization A hA LL (by
    intro c hc
    simp only [hLL, hNA, Finset.mem_union, Finset.mem_singleton] at hc
    rcases hc with ((hc | hc) | rfl) | hc
    · exact hΨ c hc
    · obtain ⟨P, hP, hc⟩ := Finset.mem_biUnion.1 hc
      exact ⟨hA1l _ (hNN P hP c hc).1, (hNN P hP c hc).2⟩
    · exact ⟨ha, ha0⟩
    · exact ⟨(hcoeffs c hc).1, (hcoeffs c hc).2.1⟩)
  have hκ2 : 0 < κ ^ 2 := pow_pos hκ0 2
  obtain ⟨δ, hδσ, hδ1⟩ := exists_between ((div_lt_one hκ2).2 hσκ)
  have hσδ : w (T ^ p ^ j - a) < δ * κ ^ 2 := (div_lt_iff₀ hκ2).1 hδσ
  obtain ⟨S, -, hSees, -, -, -, hDen, hxδ, -, -⟩ := hRef l S0 LL (fun c hc => (hS0 c hc).1) δ hδ1
  have hSA : S.HasDenominatorsOver A := hDen A hS0A
  have hnuδ : ∀ i, δ ≤ w (S.valuation i) := by
    intro i
    rcases i with j0 | j0
    · exact hxδ j0
    · show δ ≤ w 1
      rw [map_one]; exact hδ1.le
  have haR : a ∈ S.R := (hSees a (by simp [hLL])).2.1 hal1
  have hψR : ∀ P ∈ ψ, ∀ n, P.coeff n ∈ S.R := by
    intro P hP n
    by_cases h : P.coeff n = 0
    · rw [h]; exact S.R.zero_mem
    · exact (hSees _ (by
        simp only [hLL, Finset.mem_union]
        exact Or.inr (Finset.mem_biUnion.2 ⟨P, hP, coeff_mem_coeffs h⟩))).2.1 ((hψ0 P hP).2 n).2
  have hA1S : A1 ≤ S.R := Algebra.adjoin_le (Set.insert_subset haR fun c hc => by
    obtain ⟨P, hP, hc⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hc)
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hc; exact hψR P hP n)
  obtain ⟨hAI, θ, G, hStd⟩ := hS l S
  obtain ⟨Gt, hGt⟩ := exists_lift S hStd.2.1
  obtain ⟨dd, hdd⟩ := (hDu l S).1
  obtain ⟨i, hi⟩ := hK1 l S dd hdd ⟨a, ha⟩ κ hal1 hpκ hκ
  have hz : T ^ p ^ j ∈ Algebra.adjoin (valuationRing k w) (grading S i T) :=
    pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) _
  have hlt : w (T ^ p ^ j - a) < w (S.valuation i) * w (dd i ⟨a, ha⟩) ^ 2 :=
    hσδ.trans_le (mul_le_mul' (hnuδ i) (pow_le_pow_left₀ zero_le hi 2))
  obtain ⟨w₀, θ₀, q, f, hroot, hθθ, hdia1, hclose, hclose2, hsig, hfc, hfar, hw0l', hθ0l'⟩ :=
    hE l S θ G Gt dd i ⟨a, ha⟩ T (T ^ p ^ j) hStd hGt hdd haR hz hlt
  obtain ⟨hnuAt, hnu0, hnu1⟩ := valuation_spec S i w₀ _ hdia1 hclose
  have hnuAt0 : valuationAt S i w₀ ≠ 0 := by
    intro h; rw [h, map_zero] at hnuAt; rw [← hnuAt] at hnu0; exact lt_irrefl _ hnu0
  set U' := (S.parameter i - w₀) / valuationAt S i w₀ with hU'
  have hti : S.parameter i = w₀ + valuationAt S i w₀ * U' := by rw [hU']; field_simp; ring
  have hU'w : w U' = w (S.parameter i - w₀) / w (S.valuation i) := by rw [hU', map_div₀, hnuAt]
  have hrδ : w U' < w (dd i ⟨a, ha⟩) := by
    rw [hU'w, div_lt_iff₀ hnu0, mul_comm]; exact hclose
  have hrσ : w U' * w (dd i ⟨a, ha⟩) ≤ w (T ^ p ^ j - a) := by
    rw [hU'w, div_mul_eq_mul_div, div_le_iff₀ hnu0, mul_comm (w (T ^ p ^ j - a))]; exact hclose2
  have hd0 : 0 < w (dd i ⟨a, ha⟩) := hκ0.trans_le hi
  have hU'ρ : w U' < w (S.valuation i) * w (dd i ⟨a, ha⟩) := by
    have h1 : w U' * w (dd i ⟨a, ha⟩) < (w (S.valuation i) * w (dd i ⟨a, ha⟩)) * w (dd i ⟨a, ha⟩) := by
      calc w U' * w (dd i ⟨a, ha⟩) ≤ w (T ^ p ^ j - a) := hrσ
        _ < w (S.valuation i) * w (dd i ⟨a, ha⟩) ^ 2 := hlt
        _ = _ := by ring
    exact lt_of_mul_lt_mul_right h1 zero_le
  have hU'1 : w U' < 1 := hrδ.trans_le hdia1
  have hU'κ : w U' < κ := by
    have h1 : w U' * κ < κ * κ := by
      calc w U' * κ ≤ w U' * w (dd i ⟨a, ha⟩) := by gcongr
        _ ≤ w (T ^ p ^ j - a) := hrσ
        _ < κ ^ 2 := hσκ
        _ = κ * κ := sq κ
    exact lt_of_mul_lt_mul_right h1 zero_le
  have hr2 : w U' ^ 2 < w (T ^ p ^ j - a) := by
    rcases eq_or_lt_of_le (zero_le : 0 ≤ w U') with h | h
    · rw [← h]; simpa using hσ0
    · rw [sq]; exact (mul_lt_mul_of_pos_left hrδ h).trans_le hrσ
  have hθR : θ ∈ S.R := by
    rw [hStd.2.2.2.2.2]
    exact le_center _ ((le_sup_right : Algebra.adjoin (valuationRing k w) {θ} ≤ S.base ⊔ Algebra.adjoin (valuationRing k w) {θ})
      (Algebra.subset_adjoin (Set.mem_singleton θ)))
  have hθ1 : w θ ≤ 1 := S.le_one hθR
  have hθ01 : w θ₀ ≤ 1 := le_one_of_close hθ1 (by rw [w.map_sub_swap]; exact hθθ.le)
  have htw0 : w (S.parameter i - w₀) < 1 := hclose.trans_le (mul_le_one' hnu1 hdia1)
  have hw01 : w w₀ ≤ 1 := le_one_of_close (S.le_one (S.t_mem i)) (by rw [w.map_sub_swap]; exact htw0.le)
  have hupd1 : ∀ o, w (Desingularization.SemistableReduction.RegularModels.ChartExpansion.update S i w₀ o) ≤ 1 :=
    update_mem S i (P := fun x => w x ≤ 1) w₀ hw01 (fun j' _ => S.le_one (S.t_mem j'))
      (by rw [basePointAt_norm S i w₀ hnuAt]; exact S.x0_mem.2.le)
  obtain ⟨Θ, hΘc, hΘt, hΘθ, hΘrem, hΘθr, hΘtop⟩ :=
    hTay l S θ G Gt i w₀ θ₀ U' hAI hStd hGt hti hU'1 hroot hθθ
  set Rp : Subalgebra (valuationRing k w) Ω := center w (Algebra.adjoin (valuationRing k w) (insert T (insert θ (insert θ₀ (insert U'
    (Set.range (Desingularization.SemistableReduction.RegularModels.ChartExpansion.update S i w₀))))))) with hRp
  have hsmallRp : center w (Algebra.adjoin (valuationRing k w) (insert θ (insert θ₀ (insert U' (Set.range (Desingularization.SemistableReduction.RegularModels.ChartExpansion.update S i w₀)))))) ≤ Rp :=
    center_mono (Algebra.adjoin_mono (Set.subset_insert _ _))
  have hTRp : T ∈ Rp := le_center _ (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hRp1 : ∀ g ∈ Rp, w g ≤ 1 := by
    refine center_le_one (ValuationSubringAdjoin.adjoin_le_one ?_)
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_range] at hx
    rcases hx with rfl | rfl | rfl | rfl | ⟨o, rfl⟩
    · exact hT1
    · exact hθ1
    · exact hθ01
    · exact hU'1.le
    · exact hupd1 o
  let sg : S.R →ₐ[valuationRing k w] Ω :=
    { (PowerSeries.constantCoeff (R := Ω)).comp Θ.toRingHom with
      commutes' := fun c => by simp [PowerSeries.algebraMap_apply] }
  have hsg : ∀ g, sg g = PowerSeries.coeff 0 (Θ g) := fun g => by
    simp [sg, PowerSeries.coeff_zero_eq_constantCoeff]
  have hc0 : PowerSeries.coeff 0 (Θ ⟨a, haR⟩) = T ^ p ^ j := by
    rw [← hsg]
    exact hsig sg (fun j' g hg => by rw [hsg]; exact hΘt (some j') g hg)
      (fun g hg => by rw [hsg]; exact hΘθ g hg) ⟨a, haR⟩ rfl
  set a1 := PowerSeries.coeff 1 (Θ ⟨a, haR⟩) with ha1
  obtain ⟨s2, hs2, ea⟩ := hΘrem ⟨a, haR⟩ 2
  rw [eval_trunc_two, hc0, ← ha1] at ea
  have hg : T ^ p ^ j - a = (-a1) * U' + U' ^ 2 * (-s2) := by
    have : (a : Ω) = ((⟨a, haR⟩ : S.R) : Ω) := rfl
    rw [this, ea]; ring
  have hs21 : w s2 ≤ 1 := hRp1 _ (hsmallRp hs2)
  have hrem2 : w (U' ^ 2 * (-s2)) < w (T ^ p ^ j - a) := by
    rw [map_mul, w.map_neg, map_pow]
    exact (mul_le_of_le_one_right zero_le hs21).trans_lt hr2
  have ha1r : w a1 * w U' = w (T ^ p ^ j - a) := by
    have e1 : (-a1) * U' = (T ^ p ^ j - a) - U' ^ 2 * (-s2) := by rw [hg]; ring
    have := congrArg w e1
    rw [Valuation.map_sub_eq_of_lt_left _ hrem2, map_mul, w.map_neg] at this
    exact this
  have hrpos : 0 < w U' := by
    rcases eq_or_lt_of_le (zero_le : 0 ≤ w U') with h | h
    · rw [← h, mul_zero] at ha1r; rw [← ha1r] at hσ0; exact absurd hσ0 (lt_irrefl 0)
    · exact h
  have hra1 : w U' < w a1 := by
    have : w U' * w U' < w a1 * w U' := by rw [ha1r, ← sq]; exact hr2
    exact lt_of_mul_lt_mul_right this zero_le
  have hco : ∀ n, PowerSeries.coeff n (PowerSeries.C (T ^ p ^ j) - Θ ⟨a, haR⟩) =
      if n = 0 then 0 else - PowerSeries.coeff n (Θ ⟨a, haR⟩) := by
    intro n; rw [map_sub, PowerSeries.coeff_C]; split_ifs with h
    · subst h; rw [hc0, sub_self]
    · rw [zero_sub]
  have hbig : ∀ n, 2 ≤ n → w (PowerSeries.coeff n (PowerSeries.C (T ^ p ^ j) - Θ ⟨a, haR⟩)) * w U' ^ n <
      w (T ^ p ^ j - a) := by
    intro n hn
    rw [hco, if_neg (by omega), w.map_neg]
    calc _ ≤ 1 * w U' ^ n := mul_le_mul_of_nonneg_right (hΘc _ _).2 zero_le
      _ ≤ w U' ^ 2 := by rw [one_mul]; exact pow_le_pow_of_le_one zero_le hU'1.le hn
      _ < _ := hr2
  have hTopa : HighestTerm w (w U') (PowerSeries.C (T ^ p ^ j) - Θ ⟨a, haR⟩) 1 (w (T ^ p ^ j - a)) := by
    refine ⟨?_, fun n => ?_, fun n hn => hbig n hn⟩
    · rw [hco, if_neg one_ne_zero, w.map_neg, pow_one]; exact ha1r
    · rcases n with _ | _ | n
      · rw [hco, if_pos rfl]; simp
      · show w (PowerSeries.coeff 1 _) * w U' ^ 1 ≤ _
        rw [hco, if_neg one_ne_zero, w.map_neg, pow_one, ha1r]
      · exact (hbig _ (by omega)).le
  choose! φ hφ using fun P (hP : P ∈ ψ) => (mem_lifts P).1
    ((lifts_iff_coeff_lifts (f := S.R.val.toRingHom) P).2 fun n => ⟨⟨_, hψR P hP n⟩, rfl⟩)
  choose! γP hγP0 hTopF using fun P (hP : P ∈ ψ) =>
    hTopP P hP S.R hA1S Θ (w U') hrpos hU'κ (fun g n => (hΘc g n).2)
      (fun g hg => by
        obtain rfl : g = ⟨a, haR⟩ := Subtype.ext hg
        exact hTopa)
      (fun g hg => by
        have hmono : S.monomial g := (hSees _ (by
          simp only [hLL, hNA, Finset.mem_union]
          exact Or.inl (Or.inl (Or.inr (Finset.mem_biUnion.2 ⟨P, hP, hg⟩))))).1
        have hco := coeff_le_of_bound (fun r hr => hΘtop r hr g hmono)
        exact ⟨coeff_zero_close (hNN P hP _ hg).2 hrpos hU'1 hco (fun N => by
          obtain ⟨s, hs, e⟩ := hΘrem g N
          exact ⟨s, hRp1 _ (hsmallRp hs), e⟩), hco⟩)
      (φ P) (hφ P hP)
  have hψT : ∀ P ∈ ψ, P.eval T ≠ 0 := fun P hP h =>
    hTr (isAlgebraic_of_isRoot (fun n => ((hψ0 P hP).2 n).1) (hψ0 P hP).1 h)
  choose! n0 hn0 using fun P (hP : P ∈ ψ) => NNReal.exists_pow_lt_of_lt_one ((w.pos_iff).2 (hψT P hP)) hU'1
  set N' := ψ.sup (fun P => max (n0 P) (mm P + 1)) with hN'
  have hN'le : ∀ P ∈ ψ, max (n0 P) (mm P + 1) ≤ N' := fun P hP =>
    Finset.le_sup (f := fun P => max (n0 P) (mm P + 1)) hP
  have hrN' : ∀ P ∈ ψ, w U' ^ N' < w (P.eval T) := fun P hP =>
    (pow_le_pow_of_le_one zero_le hU'1.le ((le_max_left _ _).trans (hN'le P hP))).trans_lt (hn0 P hP)
  set ψ' : Polynomial Ω → Polynomial Ω :=
    fun P => PowerSeries.trunc N' ((φ P).eval₂ Θ.toRingHom (PowerSeries.C T)) with hψ'
  have hψ'f : ∀ P ∈ ψ, ψ' P ≠ 0 ∧ count (ψ' P) (fun τ => w τ ≤ w U') = mm P := by
    intro P hP
    have hTopψ' : HighestTerm w (w U') (ψ' P : PowerSeries Ω) (mm P) (γP P) :=
      (hT (w U') hrpos).2.2.2.2.2.2 _ (mm P) N' (γP P) (hTopF P hP) (by have := hN'le P hP; omega)
    exact (hT (w U') hrpos).2.2.2.2.2.1 (ψ' P) (mm P) (γP P) hTopψ'
  have hexp : ∀ P ∈ ψ, ∃ s ∈ Rp, P.eval T = (ψ' P).eval U' + U' ^ N' * s := by
    intro P hP
    obtain ⟨s, hs, e⟩ := eval_expand S.R Θ T U' N' Rp hTRp (fun g => by
      obtain ⟨r, hr, e⟩ := hΘrem g N'; exact ⟨r, hsmallRp hr, e⟩) (φ P)
    rw [hφ P hP] at e
    exact ⟨s, hs, e⟩
  have hψ'U : ∀ P ∈ ψ, w U' ^ N' < w ((ψ' P).eval U') := by
    intro P hP
    obtain ⟨s, hs, e⟩ := hexp P hP
    have hsN : w (U' ^ N' * s) < w (P.eval T) := by
      rw [map_mul, map_pow]; exact (mul_le_of_le_one_right zero_le (hRp1 s hs)).trans_lt (hrN' P hP)
    have e1 : (ψ' P).eval U' = P.eval T - U' ^ N' * s := by rw [e]; ring
    rw [e1, Valuation.map_sub_eq_of_lt_left _ hsN]; exact hrN' P hP
  set c' := MvPolynomial.aeval ![w₀, θ₀] q with hc'
  set l' : IntermediateField k Ω := adjoin k (insert c' (grading S i T)) with hl'
  have hc'l' : c' ∈ l' := subset_adjoin _ _ (Set.mem_insert _ _)
  have hTl' : T ∈ l' := subset_adjoin _ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have htl' : ∀ j', j' ≠ i → S.parameter j' ∈ l' := fun j' h =>
    subset_adjoin _ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨j', h, rfl⟩))
  have hupdw0 : ∀ o, Desingularization.SemistableReduction.RegularModels.ChartExpansion.update S i w₀ o ∈ l' :=
    update_mem S i (P := fun x => x ∈ l') w₀ hw0l' htl' (basePointAt_mem S i l' w₀ hw0l' htl')
  have hctrl' : center w (Algebra.adjoin (valuationRing k w) (insert θ₀ (Set.range (Desingularization.SemistableReduction.RegularModels.ChartExpansion.update S i w₀)))) ≤
      l'.toSubalgebra.restrictScalars (valuationRing k w) :=
    center_le_field (Algebra.adjoin_le (Set.insert_subset hθ0l' (Set.range_subset_iff.2 hupdw0)))
  have hΘl' : ∀ g n, PowerSeries.coeff n (Θ g) ∈ l' := fun g n => hctrl' (hΘc g n).1
  have hCf' : ∀ P ∈ ψ, Coefficients l' (ψ' P) := fun P _ n =>
    coeff_trunc_mem (B := l') (fun m' => coeff_eval₂_mem S.R Θ T l' hTl' hΘl' (φ P) m') N' n
  have ha1l' : a1 ∈ l' := hΘl' _ 1
  set Ψ' : Finset (Polynomial Ω) := ψ.image ψ' with hΨ'
  set Y : Finset (Ω × Polynomial Ω) := ψ.image fun P => (P.eval T, ψ' P) with hY
  have hNz' : LeadingTermNeZero Ψ' := by
    intro Q hQ; obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hQ; exact (hψ'f P hP).1
  have hCfL' : CoefficientFamily l' Ψ' := by
    intro Q hQ; obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hQ; exact hCf' P hP
  have hpot : p * listPotential w l' U' Ψ' ≤ d := by
    have hprod0 : ∏ P ∈ ψ, ψ' P ≠ 0 := Finset.prod_ne_zero_iff.2 fun P hP => (hψ'f P hP).1
    have h1 : listPotential w l' U' Ψ' ≤ ∑ P ∈ ψ, mm P := by
      calc listPotential w l' U' Ψ' = potential w l' U' (∏ Q ∈ Ψ', Q) := rfl
        _ ≤ count (∏ Q ∈ Ψ', Q) (fun τ => w τ ≤ w U') := exponent_le_count
        _ ≤ count (∏ P ∈ ψ, ψ' P) (fun τ => w τ ≤ w U') := count_le_of_dvd (prod_image_dvd ψ ψ') hprod0 _
        _ = ∑ P ∈ ψ, count (ψ' P) (fun τ => w τ ≤ w U') := count_prod ψ ψ' (fun P hP => (hψ'f P hP).1) _
        _ = ∑ P ∈ ψ, mm P := Finset.sum_congr rfl fun P hP => (hψ'f P hP).2
    have h2 : count (∏ P ∈ ψ, P) (fun τ => w (T - τ) ^ p ^ j ≤ w (T ^ p ^ j - a)) =
        ∑ P ∈ ψ, count P (fun τ => w (T - τ) ^ p ^ j ≤ w (T ^ p ^ j - a)) :=
      count_prod ψ (fun P => P) (fun P hP => (hψ0 P hP).1) _
    have h3 : count (∏ P ∈ ψ, P) (fun τ => w (T - τ) ^ p ^ j ≤ w (T ^ p ^ j - a)) ≤ d := hcnt
    calc p * listPotential w l' U' Ψ' ≤ p ^ j * ∑ P ∈ ψ, mm P :=
          Nat.mul_le_mul (Nat.le_self_pow (by omega) p) h1
      _ = ∑ P ∈ ψ, p ^ j * mm P := Finset.mul_sum _ _ _
      _ ≤ ∑ P ∈ ψ, count P (fun τ => w (T - τ) ^ p ^ j ≤ w (T ^ p ^ j - a)) :=
          Finset.sum_le_sum fun P hP => hmm P hP
      _ = _ := h2.symm
      _ ≤ d := h3
  have hf0 : f ≠ 0 := by rintro rfl; exact hfar.2.1 (by simp)
  set z : S.Index → Ω := fun j' => Desingularization.SemistableReduction.RegularModels.ChartExpansion.update S i T (some j') with hz'
  have hgrdz : grading S i T ⊆ Set.range z := by
    rintro x (hx | ⟨j', hj', rfl⟩)
    · rw [hx]; exact ⟨i, update_self S i T⟩
    · exact ⟨j', update_ne S i T hj'⟩
  have hzl' : ∀ j', z j' ∈ l' := by
    intro j'
    rcases eq_or_ne j' i with rfl | h
    · show Desingularization.SemistableReduction.RegularModels.ChartExpansion.update S j' T (some j') ∈ l'
      rw [update_self]; exact hTl'
    · show Desingularization.SemistableReduction.RegularModels.ChartExpansion.update S i T (some j') ∈ l'
      rw [update_ne S i T h]; exact htl' j' h
  have hGradingMemSup : ∀ x ∈ grading S i T, x ∈ (l ⊔ k⟮T⟯ : IntermediateField k Ω) := by
    rintro x (hx | ⟨j', -, rfl⟩)
    · rw [hx]; exact (le_sup_right : k⟮T⟯ ≤ l ⊔ k⟮T⟯) (mem_adjoin_simple_self k T)
    · exact (le_sup_left : l ≤ l ⊔ k⟮T⟯) (S.mem_field (S.t_mem j'))
  set L : IntermediateField k Ω := l ⊔ k⟮T⟯ ⊔ k⟮c'⟯ with hL
  have hc'L : c' ∈ L := (le_sup_right : k⟮c'⟯ ≤ L) (mem_adjoin_simple_self k c')
  have hl'L : l' ≤ L := adjoin_le_iff.2 (Set.insert_subset hc'L
    fun x hx => (le_sup_left : l ⊔ k⟮T⟯ ≤ L) (hGradingMemSup x hx))
  have hnuAtl' : valuationAt S i w₀ ∈ l' := by
    rcases i with j0 | j0
    · exact hw0l'
    · exact l'.one_mem
  have hU'L : U' ∈ L := by
    rw [hU']
    refine L.div_mem (L.sub_mem ?_ (hl'L hw0l')) (hl'L hnuAtl')
    exact (le_sup_left.trans le_sup_left : l ≤ L) (S.mem_field (S.t_mem i))
  set F' : IntermediateField k Ω := l' ⊔ k⟮U'⟯ with hF'
  have hl'F' : l' ≤ F' := le_sup_left
  have hU'F' : U' ∈ F' := (le_sup_right : k⟮U'⟯ ≤ F') (mem_adjoin_simple_self k U')
  have htF' : ∀ j', S.parameter j' ∈ F' := by
    intro j'
    rcases eq_or_ne j' i with rfl | h
    · rw [hti]; exact F'.add_mem (hl'F' hw0l') (F'.mul_mem (hl'F' hnuAtl') hU'F')
    · exact hl'F' (htl' j' h)
  have hx0F' : S.x0 ∈ F' := by
    rw [basePoint_eq]
    exact div_mem (F'.algebraMap_mem _) (_root_.prod_mem fun j' _ => htF' (Sum.inl j'))
  have hB0M : S.base ≤ (Desingularization.SemistableReduction.RegularModels.ChartExpansion.Closeness.algebraicClosure F').toSubalgebra.restrictScalars (valuationRing k w) :=
    Algebra.adjoin_le (Set.insert_subset (Desingularization.SemistableReduction.RegularModels.ChartExpansion.Closeness.le_algebraicClosure F' hx0F')
      (Set.range_subset_iff.2 fun j' => Desingularization.SemistableReduction.RegularModels.ChartExpansion.Closeness.le_algebraicClosure F' (htF' j')))
  have hθM : θ ∈ Desingularization.SemistableReduction.RegularModels.ChartExpansion.Closeness.algebraicClosure F' := by
    refine mem_algebraicClosure_of_isRoot (f := G) (fun n => ?_) hStd.1.ne_zero hStd.2.2.2.1
    have h := (Algebra.adjoin_le (S := F'.toSubalgebra.restrictScalars (valuationRing k w))
      (Set.insert_subset hx0F' (Set.range_subset_iff.2 htF'))) (hStd.2.1 n)
    exact h
  have hRM : S.R ≤ (Desingularization.SemistableReduction.RegularModels.ChartExpansion.Closeness.algebraicClosure F').toSubalgebra.restrictScalars (valuationRing k w) := by
    rw [hStd.2.2.2.2.2]
    exact center_le_field (sup_le hB0M (Algebra.adjoin_le (Set.singleton_subset_iff.2 hθM)))
  have hlM : l ≤ Desingularization.SemistableReduction.RegularModels.ChartExpansion.Closeness.algebraicClosure F' := by
    intro x hx
    obtain ⟨g, hg, h, hh, -, rfl⟩ := S.exists_div hx
    exact (Desingularization.SemistableReduction.RegularModels.ChartExpansion.Closeness.algebraicClosure F').div_mem (hRM hg) (hRM hh)
  have hLM : L ≤ Desingularization.SemistableReduction.RegularModels.ChartExpansion.Closeness.algebraicClosure F' :=
    sup_le (sup_le hlM (adjoin_simple_le_iff.2 (Desingularization.SemistableReduction.RegularModels.ChartExpansion.Closeness.le_algebraicClosure F' (hl'F' hTl'))))
      (adjoin_simple_le_iff.2 (Desingularization.SemistableReduction.RegularModels.ChartExpansion.Closeness.le_algebraicClosure F' (hl'F' hc'l')))
  have hfT : ∀ n, f.coeff n ∈ (l ⊔ k⟮T⟯ : IntermediateField k Ω) := fun n =>
    (Algebra.adjoin_le (S := (l ⊔ k⟮T⟯ : IntermediateField k Ω).toSubalgebra.restrictScalars (valuationRing k w)) hGradingMemSup) (hfc n)
  have hLM' : L ≤ Desingularization.SemistableReduction.RegularModels.ChartExpansion.Closeness.algebraicClosure (l ⊔ k⟮T⟯) :=
    sup_le (Desingularization.SemistableReduction.RegularModels.ChartExpansion.Closeness.le_algebraicClosure _) (adjoin_simple_le_iff.2 (mem_algebraicClosure_of_isRoot hfT hf0 hfar.1))
  have hfz : ∀ n, f.coeff n ∈ adjoin k (Set.range z) := fun n =>
    (Algebra.adjoin_le (S := (adjoin k (Set.range z)).toSubalgebra.restrictScalars (valuationRing k w))
      fun x hx => subset_adjoin k _ (hgrdz hx)) (hfc n)
  have hl'M0 : l' ≤ Desingularization.SemistableReduction.RegularModels.ChartExpansion.Closeness.algebraicClosure (adjoin k (Set.range z)) :=
    adjoin_le_iff.2 (Set.insert_subset (mem_algebraicClosure_of_isRoot hfz hf0 hfar.1)
      fun x hx => Desingularization.SemistableReduction.RegularModels.ChartExpansion.Closeness.le_algebraicClosure _ (subset_adjoin k _ (hgrdz hx)))
  have hgrdfin : (grading S i T).Finite := ((Set.toFinite {j' : S.Index | j' ≠ i}).image S.parameter).insert T
  have hEssFiniteType : Algebra.EssFiniteType k l' :=
    IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_def.2 ⟨_, hgrdfin.insert c', rfl⟩)
  have hupdclose : ∀ j', w (Desingularization.SemistableReduction.RegularModels.ChartExpansion.update S i w₀ (some j') - S.parameter j') < 1 := by
    intro j'
    rcases eq_or_ne j' i with rfl | h
    · rw [update_self, w.map_sub_swap]; exact htw0
    · rw [update_ne S i w₀ h, sub_self, map_zero]; exact zero_lt_one
  have hxv : IsValueIndependent k w (fun j' => Desingularization.SemistableReduction.RegularModels.ChartExpansion.update S i w₀ (some (Sum.inl j'))) := by
    refine valuationIndependent_of_eq (x := S.x) (fun j' => ?_) S.valIndep
    rcases eq_or_ne (Sum.inl j' : S.Index) i with h | h
    · rw [← h, update_self]
      have := (valuationAt_inl S i w₀ j' h.symm)
      rw [← this.1, ← this.2]; exact hnuAt
    · rw [update_ne S i w₀ h]; rfl
  have hWr : IsResidueAlgIndependent k w (fun j' => Desingularization.SemistableReduction.RegularModels.ChartExpansion.update S i w₀ (some (Sum.inr (Sum.inr j')))) :=
    residueIndependent_of_close (W := S.W) (fun j' => S.le_one (S.W_mem j'))
      (fun j' => hupdclose (Sum.inr (Sum.inr j'))) S.resIndep
  obtain ⟨htr', hVFF', hTr', hSame'⟩ := hN l l' L T U' S z
    (fun j' => Desingularization.SemistableReduction.RegularModels.ChartExpansion.update S i w₀ (some (Sum.inl j'))) (fun j' => Desingularization.SemistableReduction.RegularModels.ChartExpansion.update S i w₀ (some (Sum.inr (Sum.inr j'))))
    hValuedFunctionField hTr hSame hEssFiniteType hzl' (fun x hx => mem_algebraicClosure.1 (hl'M0 hx)) le_sup_left
    (sup_le hl'L (adjoin_simple_le_iff.2 hU'L))
    (fun x hx => ⟨mem_algebraicClosure.1 (hLM' hx), mem_algebraicClosure.1 (hLM hx)⟩)
    (fun j' => hupdw0 _) hxv (fun j' => hupdw0 _) hWr
  have hOut : OutsideLocus w l' U' Ψ' :=
    hBelow l' U' Ψ' htr' ⟨hVFF', hTr', hSame', Or.inl hU'1⟩ hNz' hCfL' ⟨hU'1, hpot⟩
  have hOut0 : OutsideLocusAtZero w l' U' Ψ' := by
    intro K0 hK0 modelAlgebra hA0 Ψ0 hΨ0
    obtain ⟨C0, hC0, -⟩ := hOut 0 ⟨fun n => by simp, by simp⟩ K0 hK0 modelAlgebra hA0 Ψ0 hΨ0
    exact ⟨C0, hC0, trivial⟩
  have hyK : ∀ P ∈ ψ, P.eval T ∈ K := by
    intro P hP
    rw [hK]
    exact Desingularization.SemistableReduction.RegularModels.ChartExpansion.Closeness.eval_mem (B := (l ⊔ k⟮T⟯ : IntermediateField k Ω))
      (fun n => (le_sup_left : l ≤ l ⊔ k⟮T⟯) ((hψ0 P hP).2 n).1)
      ((le_sup_right : k⟮T⟯ ≤ l ⊔ k⟮T⟯) (mem_adjoin_simple_self k T))
  have hgK : T ^ p ^ j - a ∈ K := by
    rw [hK]
    exact sub_mem (pow_mem ((le_sup_right : k⟮T⟯ ≤ l ⊔ k⟮T⟯) (mem_adjoin_simple_self k T)) _)
      ((le_sup_left : l ≤ l ⊔ k⟮T⟯) ha)
  have hYf : ∀ yψ ∈ Y, yψ.1 ∈ K ∧ (∃ r ∈ Rp, yψ.1 = yψ.2.eval U' + U' ^ N' * r) ∧
      w U' ^ N' < w (yψ.2.eval U') := by
    intro yψ hy
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨hyK P hP, hexp P hP, hψ'U P hP⟩
  have hYΨ' : ∀ yψ ∈ Y, yψ.2 ∈ Ψ' := by
    intro yψ hy
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_image_of_mem ψ' hP
  obtain ⟨r0, hr0, er0⟩ := hΘθr
  obtain ⟨C, hC1, hC2, hC3, β, hβ1, hβ2, hβ3⟩ := hU l l' K S θ G Gt i T w₀ θ₀ U' (T ^ p ^ j - a) (-a1)
    q f Y Ψ' N' (w (S.valuation i) * w (dd i ⟨a, ha⟩)) Rp hK hTr hT1 hStd hGt rfl rfl hti hU'1 hθθ
    hw0l' hθ0l' hfc hfar hU'ρ ⟨r0, hsmallRp hr0, er0⟩ hYf hgK (l'.neg_mem ha1l')
    (by rw [w.map_neg]; exact hra1) ⟨-s2, Rp.neg_mem (hsmallRp hs2), hg⟩ hYΨ' hOut0 A hSA Ψ
    (fun c hc => ⟨(hΨ c hc).1, (hSees c (by simp [hLL, hc])).1⟩)
  exact ⟨C, hC1, hC2, fun P hP => hC3 _ (Finset.mem_image_of_mem _ hP), β, hβ1,
    by rw [hβ2, w.map_neg, ha1r], hβ3⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CountBound
