import Desingularization.SemistableReduction.SameTranscendenceDegree.BoundaryScaleAndTruncation
import Desingularization.SemistableReduction.ChartsOfValuations.ChartExistenceProperties
import Desingularization.SemistableReduction.LocalMonomialization.LocalMonomializationProperties
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.GoodCharts.BoundaryScaling

theorem multipleChartOfSameValueGroupNormalized {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    {p : ℕ} [Fact p.Prime] (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (hS : Charts.ChartHasMonicStandardPresentation k Ω w)
    (hDu : Charts.DualDerivationsExistUnique k Ω w) (hK1 : LocalMonomialization.DualDerivationDetectsPthPowers k Ω w p) (hT : TopDominantIndexCalculus Ω w) (hC : AdicExpansionRootCount k Ω w p)
    (hE : ExistsExchangePoint k Ω w) (hTay : ExistsTaylorMap k Ω w) (hN : ExchangedFieldIsState k Ω w) (hU : ChartUpDownSameValueGroup k Ω w) : MultipleChartOfSameValueGroupNormalized k Ω w p := by
  intro l K T a j d κ ψ hLocalUniformization hValuedFunctionField hTr hSame hK hT1 hj ha hal1 hψ0 hψc hσκ hκ hP hcnt hBelow A hA Ψ hΨ
  classical
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hq0 : 0 < p ^ j := pow_pos (by omega) j
  have hTq : T ^ p ^ j ≠ a := by
    intro h
    apply hTr
    refine isAlgebraic_of_eval_eq_zero (f := X ^ p ^ j - Polynomial.C a) (fun n => ?_)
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
  set A1 : Subalgebra k Ω := Algebra.adjoin k (insert a (ψ.coeffs : Set Ω)) with hA1
  have hcoeffs : ∀ c ∈ ψ.coeffs, c ∈ l ∧ c ≠ 0 := by
    intro c hc
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.1 hc
    exact ⟨(hψc n).1, mem_support_iff.1 hn⟩
  have hA1l : A1 ≤ l.toSubalgebra :=
    Algebra.adjoin_le (Set.insert_subset ha fun c hc => (hcoeffs c hc).1)
  have hψA1 : ∀ n, ψ.coeff n ∈ A1 := by
    intro n
    by_cases h : ψ.coeff n = 0
    · rw [h]; exact A1.zero_mem
    · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (coeff_mem_coeffs h))
  have haA1 : a ∈ A1 := Algebra.subset_adjoin (Set.mem_insert _ _)
  obtain ⟨Nf, m, hNf, hm, hTop⟩ := hC l A1 T a ψ j hA1l hT1 haA1 hψ0 hψA1 hTq hP
  obtain ⟨S, hSA, hSees⟩ := hLocalUniformization A hA (Ψ ∪ Nf ∪ {a} ∪ ψ.coeffs) (by
    intro c hc
    simp only [Finset.mem_union, Finset.mem_singleton] at hc
    rcases hc with ((hc | hc) | rfl) | hc
    · exact hΨ c hc
    · exact ⟨hA1l (hNf c hc).1, (hNf c hc).2⟩
    · exact ⟨ha, ha0⟩
    · exact hcoeffs c hc)
  have haR : a ∈ S.R := (hSees a (by simp)).2.1 hal1
  have hψR : ∀ n, ψ.coeff n ∈ S.R := by
    intro n
    by_cases h : ψ.coeff n = 0
    · rw [h]; exact S.R.zero_mem
    · exact (hSees _ (by simp [coeff_mem_coeffs h])).2.1 (hψc n).2
  have hA1S : A1 ≤ S.R := Algebra.adjoin_le (Set.insert_subset haR fun c hc => by
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hc; exact hψR n)
  obtain ⟨hAI, θ, G, hStd⟩ := hS l S
  obtain ⟨dd, hdd⟩ := (hDu l S).1
  obtain ⟨i, hi⟩ := hK1 l S dd hdd ⟨a, ha⟩ κ hκ0 hκ
  have hTad : T ∈ Algebra.adjoin k (Set.range (updateCoord S i T)) :=
    Algebra.subset_adjoin (Set.mem_range.2 ⟨i, updateCoord_self S i T⟩)
  have hz : T ^ p ^ j ∈ Algebra.adjoin k (Set.range (updateCoord S i T)) := pow_mem hTad _
  have hlt : w (T ^ p ^ j - a) < w (dd i ⟨a, ha⟩) ^ 2 := hσκ.trans_le (pow_le_pow_left₀ zero_le hi 2)
  obtain ⟨w₀, θ₀, q, f, hroot, hθθ, hdia1, hclose, hclose2, hsig, hfc, hfar, hw0l', hθ0l'⟩ :=
    hE l S θ G dd i ⟨a, ha⟩ T (T ^ p ^ j) hStd hdd haR hz hlt
  obtain ⟨hnuAt, hnu0, hnu1⟩ := valuation_boundaryScaleAt_eq_and_pos_and_le_one S i w₀ _ hdia1 hclose
  have hnuAt0 : boundaryScaleAt S i w₀ ≠ 0 := by
    intro h; rw [h, map_zero] at hnuAt; rw [← hnuAt] at hnu0; exact lt_irrefl _ hnu0
  set U' := (S.coordinates i - w₀) / boundaryScaleAt S i w₀ with hU'
  have hti : S.coordinates i = w₀ + boundaryScaleAt S i w₀ * U' := by rw [hU']; field_simp; ring
  have hU'w : w U' = w (S.coordinates i - w₀) / w (S.logNormalizer i) := by rw [hU', map_div₀, hnuAt]
  have hrδ : w U' < w (dd i ⟨a, ha⟩) := by
    rw [hU'w, div_lt_iff₀ hnu0, mul_comm]; exact hclose
  have hrσ : w U' * w (dd i ⟨a, ha⟩) ≤ w (T ^ p ^ j - a) := by
    rw [hU'w, div_mul_eq_mul_div, div_le_iff₀ hnu0, mul_comm (w (T ^ p ^ j - a))]; exact hclose2
  have hU'1 : w U' < 1 := hrδ.trans_le hdia1
  have hr2 : w U' ^ 2 < w (T ^ p ^ j - a) := by
    rcases eq_or_lt_of_le (zero_le : 0 ≤ w U') with h | h
    · rw [← h]; simpa using hσ0
    · rw [sq]; exact (mul_lt_mul_of_pos_left hrδ h).trans_le hrσ
  have hθR : θ ∈ S.R := by
    rw [hStd.2.2.2.2]; exact le_localizationAtCenterSubalgebra _ (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hθ1 : w θ ≤ 1 := S.valuation_le_one hθR
  have hθ01 : w θ₀ ≤ 1 := le_one_of_sub_le_one hθ1 (by rw [w.map_sub_swap]; exact hθθ.le)
  have htw0 : w (S.coordinates i - w₀) < 1 := hclose.trans_le (mul_le_one' hnu1 hdia1)
  have hw01 : w w₀ ≤ 1 := le_one_of_sub_le_one (S.valuation_le_one (S.coordinates_mem i)) (by rw [w.map_sub_swap]; exact htw0.le)
  have hupd1 : ∀ j', w (updateCoord S i w₀ j') ≤ 1 :=
    updateCoord_of_forall_ne S i (P := fun x => w x ≤ 1) w₀ hw01 fun j' _ => S.valuation_le_one (S.coordinates_mem j')
  obtain ⟨Θ, hΘc, hΘt, hΘθ, hΘrem, hΘθr, hΘtop⟩ := hTay l S θ G i w₀ θ₀ U' hAI hStd hti hU'1 hroot hθθ
  set Rp : Subalgebra k Ω := localizationAtCenterSubalgebra w (Algebra.adjoin k (insert T (insert θ (insert θ₀ (insert U'
    (Set.range (updateCoord S i w₀))))))) with hRp
  have hsmallRp : localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ (insert θ₀ (insert U' (Set.range (updateCoord S i w₀)))))) ≤ Rp :=
    localizationAtCenterSubalgebra_mono (Algebra.adjoin_mono (Set.subset_insert _ _))
  have hTRp : T ∈ Rp := le_localizationAtCenterSubalgebra _ (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hRp1 : ∀ g ∈ Rp, w g ≤ 1 := by
    refine valuation_le_one_of_mem_localizationAtCenterSubalgebra (IntegerSubalgebra.valuation_le_one_of_mem_adjoin hw ?_)
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_range] at hx
    rcases hx with rfl | rfl | rfl | rfl | ⟨j', rfl⟩
    · exact hT1
    · exact hθ1
    · exact hθ01
    · exact hU'1.le
    · exact hupd1 j'
  let sg : S.R →ₐ[k] Ω :=
    { (PowerSeries.constantCoeff (R := Ω)).comp Θ.toRingHom with
      commutes' := fun c => by simp [PowerSeries.algebraMap_apply] }
  have hsg : ∀ g, sg g = PowerSeries.coeff 0 (Θ g) := fun g => by
    simp [sg, PowerSeries.coeff_zero_eq_constantCoeff]
  have hc0 : PowerSeries.coeff 0 (Θ ⟨a, haR⟩) = T ^ p ^ j := by
    rw [← hsg]
    exact hsig sg (fun j' g hg => by rw [hsg]; exact hΘt j' g hg) (fun g hg => by rw [hsg]; exact hΘθ g hg)
      ⟨a, haR⟩ rfl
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
  have hTopa : IsTopDominantIndex w (w U') (PowerSeries.C (T ^ p ^ j) - Θ ⟨a, haR⟩) 1 (w (T ^ p ^ j - a)) := by
    refine ⟨?_, fun n => ?_, fun n hn => hbig n hn⟩
    · rw [hco, if_neg one_ne_zero, w.map_neg, pow_one]; exact ha1r
    · rcases n with _ | _ | n
      · rw [hco, if_pos rfl]; simp
      · show w (PowerSeries.coeff 1 _) * w U' ^ 1 ≤ _
        rw [hco, if_neg one_ne_zero, w.map_neg, pow_one, ha1r]
      · exact (hbig _ (by omega)).le
  obtain ⟨φ, hφ⟩ := (mem_lifts ψ).1 ((lifts_iff_coeff_lifts (f := S.R.val.toRingHom) ψ).2
    fun n => ⟨⟨_, hψR n⟩, rfl⟩)
  obtain ⟨γ, hγ0, hTopF⟩ := hTop S.R hA1S Θ (w U') hrpos hU'1 (fun g n => (hΘc g n).2)
    (fun g hg => by
      obtain rfl : g = ⟨a, haR⟩ := Subtype.ext hg
      exact hTopa)
    (fun g hg => hΘtop (w U') hU'1 g (hSees _ (by simp [hg])).1) φ hφ
  set F := φ.eval₂ Θ.toRingHom (PowerSeries.C T) with hF
  have hψT : ψ.eval T ≠ 0 := fun h => hTr (isAlgebraic_of_eval_eq_zero (fun n => (hψc n).1) hψ0 h)
  obtain ⟨n0, hn0⟩ := NNReal.exists_pow_lt_of_lt_one ((w.pos_iff).2 hψT) hU'1
  set N' := max n0 (m + 1) with hN'
  have hN'm : m < N' := by omega
  have hrN' : w U' ^ N' < w (ψ.eval T) :=
    (pow_le_pow_of_le_one zero_le hU'1.le (le_max_left _ _)).trans_lt hn0
  set ψ' : Polynomial Ω := PowerSeries.trunc N' F with hψ'
  have hTopψ' : IsTopDominantIndex w (w U') (ψ' : PowerSeries Ω) m γ := (hT (w U') hrpos).2.2.2.2.2.2 F m N' γ hTopF hN'm
  obtain ⟨hψ'0, hψ'cnt⟩ := (hT (w U') hrpos).2.2.2.2.2.1 ψ' m γ hTopψ'
  obtain ⟨s, hs, eψ⟩ := exists_eval_eq_trunc_eval_add_pow_mul S.R Θ T U' N' Rp hTRp (fun g => by
    obtain ⟨r, hr, e⟩ := hΘrem g N'; exact ⟨r, hsmallRp hr, e⟩) φ
  rw [hφ] at eψ
  have hsN : w (U' ^ N' * s) < w (ψ.eval T) := by
    rw [map_mul, map_pow]; exact (mul_le_of_le_one_right zero_le (hRp1 s hs)).trans_lt hrN'
  have hψ'U : w U' ^ N' < w (ψ'.eval U') := by
    have e1 : ψ'.eval U' = ψ.eval T - U' ^ N' * s := by rw [eψ]; ring
    rw [e1, Valuation.map_sub_eq_of_lt_left _ hsN]; exact hrN'
  set c' := MvPolynomial.aeval ![w₀, θ₀] q with hc'
  set l' : IntermediateField k Ω := adjoin k (insert c' (Set.range (updateCoord S i T))) with hl'
  have hupdT : ∀ j', updateCoord S i T j' ∈ l' := fun j' => subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨j', rfl⟩)
  have hc'l' : c' ∈ l' := subset_adjoin _ _ (Set.mem_insert _ _)
  have hTl' : T ∈ l' := by rw [← updateCoord_self S i T]; exact hupdT i
  have htl' : ∀ j', j' ≠ i → S.coordinates j' ∈ l' := fun j' h => by rw [← updateCoord_of_ne S i T h]; exact hupdT j'
  have hupdw0 : ∀ j', updateCoord S i w₀ j' ∈ l' := updateCoord_of_forall_ne S i (P := fun x => x ∈ l') w₀ hw0l' htl'
  have hctrl' : localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ₀ (Set.range (updateCoord S i w₀)))) ≤ l'.toSubalgebra :=
    localizationAtCenterSubalgebra_le_intermediateField (Algebra.adjoin_le (Set.insert_subset hθ0l' (Set.range_subset_iff.2 hupdw0)))
  have hCf' : CoeffsMem l' ψ' := fun n => coeff_trunc_mem (B := l'.toSubalgebra)
    (fun m' => coeff_eval₂_C_mem S.R Θ T l'.toSubalgebra hTl' (fun g n => hctrl' (hΘc g n).1) φ m') N' n
  have ha1l' : a1 ∈ l' := hctrl' (hΘc _ 1).1
  have hpot : p * potential w l' U' ψ' ≤ d := by
    have h1 : potential w l' U' ψ' ≤ m := hψ'cnt ▸ potential_le_rootCount
    calc p * potential w l' U' ψ' ≤ p ^ j * m :=
          Nat.mul_le_mul (Nat.le_self_pow (by omega) p) h1
      _ ≤ _ := hm
      _ ≤ d := hcnt
  have hf0 : f ≠ 0 := by rintro rfl; exact hfar.2.1 (by simp)
  have hupdlT : ∀ j', updateCoord S i T j' ∈ (l ⊔ k⟮T⟯ : IntermediateField k Ω) :=
    updateCoord_of_forall_ne S i (P := fun x => x ∈ (l ⊔ k⟮T⟯ : IntermediateField k Ω)) T
      ((le_sup_right : k⟮T⟯ ≤ l ⊔ k⟮T⟯) (mem_adjoin_simple_self k T))
      fun j' _ => (le_sup_left : l ≤ l ⊔ k⟮T⟯) (S.mem_field_of_mem_localRing (S.coordinates_mem j'))
  set L : IntermediateField k Ω := l ⊔ k⟮T⟯ ⊔ k⟮c'⟯ with hL
  have hc'L : c' ∈ L := (le_sup_right : k⟮c'⟯ ≤ L) (mem_adjoin_simple_self k c')
  have hl'L : l' ≤ L := adjoin_le_iff.2 (Set.insert_subset hc'L
    (Set.range_subset_iff.2 fun j' => (le_sup_left : l ⊔ k⟮T⟯ ≤ L) (hupdlT j')))
  have hnuAtl' : boundaryScaleAt S i w₀ ∈ l' := by
    rcases i with j0 | j0
    · exact hw0l'
    · exact l'.one_mem
  have hU'L : U' ∈ L := by
    rw [hU']
    refine L.div_mem (L.sub_mem ?_ (hl'L hw0l')) (hl'L hnuAtl')
    exact (le_sup_left.trans le_sup_left : l ≤ L) (S.mem_field_of_mem_localRing (S.coordinates_mem i))
  set F' : IntermediateField k Ω := l' ⊔ k⟮U'⟯ with hF'
  have hl'F' : l' ≤ F' := le_sup_left
  have hU'F' : U' ∈ F' := (le_sup_right : k⟮U'⟯ ≤ F') (mem_adjoin_simple_self k U')
  have htF' : ∀ j', S.coordinates j' ∈ F' := by
    intro j'
    rcases eq_or_ne j' i with rfl | h
    · rw [hti]; exact F'.add_mem (hl'F' hw0l') (F'.mul_mem (hl'F' hnuAtl') hU'F')
    · exact hl'F' (htl' j' h)
  have hθM : θ ∈ algebraicClosureRestrictScalars F' := by
    refine mem_algebraicClosureRestrictScalars_of_eval_eq_zero (f := specializeCoeffs G S.coordinates) (fun n => ?_) ((hStd.1.map _).ne_zero) hStd.2.2.1
    simp only [specializeCoeffs, coeff_map]
    exact aeval_mem_of_forall_mem (B := F'.toSubalgebra) htF' _
  have hRM : S.R ≤ (algebraicClosureRestrictScalars F').toSubalgebra := by
    rw [hStd.2.2.2.2]
    exact localizationAtCenterSubalgebra_le_intermediateField (Algebra.adjoin_le (Set.insert_subset hθM
      (Set.range_subset_iff.2 fun j' => le_algebraicClosureRestrictScalars F' (htF' j'))))
  have hlM : l ≤ algebraicClosureRestrictScalars F' := by
    intro x hx
    obtain ⟨g, hg, h, hh, -, rfl⟩ := S.exists_eq_div hx
    exact (algebraicClosureRestrictScalars F').div_mem (hRM hg) (hRM hh)
  have hLM : L ≤ algebraicClosureRestrictScalars F' :=
    sup_le (sup_le hlM (adjoin_simple_le_iff.2 (le_algebraicClosureRestrictScalars F' (hl'F' hTl'))))
      (adjoin_simple_le_iff.2 (le_algebraicClosureRestrictScalars F' (hl'F' hc'l')))
  have hLM' : L ≤ algebraicClosureRestrictScalars (l ⊔ k⟮T⟯) :=
    sup_le (le_algebraicClosureRestrictScalars _) (adjoin_simple_le_iff.2 (mem_algebraicClosureRestrictScalars_of_eval_eq_zero (fun n =>
      (algebra_adjoin_le_adjoin k _).trans (adjoin_le_iff.2 (Set.range_subset_iff.2 hupdlT)) (hfc n))
      hf0 hfar.1))
  have hl'M0 : l' ≤ algebraicClosureRestrictScalars (adjoin k (Set.range (updateCoord S i T))) :=
    adjoin_le_iff.2 (Set.insert_subset (mem_algebraicClosureRestrictScalars_of_eval_eq_zero (fun n => algebra_adjoin_le_adjoin k _ (hfc n))
      hf0 hfar.1) ((subset_adjoin k _).trans (le_algebraicClosureRestrictScalars _)))
  have hEssFiniteType : Algebra.EssFiniteType k l' :=
    IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_def.2
      ⟨_, (Set.finite_range _).insert c', rfl⟩)
  have hupdclose : ∀ j', w (updateCoord S i w₀ j' - S.coordinates j') < 1 := by
    intro j'
    rcases eq_or_ne j' i with rfl | h
    · rw [updateCoord_self, w.map_sub_swap]; exact htw0
    · rw [updateCoord_of_ne S i w₀ h, sub_self, map_zero]; exact zero_lt_one
  have hxv : Desingularization.MultiplicativelyIndependentValues w (fun j' => updateCoord S i w₀ (Sum.inl j')) := by
    refine multiplicativelyIndependentValues_of_valuation_eq (x := S.x) (fun j' => ?_) S.valIndep
    rcases eq_or_ne (Sum.inl j' : S.CoordinateIndex) i with h | h
    · rw [← h, updateCoord_self]
      have := (boundaryScaleAt_of_eq_inl S i w₀ j' h.symm)
      rw [← this.1, ← this.2]; exact hnuAt
    · rw [updateCoord_of_ne S i w₀ h]; rfl
  have hWr : Desingularization.AlgebraicIndependentResidues k w (fun j' => updateCoord S i w₀ (Sum.inr (Sum.inr j'))) :=
    algebraicIndependentResidues_of_sub_lt_one hw (W := S.W) (fun j' => S.valuation_le_one (S.W_mem j'))
      (fun j' => hupdclose (Sum.inr (Sum.inr j'))) S.resIndep
  obtain ⟨htr', hVFF', hTr', hSame'⟩ := hN l l' L T U' S (updateCoord S i T)
    (fun j' => updateCoord S i w₀ (Sum.inl j')) (fun j' => updateCoord S i w₀ (Sum.inr (Sum.inr j'))) hValuedFunctionField hTr hSame hEssFiniteType
    hupdT (fun x hx => mem_algebraicClosureRestrictScalars_iff.1 (hl'M0 hx)) le_sup_left (sup_le hl'L (adjoin_simple_le_iff.2 hU'L))
    (fun x hx => ⟨mem_algebraicClosureRestrictScalars_iff.1 (hLM' hx), mem_algebraicClosureRestrictScalars_iff.1 (hLM hx)⟩)
    (fun j' => hupdw0 _) hxv (fun j' => hupdw0 _) hWr
  have hOut : ExistsGoodChartSmall w l' U' ψ' := hBelow l' U' ψ' htr' ⟨hVFF', hTr', hSame', Or.inl hU'1⟩ hψ'0 hCf' ⟨hU'1, hpot⟩
  have hOut0 : ExistsGoodChart w l' U' ψ' := by
    intro K0 hK0 affineChart hA0 Ψ0 hΨ0
    obtain ⟨C0, hC0, -⟩ := hOut 0 ⟨fun n => by simp, by simp⟩ K0 hK0 affineChart hA0 Ψ0 hΨ0
    exact ⟨C0, hC0, trivial⟩
  have hyK : ψ.eval T ∈ K := by
    rw [hK]
    exact eval_mem_of_coeff_mem (B := (l ⊔ k⟮T⟯ : IntermediateField k Ω).toSubalgebra)
      (fun n => (le_sup_left : l ≤ l ⊔ k⟮T⟯) (hψc n).1)
      ((le_sup_right : k⟮T⟯ ≤ l ⊔ k⟮T⟯) (mem_adjoin_simple_self k T))
  have hgK : T ^ p ^ j - a ∈ K := by
    rw [hK]
    exact sub_mem (pow_mem ((le_sup_right : k⟮T⟯ ≤ l ⊔ k⟮T⟯) (mem_adjoin_simple_self k T)) _)
      ((le_sup_left : l ≤ l ⊔ k⟮T⟯) ha)
  obtain ⟨r0, hr0, er0⟩ := hΘθr
  obtain ⟨C, hC1, hC2, hC3, β, hβ1, hβ2, hβ3⟩ := hU l l' K S θ G i T w₀ θ₀ U' (T ^ p ^ j - a) (-a1)
    (ψ.eval T) q f ψ' N' (w (S.logNormalizer i) * w (dd i ⟨a, ha⟩)) Rp hK hTr hT1 hStd rfl rfl hti hU'1 hθθ
    hw0l' hθ0l' hfc hfar hclose ⟨r0, hsmallRp hr0, er0⟩ hyK ⟨s, hs, eψ⟩ hψ'U hgK (l'.neg_mem ha1l')
    (by rw [w.map_neg]; exact hra1) ⟨-s2, Rp.neg_mem (hsmallRp hs2), hg⟩ hOut0 A hSA Ψ
    (fun c hc => ⟨(hΨ c hc).1, (hSees c (by simp [hc])).1⟩)
  exact ⟨C, hC1, hC2, hC3, β, hβ1, by rw [hβ2, w.map_neg, ha1r], hβ3⟩

end Desingularization.SemistableReduction.GoodCharts
