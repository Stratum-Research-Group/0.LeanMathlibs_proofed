import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.TaylorCoefficientIdealCoherent
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.AdmissibleIdeal
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

namespace TaylorCoefficientIdeals
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem laurentMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e a ≠ 0 := by
  unfold laurentMonomial; exact Units.ne_zero _

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem laurentMonomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a - b) = laurentMonomial e a / laurentMonomial e b := by
  rw [eq_div_iff (laurentMonomial_ne_zero e b), ← laurentMonomial_add, sub_add_cancel]

theorem normalizedBlowupChart_eq_normalization_adjoin {π : IdealSheaf k K} {R : Subalgebra k K} (C : LogCoordinates R (π R)) {T0 : Set K} (hf : T0.Finite)
    {s : K} (hs : s ∈ T0) (af : K → Fin C.r → ℤ)
    (haf : ∀ t ∈ T0, af t ∈ C.Q ∧ IsUnitIn R (t / laurentMonomial C.e (af t))) :
    ∃ (q : ℕ → Fin C.r → ℤ) (n : ℕ), (∀ i, q i ∈ C.Q) ∧ normalizedBlowupChart R T0 s =
      GlobalPresentations.normalization (Algebra.adjoin k ((R : Set K) ∪ (fun i => laurentMonomial C.e (q i - q 0)) '' Set.Iic n)) := by
  classical
  set tl : List K := hf.toFinset.toList with htl
  let l : List K := s :: tl
  let q : ℕ → Fin C.r → ℤ := fun i => af (l.getD i s)
  have hl : ∀ i, l.getD i s ∈ T0 := by
    intro i
    rcases i with _ | i
    · simpa [l] using hs
    · show tl.getD i s ∈ T0
      by_cases hi : i < tl.length
      · rw [List.getD_eq_getElem _ _ hi]
        have hm : tl[i] ∈ tl := List.getElem_mem hi
        exact (Set.Finite.mem_toFinset hf).1 (Finset.mem_toList.1 hm)
      · rw [List.getD_eq_default _ _ (by omega)]; exact hs
  have hq0 : q 0 = af s := by simp [q, l]
  have hne : ∀ t ∈ T0, t ≠ 0 := fun t ht h0 => (haf t ht).2.2.1 (by rw [h0, zero_div])
  refine ⟨q, l.length, fun i => (haf _ (hl i)).1, ?_⟩
  unfold normalizedBlowupChart
  congr 1
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨t, ht, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · have htm : t ∈ tl := by rw [htl]; simpa using ht
      obtain ⟨i, hi, hti⟩ := List.getElem_of_mem htm
      have hgi : l.getD (i + 1) s = t := by
        show tl.getD i s = t
        rw [List.getD_eq_getElem _ _ hi, hti]
      have ut := (haf t ht).2
      have us := (haf s hs).2
      have e : t / s = (t / laurentMonomial C.e (af t)) * (s / laurentMonomial C.e (af s))⁻¹ * laurentMonomial C.e (q (i + 1) - q 0) := by
        rw [laurentMonomial_sub, hq0]
        simp only [q, hgi]
        have h1 := laurentMonomial_ne_zero C.e (af t)
        have h2 := laurentMonomial_ne_zero C.e (af s)
        have h3 := hne t ht
        have h4 := hne s hs
        field_simp
      beta_reduce
      rw [e]
      refine mul_mem (mul_mem (Algebra.subset_adjoin (Or.inl ut.1)) (Algebra.subset_adjoin (Or.inl us.2.2)))
        (Algebra.subset_adjoin (Or.inr ⟨i + 1, ?_, rfl⟩))
      show i + 1 ≤ tl.length + 1
      omega
  · rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨i, -, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · have ht := hl i
      set t := l.getD i s with ht'
      have ut := (haf t ht).2
      have us := (haf s hs).2
      have e : laurentMonomial C.e (q i - q 0) = (t / s) * (s / laurentMonomial C.e (af s)) * (t / laurentMonomial C.e (af t))⁻¹ := by
        rw [laurentMonomial_sub, hq0]
        have h1 := laurentMonomial_ne_zero C.e (af t)
        have h2 := laurentMonomial_ne_zero C.e (af s)
        have h3 := hne t ht
        have h4 := hne s hs
        show laurentMonomial C.e (af t) / laurentMonomial C.e (af s) = _
        field_simp
      beta_reduce
      rw [e]
      refine mul_mem (mul_mem (Algebra.subset_adjoin (Or.inr ⟨t, ht, rfl⟩))
        (Algebra.subset_adjoin (Or.inl us.1))) (Algebra.subset_adjoin (Or.inl ut.2.2))

theorem dominates_trans {A B C : Subalgebra k K} (h1 : Dominates A B) (h2 : Dominates B C) : Dominates A C :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem eq_of_dominates_of_dominates (hB : SubalgebraSpecProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R1 R2 S : Subalgebra k K}
    (h1 : R1 ∈ W) (h2 : R2 ∈ W) (hS : IsLocalSubalgebra S) (d1 : Dominates S R1) (d2 : Dominates S R2) : R1 = R2 := by
  obtain ⟨O, hO, dO⟩ := hB.val_ex hS
  exact hW.2 R1 h1 R2 h2 O hO (dominates_trans dO d1) (dominates_trans dO d2)

theorem pullback_eq_spanIn_of_dominates (hB : SubalgebraSpecProperties k) {W V : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) (hVW : V ⊆ W) {R S : Subalgebra k K}
    (hR : R ∈ V) (hS : IsLocalSubalgebra S) (hd : Dominates S R) (J : IdealSheaf k K) : pullback V J S = spanIn S (J R) := by
  unfold pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R1, h1, d1, hf⟩
    rwa [eq_of_dominates_of_dominates hB hW (hVW h1) (hVW hR) hS d1 hd] at hf
  · intro hf; exact ⟨R, hR, hd, hf⟩

theorem isNormalSeparatedVariety_spec (hB : SubalgebraSpecProperties k) {A : Subalgebra k K} (hA : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart A) : IsNormalSeparatedVariety (spec A) := by
  refine ⟨⟨{A}, Set.finite_singleton A, Set.singleton_nonempty A, by simpa using hA, by simp⟩, ?_⟩
  intro R hR R' hR' O hO d1 d2
  have hOl : IsLocalSubalgebra O := (hB.val hO).1
  have hAO : A ≤ O := (hB.spec_iff.1 hR).2.1.trans d1.1
  obtain ⟨R0, -, huniq⟩ := hB.centre hOl hAO
  exact (huniq R ⟨hR, d1⟩).trans (huniq R' ⟨hR', d2⟩).symm

theorem isLogRegular_and_isTaylorCoeffIdeal_of_mem_normalizedBlowup (hB : SubalgebraSpecProperties k) (hN : NormalizedBlowupProperties k) (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtensionLaws k) (hTP : TaylorMapExistsUniqueAtPoint k)
    (hMonomialDivisorEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) (hLogBlowupPointHasLogCoord : LogBlowupPointHasLogCoord k) {π I : IdealSheaf k K} {W V : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) (hVW : V ⊆ W)
    (hVo : ∀ R ∈ V, ∃ A, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ V) (hH : ∀ R ∈ V, HasTaylorMap π R)
    (hπsub : ∀ R, π R ⊆ R) (hpull : ∀ R S, R ∈ V → IsLocalSubalgebra S → Dominates S R → π S = spanIn S (π R))
    {m : IdealSheaf k K} (hm : IsCoherentIdeal V m) (hmono : ∀ R ∈ V, IsMonomialIdeal π m R) {S : Subalgebra k K} (hS : S ∈ normalizedBlowup V m) :
    IsLogRegular π S ∧ IsTaylorCoeffIdeal π (pullback V I) (pullback V (taylorCoefficientIdeal π I)) S := by
  obtain ⟨R, hRV, jj, hjj, hjj0, A, hAe, hSA', hdom⟩ := hS
  subst hAe
  obtain ⟨nbhdChart, hA0, hRA0, hA0V⟩ := hVo R hRV
  have hvar := isNormalSeparatedVariety_spec hB hA0
  have hmI : IsCoherentIdeal (spec nbhdChart) m := fun A hA hAs => hm A hA (hAs.trans hA0V)
  have hS' : S ∈ normalizedBlowup (spec nbhdChart) m := ⟨R, hRA0, jj, hjj, hjj0, _, rfl, hSA', hdom⟩
  have hptR : IsPoint R := ⟨nbhdChart, hA0, hRA0⟩
  obtain ⟨T0, hT0sub, hT0f, hT0⟩ := hB.fin_span (hB.pt hptR).2.2.2.1
    (show m R ∩ monomials π R ⊆ R from fun x hx => hx.2.1)
  have hmR : m R = spanIn R T0 := by rw [hT0]; exact hmono R hRV
  obtain ⟨s, hsT, -, hSs⟩ := (hN.at_pt (R' := S) hvar hmI hRA0 hmR).1 ⟨hS', hdom.1⟩
  have hptS : IsPoint S := ModelProperties.isPoint_of_mem (hN.var hvar hmI).1 hS'
  have hSl : IsLocalSubalgebra S := (hB.pt hptS).1
  obtain ⟨c, τ, hT, he⟩ := exists_taylorCoefficientIdeal_eq_coeffSpan (I := I) (hH R hRV)
  have hmf : ∀ t ∈ T0, ∃ a ∈ c.Q, IsUnitIn R (t / laurentMonomial c.e a) := fun t ht => hMonomialDivisorEqUnitMulMonomial K π R hptR c t (hT0sub ht).2
  classical
  let af : K → Fin c.r → ℤ := fun t => if h : ∃ a ∈ c.Q, IsUnitIn R (t / laurentMonomial c.e a) then h.choose else 0
  have haf : ∀ t ∈ T0, af t ∈ c.Q ∧ IsUnitIn R (t / laurentMonomial c.e (af t)) := fun t ht => by
    simp only [af, dif_pos (hmf t ht)]; exact (hmf t ht).choose_spec
  obtain ⟨q, n, hq, hblc⟩ := normalizedBlowupChart_eq_normalization_adjoin c hT0f hsT af haf
  rw [hblc] at hSs
  have hπS := hpull R S hRV hSl hdom
  obtain ⟨C', hrel⟩ := hLogBlowupPointHasLogCoord K π R S hptR hptS (hπsub R)
    (fun f hf => by rw [hπS]; exact Submodule.subset_span hf) (by rw [hπS]) c q n hq hSs
  refine ⟨⟨C'⟩, ?_⟩
  obtain ⟨τ', hT'⟩ := exists_isIntegralTaylorMap hTP hptS C'
  obtain ⟨cc, hcc, hf⟩ := hrel τ τ' ⟨hT.1, hT.2.1⟩ ⟨hT'.1, hT'.2.1⟩
  refine ⟨C', τ', hT'.1, hT'.2.1, ?_⟩
  rw [pullback_eq_spanIn_of_dominates hB hW hVW hRV hSl hdom, pullback_eq_spanIn_of_dominates hB hW hVW hRV hSl hdom, he]
  show spanIn S (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan R τ (I R)) = Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan S τ' (spanIn S (I R))
  rw [(hSA.coeffSpan_spanIn τ' (R := S) hT'.2.2 le_rfl).1, ← coeffSpan_eq_of_isReparametrization hSA hPowerSeriesHomExtensionLaws hcc hf]
  unfold Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan
  exact spanIn_spanIn_of_le hdom.1 _

end TaylorCoefficientIdeals
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
