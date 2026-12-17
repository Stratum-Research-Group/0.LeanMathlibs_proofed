import Desingularization.FunctorialResolution.GradedLaurentCharts.BlowupDivisors
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartCoordinateStrictTransform
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartCoordinateSystem
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartInclusionMaps
import Desingularization.FunctorialResolution.GradedLaurentCharts.ExceptionalCoordinates
import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousRegularParameters
import Desingularization.FunctorialResolution.GradedLaurentCharts.IdealBlowupChart
import Desingularization.FunctorialResolution.GradedLaurentCharts.IdealBlowupChartGrading
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInverseBasics
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddIndices
import Desingularization.FunctorialResolution.GradedLaurentCharts.StrictSpanComparison
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupLocalParameters
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceIdealLocalization
import Desingularization.FunctorialResolution.GradedLaurentCharts.TwoOddParameters
import Desingularization.FunctorialResolution.GradedLaurentCharts.UnitMultipleSpan
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupNormalCrossingsOnExceptional
universe u

set_option synthInstance.maxHeartbeats 400000

section

open AddMonoidAlgebra IsLocalRing

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c : K} {n : Fin r → ℤ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowup_local_invariant (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) [hRn : IsNoetherianRing R] {s : ℕ} {zG : Fin s → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}
    {Dset : Finset (Fin r)} {dG : Fin r → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hGood : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasNormalCrossingsAtGradedPrimes R zG Dset dG)
    (hzG : ∀ i, zG i ⊆ (R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))) (hdG : ∀ D ∉ Dset, dG D ⊆ (R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)))
    (hc : c ≠ 0) (hzR : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (hgJ : (⟨single n c, hzR⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R)
    (Q : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n)) [Q.IsPrime]
    (hQh : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) Q)
    (hzQ : (⟨single n c, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hzR⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) ∈ Q) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasNormalCrossingsAtPrime (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.blowupDivisors (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) c n zG) Dset
      (fun D₁ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) c n (dG D₁)) Q := by
  classical
  have hCn : IsNoetherianRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isNoetherianRing_idealBlowupChart R _ c n
  have hCgr : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isGradedSubalgebra_idealBlowupChart hR (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isHomogeneousIdeal_traceIdeal hR) c n
  have hPh := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isHomogeneousIdeal_comap_chartInclusion _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart Q hQh
  have htrP : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R ≤ Q.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart (J := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) (c := c) (n := n))) :=
    fun x hx => by
      rw [Ideal.mem_comap, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion_eq_div_mul hc hzR hx]; exact Q.mul_mem_left _ hzQ
  obtain ⟨-, d, y, hyh, hrsp, σ, hσi, hσz, hσd⟩ := hGood _ hPh
  have hOJ : ∀ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) → y j ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R := fun j hj =>
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal_le_traceIdeal D R (Ideal.subset_span hj)
  have hJ := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal_localization_eq_oddIdeal k K r D R hR hRn _ hPh d y hyh hrsp htrP).trans
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal_localization_eq_span_oddParameters k K r D R hR hRn _ hPh ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal_le_traceIdeal D R).trans htrP) d y hyh hrsp)
  obtain ⟨hregU, p, w, ι, hw, hdimw, hιi, hwι⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowup_regular_parameters Q hc hzR y hrsp hOJ hJ hgJ
  have hzle : ∀ (i : {i : Fin (s + 1) // _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n)
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.blowupDivisors (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) c n zG i) ≤ Q}) (h : i.1 ≠ Fin.last s),
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (zG (i.1.castPred h)) ≤
        Q.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart (J := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) (c := c) (n := n))) := by
    intro i h
    have hi := i.2
    rw [show i.1 = (i.1.castPred h).castSucc from (Fin.castSucc_castPred _ _).symm, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.blowupDivisors_castSucc] at hi
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet_le_comap_of_strictTransform_le Q (hzG _) hi
  have hdle : ∀ D₀ : {D₀ : Fin r // D₀ ∉ Dset ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n)
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) c n (dG D₀)) ≤ Q},
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (dG D₀.1) ≤ Q.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart (J := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) (c := c) (n := n))) :=
    fun D₀ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet_le_comap_of_strictTransform_le Q (hdG _ D₀.2.1) D₀.2.2
  let kk : {i : Fin (s + 1) // _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n)
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.blowupDivisors (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) c n zG i) ≤ Q} ⊕
      {D₀ : Fin r // D₀ ∉ Dset ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n)
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) c n (dG D₀)) ≤ Q} → Option (Fin d) :=
    Sum.elim (fun i => if h : i.1 = Fin.last s then none else some (σ (Sum.inl ⟨_, hzle i h⟩)))
      (fun D₀ => some (σ (Sum.inr ⟨D₀.1, D₀.2.1, hdle D₀⟩)))
  let S : {i : Fin (s + 1) // _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n)
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.blowupDivisors (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) c n zG i) ≤ Q} ⊕
      {D₀ : Fin r // D₀ ∉ Dset ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n)
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) c n (dG D₀)) ≤ Q} → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :=
    Sum.elim (fun i => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.blowupDivisors (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) c n zG i.1)
      (fun D₀ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) c n (dG D₀.1))
  have hval : ∀ b, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) (S b)).map
      (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) (Localization.AtPrime Q)) =
      Ideal.span {(_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.replacedParameters (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart Q) (fun j => algebraMap R _ (y j)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIndices D y)
        (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) (Localization.AtPrime Q) ⟨single n c, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hzR⟩)
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.transformedParameter D R _ c n Q y hOJ) (kk b))} := by
    rintro (i | D₀)
    · by_cases h : i.1 = Fin.last s
      · simp only [S, kk, Sum.elim_inl, dif_pos h]
        rw [h, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.blowupDivisors_last, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet_singleton _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hzR), Ideal.map_span, Set.image_singleton, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.replacedParameters_none]
      · simp only [S, kk, Sum.elim_inl, dif_neg h]
        have hc' : i.1 = (i.1.castPred h).castSucc := (Fin.castSucc_castPred _ _).symm
        rw [show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.blowupDivisors (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) c n zG i.1 =
            _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) c n (zG (i.1.castPred h)) by
          conv_lhs => rw [hc']
          exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.blowupDivisors_castSucc zG _]
        exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransform_parameter_mem Q hc hzR hzQ y hOJ w hw hdimw ι hιi hwι (hzG _) _
          (hσz ⟨_, hzle i h⟩) (hzle i h)
    · simp only [S, kk, Sum.elim_inr]
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransform_parameter_mem Q hc hzR hzQ y hOJ w hw hdimw ι hιi hwι (hdG _ D₀.2.1) _
        (hσd ⟨D₀.1, D₀.2.1, hdle D₀⟩) (hdle D₀)
  have hSle : ∀ b, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) (S b) ≤ Q := by
    rintro (i | D₀)
    · exact i.2
    · exact D₀.2.2
  have hkmax : ∀ b, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.replacedParameters (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart Q) (fun j => algebraMap R _ (y j)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIndices D y)
      (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) (Localization.AtPrime Q) ⟨single n c, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hzR⟩)
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.transformedParameter D R _ c n Q y hOJ) (kk b) ∈ maximalIdeal (Localization.AtPrime Q) := fun b => by
    have := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.map_le_maximalIdeal_of_le Q (hSle b)
    rw [hval b] at this
    exact this (Ideal.mem_span_singleton_self _)
  let τ' : ({i : Fin (s + 1) // _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n)
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.blowupDivisors (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) c n zG i) ≤ Q} ⊕
      {D₀ : Fin r // D₀ ∉ Dset ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n)
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) c n (dG D₀)) ≤ Q}) →
      {j : Option (Fin d) // _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.replacedParameters (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart Q) (fun j => algebraMap R _ (y j)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIndices D y)
        (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) (Localization.AtPrime Q) ⟨single n c, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hzR⟩)
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.transformedParameter D R _ c n Q y hOJ) j ∈ maximalIdeal (Localization.AtPrime Q)} := fun b => ⟨kk b, hkmax b⟩
  have hτi : Function.Injective τ' := by
    intro b₁ b₂ h12
    have h := congrArg Subtype.val h12
    change kk b₁ = kk b₂ at h
    rcases b₁ with i₁ | D₁ <;> rcases b₂ with i₂ | D₂
    · by_cases h1 : i₁.1 = Fin.last s <;> by_cases h2 : i₂.1 = Fin.last s <;>
        simp only [kk, Sum.elim_inl, h1, h2, dif_pos, dif_neg, not_false_eq_true, reduceCtorEq,
          Option.some.injEq] at h
      · exact congrArg Sum.inl (Subtype.ext (h1.trans h2.symm))
      · have := hσi h
        simp only [Sum.inl.injEq, Subtype.mk.injEq] at this
        exact congrArg Sum.inl (Subtype.ext (Fin.castPred_inj.mp this))
    · by_cases h1 : i₁.1 = Fin.last s <;>
        simp only [kk, Sum.elim_inl, Sum.elim_inr, h1, dif_pos, dif_neg, not_false_eq_true, reduceCtorEq,
          Option.some.injEq] at h
      have := hσi h; simp at this
    · by_cases h2 : i₂.1 = Fin.last s <;>
        simp only [kk, Sum.elim_inl, Sum.elim_inr, h2, dif_pos, dif_neg, not_false_eq_true, reduceCtorEq,
          Option.some.injEq] at h
      have := hσi h; simp at this
    · simp only [kk, Sum.elim_inr, Option.some.injEq] at h
      have := hσi h
      simp only [Sum.inr.injEq, Subtype.mk.injEq] at this
      exact congrArg Sum.inr (Subtype.ext this)
  let mem : ({i : Fin (s + 1) // _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n)
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.blowupDivisors (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) c n zG i) ≤ Q} ⊕
      {D₀ : Fin r // D₀ ∉ Dset ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n)
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) c n (dG D₀)) ≤ Q}) →
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n := fun b =>
    Option.elim (kk b) ⟨single n c, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hzR⟩ (fun j => if h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) then
      ⟨(y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.mul_monomialInverse_mem_idealBlowupChart (hOJ j h)⟩ else _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart (y j))
  have hmemval : ∀ b, algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) (Localization.AtPrime Q) (mem b) =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.replacedParameters (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart Q) (fun j => algebraMap R _ (y j)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIndices D y)
        (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) (Localization.AtPrime Q) ⟨single n c, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hzR⟩)
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.transformedParameter D R _ c n Q y hOJ) (kk b) := by
    intro b
    simp only [mem]
    cases kk b with
    | none => rfl
    | some j =>
      simp only [Option.elim, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.replacedParameters_some]
      by_cases h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)
      · rw [dif_pos h, if_pos ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.mem_oddIndices y j).mpr h), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.transformedParameter_of_odd Q y hOJ h]
      · rw [dif_neg h, if_neg (fun h' => h ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.mem_oddIndices y j).mp h')), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap_algebraMap]
  have hmemhom : ∀ b, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (mem b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := by
    intro b
    simp only [mem]
    cases kk b with
    | none => exact ⟨n, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.homogeneous_single n c⟩
    | some j =>
      simp only [Option.elim]
      obtain ⟨m, hm⟩ := hyh j
      by_cases h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)
      · rw [dif_pos h]; exact ⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.homogeneous_mul hm (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse_homogeneous c n)⟩
      · rw [dif_neg h]; exact ⟨m, hm⟩
  have hnum : ∀ l, ∃ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n, ∃ v, IsUnit v ∧
      algebraMap _ (Localization.AtPrime Q) x = v * w l := by
    intro l
    obtain ⟨⟨c0, s0⟩, hcs⟩ := IsLocalization.mk'_surjective Q.primeCompl (w l)
    refine ⟨c0, algebraMap _ _ (s0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n), IsLocalization.map_units _ s0, ?_⟩
    rw [← hcs, mul_comm]; exact (IsLocalization.mk'_spec _ c0 s0).symm
  choose xl vl hvl hxl using hnum
  let yC : Fin p → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n :=
    fun l => if h : ∃ b, ι (τ' b) = l then mem h.choose else xl l
  have hyC : ∀ b, yC (ι (τ' b)) = mem b := by
    intro b
    have h : ∃ b', ι (τ' b') = ι (τ' b) := ⟨b, rfl⟩
    simp only [yC, dif_pos h]
    rw [hτi (hιi h.choose_spec)]
  have hyCv : ∀ l, ∃ v, IsUnit v ∧ algebraMap _ (Localization.AtPrime Q) (yC l) = v * w l := by
    intro l
    by_cases h : ∃ b, ι (τ' b) = l
    · obtain ⟨b, rfl⟩ := h
      refine ⟨1, isUnit_one, ?_⟩
      rw [hyC, one_mul, hwι, hmemval]
    · exact ⟨vl l, hvl l, by simp only [yC, dif_neg h]; exact hxl l⟩
  choose v hv1 hv2 using hyCv
  have hrspC : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt Q yC := by
    refine ⟨?_, hdimw⟩
    rw [show (fun j => algebraMap _ (Localization.AtPrime Q) (yC j)) = fun j => v j * w j from funext hv2,
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.span_range_units_mul _ v hv1, hw]
  let eqv := Fintype.equivFin ({i : Fin (s + 1) // _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n)
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.blowupDivisors (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) c n zG i) ≤ Q} ⊕
      {D₀ : Fin r // D₀ ∉ Dset ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n)
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) c n (dG D₀)) ≤ Q})
  obtain ⟨d', y'', σ'', hσ''i, hrsp'', heq'', hhom''⟩ :=
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.exists_homogeneous_regularParameters_extending k K r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) hCgr hCn Q hQh hregU _
      (fun a => mem (eqv.symm a)) (fun a => hmemhom _)
      ⟨p, yC, fun a => ι (τ' (eqv.symm a)), fun a b h => eqv.symm.injective (hτi (hιi h)), hrspC,
        fun a => hyC _⟩
  have hfin : ∀ b, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) (S b)).map
      (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) (Localization.AtPrime Q)) =
      Ideal.span {(algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n) (Localization.AtPrime Q)
        (y'' (σ'' (eqv b))))} := by
    intro b
    rw [heq'' (eqv b), Equiv.symm_apply_apply, hmemval, hval]
  refine ⟨hregU, d', y'', hhom'', hrsp'', fun b => σ'' (eqv b), fun a b h => eqv.injective (hσ''i h),
    fun i => hfin (Sum.inl i), fun D₀ => hfin (Sum.inr D₀)⟩

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupNormalCrossingsOnExceptional
