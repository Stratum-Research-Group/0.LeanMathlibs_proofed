import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.DerivationOnClosureAndFieldRange
import Desingularization.LogResolution.StableChartRefinement.DualDerivationBound
import Desingularization.LogResolution.StableChartRefinement.PushedJacobianBound
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionTateExpansion
import Desingularization.LogResolution.StableChartRefinement.RestrictedPowerSeriesGaussNorm
import Desingularization.LogResolution.ValuationCharts.TrivialValuationDerivations
import Desingularization.LogResolution.ValuationCharts.TrivialValuationProductCharts
open IntermediateField Matrix
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.DerivationExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.LogJacobian

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1}

theorem jacobianDerivationsExist_of_hasLocalMonomialization [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hw : Henselization.IsTrivialOn k Ω (normValuation Ω)) (hE : HasLocalMonomialization κg (normValuation Ω) K) :
    JacobianDerivationsExist p K a FF ℓA := by
  intro X Y m b r hr hb Qb hQ hQb _hF
  have hD := Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.dualDerivationsExistUnique_of_isTrivialOn hw
  have hT : PresentedFunctionTateExpansion.{u} := presentedFunctionTateExpansion
  obtain ⟨_, _⟩ := LogNormalizer.ringExpChar_prime_and_charP k Ω
  have hG : RestrictedPowerSeriesGaussNorm.{u} := restrictedPowerSeriesGaussNorm
  obtain ⟨θ', hθ'1, hθ'⟩ := X.zero K.val (fun f => rfl)
  set θ : ℝ := max θ' 0 with hθdef
  have hθ0 : 0 ≤ θ := le_max_right _ _
  have hθ1 : θ < 1 := max_lt hθ'1 one_pos
  have hP : ∀ f : K, ‖thetaAtZero X f - f‖ ≤ θ * ‖(f : Ω)‖ := fun f =>
    (hθ' f).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  refine ⟨θ.toNNReal, ?_, fun C'' hLE hθC => ?_⟩
  · rw [Real.toNNReal_lt_iff_lt_coe hθ0]; simpa using hθ1
  have hθε : θ < C''.infLogJacobianNorm := (Real.toNNReal_lt_iff_lt_coe hθ0).1 hθC
  set ε : ℝ≥0 := C''.infLogJacobianNorm with hεdef
  have hε1 : ε ≤ 1 := ((Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.expNegEpsProperties_of_isTrivialOn hw) κg K hE C'' (isCenterOfFiniteType_of_isDominatedBy X.G₁ hLE)).1
  have hεpos : (0 : ℝ≥0) < ε := lt_of_le_of_lt bot_le hθC
  obtain ⟨d, hd⟩ := (hD K C'').1
  set e := chartIdxEquiv X.C₁ C''
  have hdK : ∀ l (h : K), ‖d l h‖₊ ≤ ε⁻¹ * ‖(h : Ω)‖₊ := fun l h => by
    have := JacobianBound.nnnorm_dualDerivation_mul_infLogJacobianNorm_le hD hE C'' (isCenterOfFiniteType_of_isDominatedBy X.G₁ hLE) hd l h
    rw [← div_eq_inv_mul, le_div_iff₀ hεpos]; exact this
  have hε1' : (1 : ℝ≥0) ≤ ε⁻¹ := (one_le_inv₀ hεpos).2 hε1
  have hr0 : ∀ i, 0 < r i := fun i => (hr i).1
  have hrl := fun i : X.C₁.CoordinateIndex => exists_derivation_closureAdjoinParameters_and_fieldRange hT Y b r hr0 hb Qb hQ hQb (d (e i)) ε⁻¹ (hdK _) 0 (by simp) ε⁻¹ le_rfl 0
    (by simp)
  choose Dl2 Dl hl1 hl2 hl3 hl4 hl5 hl6 hl7 using hrl
  obtain ⟨Du2, Du, hu1, hu2, hu3, hu4, hu5, hu6, hu7⟩ := exists_derivation_closureAdjoinParameters_and_fieldRange hT Y b r hr0 hb Qb hQ hQb 0 1 (by simp) 1 (by simp)
    ε⁻¹ hε1' 0 (by simp)
  have hrb := fun j : Fin m => exists_derivation_closureAdjoinParameters_and_fieldRange hT Y b r hr0 hb Qb hQ hQb 0 0 (by simp) 0 (by simp) ε⁻¹ bot_le
    (Pi.single j 1) (fun l => by
      by_cases hl : l = j
      · subst hl; simpa using hε1'
      · simp [Pi.single_apply, hl])
  choose Db2 Db hb1 hb2 hb3 hb4 hb5 hb6 hb7 using hrb
  let Dall : X.C₁.CoordinateIndex ⊕ Fin (m + 1) → Derivation k Qb.fieldRange Ω := Sum.elim Dl (Fin.cons Du Db)
  have hbound : ∀ ρ (f : Qb.fieldRange), ‖Dall ρ f‖₊ ≤ ε⁻¹ * ‖(f : Ω)‖₊ := by
    intro ρ f
    rcases ρ with i | j
    · exact hl7 i f
    · refine Fin.cases ?_ (fun l => ?_) j
      · exact hu7 f
      · exact hb7 l f
  refine ⟨Dall, fun ρ f => ?_, fun τ ν hτ hν hj => ?_⟩
  · have h1 := hbound ρ f
    calc ‖Dall ρ f‖₊ * ε ^ 2 ≤ ε⁻¹ * ‖(f : Ω)‖₊ * ε ^ 2 := mul_le_mul_of_nonneg_right h1 bot_le
      _ = ‖(f : Ω)‖₊ * ε := by field_simp
      _ ≤ ‖(f : Ω)‖₊ * 1 := mul_le_mul_of_nonneg_left hε1 bot_le
      _ = ‖(f : Ω)‖₊ := mul_one _
  have hmK : ∀ {z : Ω}, z ∈ K → z ∈ adjoinTuple K ![Y.u] := fun hz => (le_sup_left : K ≤ adjoinTuple K ![Y.u]) hz
  let qt : X.C₁.CoordinateIndex → adjoinTuple K ![Y.u] := fun j => ⟨X.C₁.coords j, hmK (X.C₁.mem_of_mem_centerRing (X.C₁.coords_mem j))⟩
  let qn : X.C₁.CoordinateIndex → adjoinTuple K ![Y.u] := fun j => ⟨X.C₁.logNormalizer j, hmK (X.C₁.mem_of_mem_centerRing (LogNormalizer.logNormalizer_mem_centerRing X.C₁ j))⟩
  have hτl : ∀ j, (τ (Sum.inl j) : Ω) = Y.Q (qt j) := fun j => by
    rw [hτ j ⟨X.C₁.coords j, (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) b) (qt j).2⟩ rfl]
    exact hQ (qt j) _ rfl
  have hνl : ∀ j, (ν (Sum.inl j) : Ω) = Y.Q (qn j) := fun j => by
    rw [hν j ⟨X.C₁.logNormalizer j, (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) b) (qn j).2⟩ rfl]
    exact hQ (qn j) _ rfl
  have hτ0 : (τ (Sum.inr 0) : Ω) = Y.u := by simpa using (hj 0).1
  have hτs : ∀ l : Fin m, (τ (Sum.inr l.succ) : Ω) = b l := fun l => by simpa using (hj l.succ).1
  have hν0 : (ν (Sum.inr 0) : Ω) = Y.u := by simpa using (hj 0).2
  have hνs : ∀ l : Fin m, (ν (Sum.inr l.succ) : Ω) = b l := fun l => by simpa using (hj l.succ).2
  set uE : closureAdjoinParameters Y := ⟨Y.u, le_topologicalClosure _ (gaussVariable_mem_adjoinParameters Y)⟩
  have hbne : ∀ l, b l ≠ 0 := fun l h0 => by
    have := hb.1 l
    rw [h0, map_zero] at this
    exact (hr l).1.ne this
  have hu0 := gaussVariable_ne_zero Y
  set Mx := of fun i j => Dall i (τ j) / (ν j : Ω) with hMx
  have h12 : Mx.toBlocks₁₂ = 0 := by
    ext i j
    simp only [toBlocks₁₂, hMx, of_apply, Dall, Sum.elim_inl, Matrix.zero_apply]
    refine Fin.cases ?_ (fun l => ?_) j
    · rw [hl5 i _ uE hτ0 (gaussVariable_mem_fieldRange_embedding Y), hl2 i uE rfl, zero_mul, zero_div]
    · rw [hl6 i l _ (hτs l)]; simp
  have h22 : Mx.toBlocks₂₂ = 1 := by
    ext a j
    simp only [toBlocks₂₂, hMx, of_apply, Dall, Sum.elim_inr]
    refine Fin.cases ?_ (fun l' => ?_) a
    · refine Fin.cases ?_ (fun l => ?_) j
      · rw [Fin.cons_zero, hu5 _ uE hτ0 (gaussVariable_mem_fieldRange_embedding Y), hu2 uE rfl, one_mul, hν0, div_self hu0]; simp
      · rw [Fin.cons_zero, hu6 l _ (hτs l)]; simp [Matrix.one_apply, (Fin.succ_ne_zero l).symm]
    · refine Fin.cases ?_ (fun l => ?_) j
      · rw [Fin.cons_succ, hb5 l' _ uE hτ0 (gaussVariable_mem_fieldRange_embedding Y), hb2 l' uE rfl, zero_mul, zero_div]
        simp [Matrix.one_apply, (Fin.succ_ne_zero l').symm]
      · rw [Fin.cons_succ, hb6 l' l _ (hτs l), hνs l, mul_div_assoc, div_self (hbne l), mul_one]
        by_cases hl : l = l'
        · subst hl; simp
        · simp [Pi.single_apply, hl, Matrix.one_apply, Ne.symm hl]
  have hdet : Mx.det = Mx.toBlocks₁₁.det := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks Mx]
    rw [h12, h22, det_fromBlocks_zero₁₂, det_one, mul_one]
  have h11 : Mx.toBlocks₁₁ =
      of fun i j => Dl2 i ⟨Y.Q (qt j), fieldRange_embedding_le_closureAdjoinParameters hT Y ⟨qt j, rfl⟩⟩ / Y.Q (qn j) := by
    ext i j
    simp only [toBlocks₁₁, hMx, of_apply, Dall, Sum.elim_inl]
    rw [hl5 i (τ (Sum.inl j)) ⟨Y.Q (qt j), fieldRange_embedding_le_closureAdjoinParameters hT Y ⟨qt j, rfl⟩⟩ (hτl j) ⟨qt j, rfl⟩, hνl j]
  show X.C₁.infLogJacobianNorm ≤ ‖Mx.det‖₊
  rw [hdet, h11]
  refine infLogJacobianNorm_le_nnnorm_det_embedding hD hT hG Y C'' hLE hd θ hθ0 hθε hε1 hP Dl2 (fun i f => hl1 i f _ rfl)
    (fun i g => ?_) (fun i g hg => by rw [hl2 i g hg, zero_mul]) (fun i l g hg => hl3 i l g hg) qt qn
    (fun j => rfl) (fun j => rfl)
  have h := hl4 i g
  calc ‖Dl2 i g‖₊ * ε ≤ ε⁻¹ * ‖(g : Ω)‖₊ * ε := mul_le_mul_of_nonneg_right h bot_le
    _ = ‖(g : Ω)‖₊ := by field_simp

end Desingularization.LogResolution.PushedBall.DerivationExtension

namespace Desingularization.LogResolution.PushedBall

theorem jacobianDerivationsAmbient : JacobianDerivationsAmbient.{u} := by
  intro k κ _ _ _ _ _ p _ _ hrk κg K _hvff hE N a _ha n FF nA ℓA
  have hB := Desingularization.LogResolution.AdditiveWords.hahnFieldIsLargeComplete k κ p hrk
  haveI : CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ) := hB.2
  haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  exact DerivationExtension.jacobianDerivationsExist_of_hasLocalMonomialization (LogNormalizer.isTrivialOn_of_isLargeHahnField hB.1) hE

end Desingularization.LogResolution.PushedBall
