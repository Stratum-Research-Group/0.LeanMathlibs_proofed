import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PolydiscInvariance.ScaledChartRelation
noncomputable section
open scoped NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u

variable {k K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K'] [Algebra k K']

noncomputable def rescaleComp (w : K') (β : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PowerSeriesHom vk K' Unit) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PowerSeriesHom vk K' Unit :=
  ((rescaleAlgHom (fun _ => w)).restrictScalars k).comp β

theorem scaleAlgHom_apply (w : K') (β : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PowerSeriesHom vk K' Unit) (f : K') : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.rescaleComp w β f = Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.rescaleBy (fun _ => w) β f :=
  rescaleAlgHom_apply _ _

section
variable (η' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint vk K') (R : Subalgebra vk.integer K')

def HasSmallPositiveCoeffs (F : PowerSeries K') : Prop := ∀ n, PowerSeries.coeff n F ∈ R ∧ (n ≠ 0 → η'.v (PowerSeries.coeff n F) < 1)

theorem toFun_zero : η'.v 0 = 0 := (η'.supp 0 η'.R.zero_mem).2 (fun h => h.2.1 rfl)

variable {η' R}

theorem sum_mem_and_toFun_lt_one (hc : η'.HasCenter R) {ι : Type*} (s : Finset ι) (f : ι → K') (h : ∀ i ∈ s, f i ∈ R ∧ η'.v (f i) < 1) :
    (∑ i ∈ s, f i) ∈ R ∧ η'.v (∑ i ∈ s, f i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact ⟨R.zero_mem, by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.toFun_zero]; exact zero_lt_one⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact ⟨R.add_mem h1.1 h2.1, lt_of_le_of_lt (η'.add _ (hc.1 h1.1) _ (hc.1 h2.1)) (max_lt h1.2 h2.2)⟩

theorem mul_mem_and_toFun_lt_one (hc : η'.HasCenter R) {a b : K'} (ha : a ∈ R) (hb : b ∈ R) (h : η'.v a < 1 ∨ η'.v b < 1) :
    a * b ∈ R ∧ η'.v (a * b) < 1 := by
  refine ⟨R.mul_mem ha hb, ?_⟩
  rw [η'.mul a (hc.1 ha) b (hc.1 hb)]
  have h1 := (hc.2 a ha).1
  have h2 := (hc.2 b hb).1
  have h3 := η'.nonneg a
  have h4 := η'.nonneg b
  rcases h with h | h <;> nlinarith

theorem isAdmissibleSeries_mul (hc : η'.HasCenter R) {F G : PowerSeries K'} (hF : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.HasSmallPositiveCoeffs η' R F) (hG : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.HasSmallPositiveCoeffs η' R G) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.HasSmallPositiveCoeffs η' R (F * G) := by
  intro n
  rw [PowerSeries.coeff_mul]
  refine ⟨sum_mem fun p _ => R.mul_mem (hF p.1).1 (hG p.2).1, fun hn => ?_⟩
  refine (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.sum_mem_and_toFun_lt_one hc _ _ fun p hp => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.mul_mem_and_toFun_lt_one hc (hF p.1).1 (hG p.2).1 ?_).2
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  by_cases h1 : p.1 = 0
  · right; exact (hG p.2).2 (by omega)
  · left; exact (hF p.1).2 h1

theorem isAdmissibleSeries_one : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.HasSmallPositiveCoeffs η' R 1 := by
  intro n
  rw [PowerSeries.coeff_one]
  split_ifs with h
  · exact ⟨R.one_mem, fun hn => absurd h hn⟩
  · exact ⟨R.zero_mem, fun _ => by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.toFun_zero]; exact zero_lt_one⟩

theorem isAdmissibleSeries_prod (hc : η'.HasCenter R) {ι : Type*} (s : Finset ι) (f : ι → PowerSeries K') (h : ∀ i ∈ s, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.HasSmallPositiveCoeffs η' R (f i)) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.HasSmallPositiveCoeffs η' R (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.isAdmissibleSeries_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.isAdmissibleSeries_mul hc (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isAdmissibleSeries_of_mul_eq_one (hc : η'.HasCenter R) {F G : PowerSeries K'} (hG : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.HasSmallPositiveCoeffs η' R G) (hG0 : PowerSeries.constantCoeff G = 1)
    (hFG : F * G = 1) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.HasSmallPositiveCoeffs η' R F := by
  have hF0 : PowerSeries.constantCoeff F = 1 := by
    have := congrArg PowerSeries.constantCoeff hFG
    rwa [map_mul, hG0, mul_one, map_one] at this
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  by_cases hn : n = 0
  · subst hn
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hF0]
    exact ⟨R.one_mem, fun h => absurd rfl h⟩
  · have hmem : ((n, 0) : ℕ × ℕ) ∈ Finset.HasAntidiagonal.antidiagonal n := Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero n)
    have h := congrArg (PowerSeries.coeff n) hFG
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg hn, ← Finset.add_sum_erase _ _ hmem] at h
    beta_reduce at h
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0, mul_one] at h
    set S := ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal n).erase (n, 0), PowerSeries.coeff p.1 F * PowerSeries.coeff p.2 G with hSdef
    have hs : S ∈ R ∧ η'.v S < 1 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.sum_mem_and_toFun_lt_one hc _ _ fun p hp => by
      obtain ⟨hne, hp⟩ := Finset.mem_erase.1 hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have h2 : p.2 ≠ 0 := fun h0 => hne (Prod.ext (by omega) h0)
      have h1 : p.1 < n := by omega
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.mul_mem_and_toFun_lt_one hc (ih p.1 h1).1 (hG p.2).1 (Or.inr ((hG p.2).2 h2))
    have heq : PowerSeries.coeff n F = -S := eq_neg_of_add_eq_zero_left h
    rw [heq]
    refine ⟨R.neg_mem hs.1, fun _ => ?_⟩
    have hm1 : (-1 : K') ∈ R := R.neg_mem R.one_mem
    rw [neg_eq_neg_one_mul, η'.mul _ (hc.1 hm1) _ (hc.1 hs.1)]
    have h1 := (hc.2 _ hm1).1
    have h3 := η'.nonneg S
    have h4 := η'.nonneg (-1 : K')
    nlinarith [hs.2]
end

variable {η' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint vk K'}

theorem isVisible_of_isUnit_coeff_div_complement (C0 : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.FramedSemistableRing η') (β : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PowerSeriesHom vk K' Unit) (hmove : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.IsDeformationMap β)
    (hsc : ∀ i d, coeff d (β (C0.x i)) / C0.x i ∈ C0.R) {π : k} (hπ : π ≠ 0) {z0 : K'}
    (hz0 : z0 * ∏ i, C0.x i = algebraMap k K' π) {e : ℕ} (he : e ≠ 0)
    (hu : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn C0.R (coeff (Finsupp.single () e) (β z0) / z0)) : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.MovesVisibly C0.R (Set.range C0.x) β := by
  classical
  by_contra hV
  have hc := C0.cen
  have hx0 : ∀ i, C0.x i ≠ 0 := C0.x_ne
  have hπ' : algebraMap k K' π ≠ 0 := (map_ne_zero _).2 hπ
  let q : Fin C0.r → PowerSeries K' := fun i => PowerSeries.C (C0.x i)⁻¹ * β (C0.x i)
  have hq : ∀ i, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.HasSmallPositiveCoeffs η' C0.R (q i) := by
    intro i n
    have e1 : PowerSeries.coeff n (q i) = coeff (Finsupp.single () n) (β (C0.x i)) / C0.x i := by
      simp only [q, PowerSeries.coeff_C_mul]
      rw [div_eq_mul_inv, mul_comm (C0.x i)⁻¹]
      rfl
    rw [e1]
    refine ⟨hsc i _, fun hn => ?_⟩
    by_contra hge
    apply hV
    exact ⟨Finsupp.single () n, Finsupp.single_ne_zero.2 hn, Or.inr ⟨C0.x i, ⟨i, rfl⟩,
      Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.isUnit_of_hasCenter_of_toFun_eq_one hc (hsc i _) (le_antisymm (hc.2 _ (hsc i _)).1 (not_lt.1 hge))⟩⟩
  have hq0 : ∀ i, PowerSeries.constantCoeff (q i) = 1 := by
    intro i
    simp only [q, map_mul, PowerSeries.constantCoeff_C]
    rw [show PowerSeries.constantCoeff (β (C0.x i)) = C0.x i from hmove _]
    exact inv_mul_cancel₀ (hx0 i)
  let q0 : PowerSeries K' := PowerSeries.C z0⁻¹ * β z0
  have hb : β z0 * β (∏ i, C0.x i) = PowerSeries.C (algebraMap k K' π) := by
    rw [← map_mul, hz0, AlgHom.commutes, MvPowerSeries.algebraMap_apply]
    rfl
  have hmul : q0 * ∏ i, q i = 1 := by
    simp only [q0, q]
    rw [Finset.prod_mul_distrib, ← map_prod, ← map_prod]
    calc PowerSeries.C z0⁻¹ * β z0 * (PowerSeries.C (∏ i, (C0.x i)⁻¹) * β (∏ i, C0.x i))
        = PowerSeries.C (z0⁻¹ * ∏ i, (C0.x i)⁻¹) * (β z0 * β (∏ i, C0.x i)) := by rw [map_mul]; ring
      _ = 1 := by
        rw [hb, ← map_mul, Finset.prod_inv_distrib, ← mul_inv, hz0, inv_mul_cancel₀ hπ', map_one]
  have hT := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.isAdmissibleSeries_of_mul_eq_one hc (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.isAdmissibleSeries_prod hc _ _ fun i _ => hq i)
    (by rw [map_prod]; exact Finset.prod_eq_one fun i _ => hq0 i) hmul
  have he1 := (hT e).2 he
  have hce : PowerSeries.coeff e q0 = coeff (Finsupp.single () e) (β z0) / z0 := by
    simp only [q0, PowerSeries.coeff_C_mul]
    rw [div_eq_mul_inv, mul_comm z0⁻¹]
    rfl
  rw [hce] at he1
  exact ((hc.2 _ hu.1).2.1 he1) hu

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {L' : IntermediateField k Ω} {P' : K' →ₐ[k] Ω} {C0 : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.FramedSemistableRing η'} {C' : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L'}

theorem isVisible_scaled_of_chartRel_complementCoord (hRel : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageChart P' C0 C') (hP' : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η' P') (hL' : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageField P' L')
    (τ' : L' →ₐ[k] PowerSeries L') (α' : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PowerSeriesHom vk K' Unit) (hmove : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.IsDeformationMap α')
    (hco : ∀ (f : K') (z : L'), (z : Ω) = P' f → ∀ n : ℕ,
      ((PowerSeries.coeff n (τ' z) : L') : Ω) = P' (coeff (Finsupp.single () n) (α' f)))
    (w : K') (u0 : Ω) (hw : P' w = u0)
    (hscale : ∀ i (f : L'), (f : Ω) = C'.x i → ∀ e, u0 ^ e * (PowerSeries.coeff e (τ' f) : L') / C'.x i ∈ C'.R)
    (hscale0 : ∀ f : L', (f : Ω) = C'.x0 → ∀ e, u0 ^ e * (PowerSeries.coeff e (τ' f) : L') / C'.x0 ∈ C'.R)
    (f : L') (e : ℕ) (he : 0 < e)
    (h : (f : Ω) = C'.x0 ∧ ‖u0 ^ e * (PowerSeries.coeff e (τ' f) : L') / C'.x0‖ = 1) :
    Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.MovesVisibly C0.R (Set.range C0.x) (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.rescaleBy (fun _ => w) α') := by
  have himg : ∀ (f : K') (z : L'), (z : Ω) = P' f → ∀ d,
      P' (coeff d (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.rescaleBy (fun _ => w) α' f)) = u0 ^ d () * ((PowerSeries.coeff (d ()) (τ' z) : L') : Ω) := by
    intro f z hz d
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.coeff_scaled_apply, map_mul, map_pow, hw, hco f z hz]
  have hz : ∀ f : K', ∃ z : L', (z : Ω) = P' f := fun f => ⟨⟨P' f, (hL' _).2 ⟨f, rfl⟩⟩, rfl⟩
  have hsc : ∀ i d, coeff d (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.rescaleComp w α' (C0.x i)) / C0.x i ∈ C0.R := by
    intro i d
    obtain ⟨i', hi'⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.exists_target_coord_eq_image hRel i
    obtain ⟨z, hz⟩ := hz (C0.x i)
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.scaleAlgHom_apply, ← Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.apply_mem_ring_iff hRel, map_div₀, himg _ z hz, ← hi']
    exact hscale i' z (by rw [hz, hi']) _
  have hmove' : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.IsDeformationMap (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.rescaleComp w α') := fun f => by
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.scaleAlgHom_apply, ← coeff_zero_eq_constantCoeff_apply, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.coeff_scaled_apply]
    simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, one_mul, Finsupp.single_zero]
    rw [coeff_zero_eq_constantCoeff_apply, hmove]
  obtain ⟨f0, hf0⟩ := (hL' f).1 f.2
  obtain ⟨hr, -, -, hx, -, -⟩ := hRel.2
  have hprod : ∏ i, C'.x i = P' (∏ i, C0.x i) := by
    rw [map_prod]; simp only [hx]
    exact Fintype.prod_equiv (finCongr hr) _ _ (fun i => rfl)
  have hz0 : f0 * ∏ i, C0.x i = algebraMap k K' C'.π := by
    apply P'.toRingHom.injective
    change P' (f0 * ∏ i, C0.x i) = P' (algebraMap k K' C'.π)
    rw [map_mul, ← hprod, hf0, h.1, C'.prod_eq, P'.commutes]
  have hmemq : coeff (Finsupp.single () e) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.rescaleComp w α' f0) / f0 ∈ C0.R := by
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.scaleAlgHom_apply, ← Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.apply_mem_ring_iff hRel, map_div₀, himg _ f hf0.symm, hf0, h.1]
    simpa using hscale0 f h.1 e
  have hu : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn C0.R (coeff (Finsupp.single () e) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.rescaleComp w α' f0) / f0) := by
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.isUnit_of_hasCenter_of_toFun_eq_one C0.cen hmemq ?_
    rw [← hP'.2.1, map_div₀, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.scaleAlgHom_apply, himg _ f hf0.symm, hf0, h.1]
    simpa using h.2
  have hfun : (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.rescaleBy (fun _ => w) α') = ⇑(Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.rescaleComp w α') := funext fun f => (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.scaleAlgHom_apply w α' f).symm
  rw [hfun]
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.isVisible_of_isUnit_coeff_div_complement C0 (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.rescaleComp w α') hmove' hsc C'.pi_ne hz0 he.ne' hu

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries
