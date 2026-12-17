import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.CorrespondencePreservesUnits
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.UnitsModuloDistinguishedIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedQuotientUnits end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedQuotientUnits
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace DoubleChartLocalization
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedQuotientUnits
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DoubleChartLocalization.isUnit_of_isUnit_mk_of_isDistinguished (V : PerfectCompleteValuation p O) (ξ x : WittVector p O) (hξ : IsDistinguished V ξ)
    (hx : IsUnit (Ideal.Quotient.mk (Ideal.span {ξ}) x)) : IsUnit x := by
  obtain ⟨a, w, ha, -, rfl⟩ := hξ
  obtain ⟨b, hb⟩ := hx.exists_right_inv
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hb
  obtain ⟨d, hd⟩ := hb
  have hcc := congrArg (WittVector.constantCoeff : WittVector p O →+* O) hd
  simp only [map_mul, map_sub, map_one, map_add, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero,
    WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero] at hcc
  have hlt : V.v (d.coeff 0 * a) < V.v 1 := by
    rw [map_mul, map_one]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (V.le_one _)) ha
  have h1 : V.v (x.coeff 0 * c.coeff 0) = 1 := by
    rw [show x.coeff 0 * c.coeff 0 = 1 + d.coeff 0 * a by rw [hcc]; ring,
      Valuation.map_add_eq_of_lt_left V.v (by rw [add_comm] at *; exact hlt) |>.trans (map_one _)]
  rw [CorrespondenceUnits.isUnit_wittVector_iff_isUnit_coeff_zero, CorrespondenceUnits.isUnit_iff_v_eq_one V]
  apply le_antisymm (V.le_one _)
  rw [map_mul] at h1
  calc (1 : NNReal) = V.v (x.coeff 0) * V.v (c.coeff 0) := h1.symm
    _ ≤ V.v (x.coeff 0) := mul_le_of_le_one_right (by positivity) (V.le_one _)

namespace AdicExtension
variable {S S' T : Type*} [CommRing S] [CommRing S'] [CommRing T]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DoubleChartLocalization.AdicExtension.smodEq_pow_smul_top_iff_sub_mem (J : Ideal T) (n : ℕ) (a b : T) :
    a ≡ b [SMOD (J ^ n • ⊤ : Submodule T T)] ↔ a - b ∈ J ^ n := by
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DoubleChartLocalization.AdicExtension.map_mem_pow_of_forall_map_mem (g : S →+* T) (I : Ideal S) (J : Ideal T) (hgI : ∀ x ∈ I, g x ∈ J) (M : ℕ) {x : S}
    (hx : x ∈ I ^ M) : g x ∈ J ^ M := by
  have h1 : Ideal.map g I ≤ J := Ideal.map_le_iff_le_comap.2 (fun y hy => hgI y hy)
  have h2 : g x ∈ Ideal.map g (I ^ M) := Ideal.mem_map_of_mem g hx
  rw [Ideal.map_pow] at h2
  exact Ideal.pow_right_mono h1 M h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DoubleChartLocalization.AdicExtension.map_mul_pow_sub_mem_pow_of_approx (loc : S →+* S') (h : S) (I : Ideal S) (I' : Ideal S') (g : S →+* T) (J : Ideal T) (v : T)
    (hstrict : ∀ (M : ℕ) (a : S), loc a ∈ I' ^ M → ∃ k : ℕ, h ^ k * a ∈ I ^ M)
    (hgI : ∀ x ∈ I, g x ∈ J) (hv : g h * v = 1) {M : ℕ} {s' : S'} {a a' : S} {k k' : ℕ}
    (ha : s' * loc h ^ k - loc a ∈ I' ^ M) (ha' : s' * loc h ^ k' - loc a' ∈ I' ^ M) :
    g a * v ^ k - g a' * v ^ k' ∈ J ^ M := by
  have hw : ∀ n, g h ^ n * v ^ n = 1 := fun n => by rw [← mul_pow, hv, one_pow]
  have hlb : loc (a * h ^ k' - a' * h ^ k) =
      (s' * loc h ^ k' - loc a') * loc h ^ k - (s' * loc h ^ k - loc a) * loc h ^ k' := by
    rw [map_sub, map_mul, map_mul, map_pow, map_pow]; ring
  have hbm : loc (a * h ^ k' - a' * h ^ k) ∈ I' ^ M := by
    rw [hlb]; exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ ha') (Ideal.mul_mem_right _ _ ha)
  obtain ⟨k'', hk''⟩ := hstrict M _ hbm
  have hgb : g (a * h ^ k' - a' * h ^ k) ∈ J ^ M := by
    have := Ideal.mul_mem_right (v ^ k'') _ (map_mem_pow_of_forall_map_mem g I J hgI M hk'')
    rwa [map_mul, map_pow, mul_comm (g h ^ k'') _, mul_assoc, hw, mul_one] at this
  have e : g a * v ^ k - g a' * v ^ k' = g (a * h ^ k' - a' * h ^ k) * v ^ (k + k') := by
    calc g a * v ^ k - g a' * v ^ k'
        = g a * v ^ k * (g h ^ k' * v ^ k') - g a' * v ^ k' * (g h ^ k * v ^ k) := by rw [hw, hw]; ring
      _ = _ := by rw [map_sub, map_mul, map_mul, map_pow, map_pow, pow_add]; ring
  rw [e]; exact Ideal.mul_mem_right _ _ hgb

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DoubleChartLocalization.AdicExtension.exists_ringHom_comp_eq_of_isAdicComplete (loc : S →+* S') (h : S) (I : Ideal S) (I' : Ideal S') (g : S →+* T) (J : Ideal T)
    (hdense : ∀ (M : ℕ) (s' : S'), ∃ (a : S) (k : ℕ), s' * loc h ^ k - loc a ∈ I' ^ M)
    (hstrict : ∀ (M : ℕ) (a : S), loc a ∈ I' ^ M → ∃ k : ℕ, h ^ k * a ∈ I ^ M)
    (hgI : ∀ x ∈ I, g x ∈ J) (hg : IsUnit (g h)) (hJ : IsAdicComplete J T) :
    ∃ g' : S' →+* T, g'.comp loc = g ∧ ∀ (N : ℕ) (s' : S'), s' ∈ I' ^ N → g' s' ∈ J ^ N := by
  obtain ⟨v, hv⟩ := hg.exists_right_inv
  have hw : ∀ n, g h ^ n * v ^ n = 1 := fun n => by rw [← mul_pow, hv, one_pow]
  choose A Kf hA using hdense
  have hex : ∀ s' : S', ∃ L : T, ∀ (M : ℕ) (a : S) (k : ℕ),
      s' * loc h ^ k - loc a ∈ I' ^ M → L - g a * v ^ k ∈ J ^ M := by
    intro s'
    obtain ⟨L, hL⟩ := hJ.toIsPrecomplete.prec (f := fun n => g (A n s') * v ^ Kf n s') (fun {m n} hmn => by
      rw [smodEq_pow_smul_top_iff_sub_mem]
      exact map_mul_pow_sub_mem_pow_of_approx loc h I I' g J v hstrict hgI hv (hA m s') (Ideal.pow_le_pow_right hmn (hA n s')))
    refine ⟨L, fun M a k ha => ?_⟩
    have h1 := (smodEq_pow_smul_top_iff_sub_mem J M _ _).1 (hL M)
    have h2 := map_mul_pow_sub_mem_pow_of_approx loc h I I' g J v hstrict hgI hv (hA M s') ha
    have e : L - g a * v ^ k = (g (A M s') * v ^ Kf M s' - g a * v ^ k) - (g (A M s') * v ^ Kf M s' - L) := by
      ring
    rw [e]; exact Ideal.sub_mem _ h2 h1
  choose G hG using hex
  have huniq : ∀ (s' : S') (L : T),
      (∀ M, ∃ (a : S) (k : ℕ), s' * loc h ^ k - loc a ∈ I' ^ M ∧ L - g a * v ^ k ∈ J ^ M) → G s' = L := by
    intro s' L hL
    refine sub_eq_zero.1 (hJ.toIsHausdorff.haus (G s' - L) (fun n => ?_))
    rw [smodEq_pow_smul_top_iff_sub_mem, sub_zero]
    obtain ⟨a, k, ha, hL'⟩ := hL n
    have := Ideal.sub_mem _ (hG s' n a k ha) hL'
    rwa [show G s' - g a * v ^ k - (L - g a * v ^ k) = G s' - L by ring] at this
  refine ⟨{ toFun := G, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, ?_, ?_⟩
  · exact huniq 1 1 (fun M => ⟨1, 0, by simp, by simp⟩)
  · intro s' t'
    refine huniq _ _ (fun M => ⟨A M s' * A M t', Kf M s' + Kf M t', ?_, ?_⟩)
    · have e : s' * t' * loc h ^ (Kf M s' + Kf M t') - loc (A M s' * A M t') =
          (s' * loc h ^ Kf M s' - loc (A M s')) * (t' * loc h ^ Kf M t') +
            loc (A M s') * (t' * loc h ^ Kf M t' - loc (A M t')) := by
        rw [map_mul, pow_add]; ring
      rw [e]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (hA M s')) (Ideal.mul_mem_left _ _ (hA M t'))
    · have e : G s' * G t' - g (A M s' * A M t') * v ^ (Kf M s' + Kf M t') =
          (G s' - g (A M s') * v ^ Kf M s') * G t' +
            g (A M s') * v ^ Kf M s' * (G t' - g (A M t') * v ^ Kf M t') := by
        rw [map_mul, pow_add]; ring
      rw [e]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (hG s' M _ _ (hA M s')))
        (Ideal.mul_mem_left _ _ (hG t' M _ _ (hA M t')))
  · exact huniq 0 0 (fun M => ⟨0, 0, by simp, by simp⟩)
  · intro s' t'
    refine huniq _ _ (fun M => ⟨A M s' * h ^ Kf M t' + A M t' * h ^ Kf M s', Kf M s' + Kf M t', ?_, ?_⟩)
    · have e : (s' + t') * loc h ^ (Kf M s' + Kf M t') - loc (A M s' * h ^ Kf M t' + A M t' * h ^ Kf M s') =
          (s' * loc h ^ Kf M s' - loc (A M s')) * loc h ^ Kf M t' +
            (t' * loc h ^ Kf M t' - loc (A M t')) * loc h ^ Kf M s' := by
        rw [map_add, map_mul, map_mul, map_pow, map_pow, pow_add]; ring
      rw [e]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (hA M s')) (Ideal.mul_mem_right _ _ (hA M t'))
    · have e : G s' + G t' - g (A M s' * h ^ Kf M t' + A M t' * h ^ Kf M s') * v ^ (Kf M s' + Kf M t') =
          (G s' - g (A M s') * v ^ Kf M s') + (G t' - g (A M t') * v ^ Kf M t') := by
        have h1 := hw (Kf M s'); have h2 := hw (Kf M t')
        rw [map_add, map_mul, map_mul, map_pow, map_pow, pow_add]
        linear_combination (-(g (A M s') * v ^ Kf M s')) * h2 + (-(g (A M t') * v ^ Kf M t')) * h1
      rw [e]
      exact Ideal.add_mem _ (hG s' M _ _ (hA M s')) (hG t' M _ _ (hA M t'))
  · ext a
    exact huniq (loc a) (g a) (fun M => ⟨a, 0, by simp, by simp⟩)
  · intro N s' hs'
    have := hG s' N 0 0 (by simpa using hs')
    simpa using this

end AdicExtension

section
variable {n : ℕ} {S : Type u} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DoubleChartLocalization.exists_sub_monomial_pow_mul_mem_of_mem_completionIdeal_pow (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (Q : Ideal S) (c : S) (hc : (p : S) - C.monomial * c ∈ Q) (M : ℕ)
    (e : S) (he : e ∈ C.completionIdeal ^ M) : ∃ y : S, e - C.monomial ^ M * y ∈ Q := by
  have hmap : Ideal.map (Ideal.Quotient.mk Q) C.completionIdeal ≤ Ideal.span {Ideal.Quotient.mk Q C.monomial} := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.completionIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with rfl | rfl
    · have : Ideal.Quotient.mk Q (p : S) = Ideal.Quotient.mk Q C.monomial * Ideal.Quotient.mk Q c := by
        rw [← map_mul, Ideal.Quotient.eq]; exact hc
      rw [SetLike.mem_coe, this]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · exact Ideal.subset_span rfl
  have h1 : Ideal.Quotient.mk Q e ∈ Ideal.span {Ideal.Quotient.mk Q C.monomial ^ M} := by
    rw [← Ideal.span_singleton_pow]
    have h2 : Ideal.Quotient.mk Q e ∈ Ideal.map (Ideal.Quotient.mk Q) (C.completionIdeal ^ M) := Ideal.mem_map_of_mem _ he
    rw [Ideal.map_pow] at h2
    exact Ideal.pow_right_mono hmap M h2
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 h1
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨y, ?_⟩
  rw [← Ideal.Quotient.eq, map_mul, map_pow, mul_comm, hz]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DoubleChartLocalization.isUnit_add_monomial_mul (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) {u : S} (hu : IsUnit u) (y : S) : IsUnit (u + C.monomial * y) := by
  have hc : IsAdicComplete (Ideal.span {(p : S), ∏ i, C.τ (MvPolynomial.X i) ^ C.α i}) S := C.complete
  have hmem : C.monomial * y ∈ Ideal.span {(p : S), ∏ i, C.τ (MvPolynomial.X i) ^ C.α i} :=
    Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have hx : C.monomial * y ∈ (⊥ : Ideal S).jacobson :=
    IsAdicComplete.le_jacobson_bot (R := S) (I := Ideal.span {(p : S), ∏ i, C.τ (MvPolynomial.X i) ^ C.α i}) hmem
  have h1 := (Ideal.mem_jacobson_bot.1 hx) ↑hu.unit⁻¹
  have e : u + C.monomial * y = u * (C.monomial * y * ↑hu.unit⁻¹ + 1) := by
    rw [mul_add, mul_one, mul_comm u, mul_assoc, IsUnit.val_inv_mul, mul_one, add_comm]
  rw [e]; exact hu.mul h1

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DoubleChartLocalization.v_add_eq_one_of_lt_one (V : PerfectCompleteValuation p O) {x y : O} (hx : V.v x = 1) (hy : V.v y < 1) : V.v (x + y) = 1 := by
  rw [Valuation.map_add_eq_of_lt_left V.v (by rw [hx]; exact hy), hx]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DoubleChartLocalization.v_eq_one_of_v_mul_eq_one (V : PerfectCompleteValuation p O) {x y : O} (h : V.v (x * y) = 1) : V.v x = 1 := by
  apply le_antisymm (V.le_one _)
  rw [map_mul] at h
  calc (1 : NNReal) = V.v x * V.v y := h.symm
    _ ≤ V.v x := mul_le_of_le_one_right (by positivity) (V.le_one _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DoubleChartLocalization.v_mul_lt_one_of_lt_one (V : PerfectCompleteValuation p O) (x : O) {y : O} (hy : V.v y < 1) : V.v (x * y) < 1 := by
  rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (V.le_one _)) hy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DoubleChartLocalization.isUnit_iff_v_constantCoeff_eq_one (V : PerfectCompleteValuation p O) (x : WittVector p O) :
    IsUnit x ↔ V.v (WittVector.constantCoeff x) = 1 := by
  rw [CorrespondenceUnits.isUnit_wittVector_iff_isUnit_coeff_zero, CorrespondenceUnits.isUnit_iff_v_eq_one V, WittVector.constantCoeff_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DoubleChartLocalization.v_constantCoeff_lt_one_of_isDistinguished (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) :
    V.v (WittVector.constantCoeff ξ) < 1 := by
  obtain ⟨a, w, ha, -, rfl⟩ := hξ
  simpa [map_add, map_mul, map_natCast, CharP.cast_eq_zero, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero] using ha
end

end DoubleChartLocalization
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
