import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ReesToAssociatedGraded
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace LogRegularNormality
universe u
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AssociatedGradedDimension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.WeightFiltrationGraded

theorem exists_addMonoidHom_nat_eq_zero_imp_eq_zero {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (hQ : Q.FG) (hs : ∀ a ∈ Q, -a ∈ Q → a = 0) :
    ∃ lam : Q →+ ℕ, ∀ q, lam q = 0 → q = 0 := by
  obtain ⟨l, hl⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.exists_functional_exposing_face Q hQ {0} rfl (fun a ha b hb => by
    simp only [Set.mem_singleton_iff]
    constructor
    · intro h
      have hb' : b = -a := eq_neg_of_add_eq_zero_right h
      have ha0 : a = 0 := hs a ha (hb' ▸ hb)
      exact ⟨ha0, by rw [hb', ha0, neg_zero]⟩
    · rintro ⟨rfl, rfl⟩; simp)
  refine ⟨{ toFun := fun q => (l q).toNat, map_zero' := by simp, map_add' := fun a b => ?_ }, fun q hq => ?_⟩
  · have := (hl a a.2).1; have := (hl b b.2).1
    simp only [AddSubmonoid.coe_add, map_add]; omega
  · have h0 := (hl q q.2).1
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hq
    exact Subtype.ext ((hl q q.2).2.mp (by omega))

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem exists_common_denominator {R : Subalgebra k K} (hfrac : ∀ x : K, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x = a / b) (T : Finset K) :
    ∃ d ∈ R, d ≠ 0 ∧ ∀ s ∈ T, d * s ∈ R := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, R.one_mem, one_ne_zero, by simp⟩
  | insert s T hsT ih =>
    obtain ⟨d, hdR, hd0, hd⟩ := ih
    obtain ⟨a1, ha1, b1, hb1, hb10, hs⟩ := hfrac s
    refine ⟨d * b1, R.mul_mem hdR hb1, mul_ne_zero hd0 hb10, fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · have : d * b1 * y = d * a1 := by rw [hs]; field_simp
      rw [this]; exact R.mul_mem hdR ha1
    · have : d * b1 * y = b1 * (d * y) := by ring
      rw [this]; exact R.mul_mem hb1 (hd y hy)

theorem mem_of_isIntegral_of_logCoordinates (hbb : KrullDimAssociatedGradedEq.{u}) {R : Subalgebra k K} [IsLocalRing R] [IsNoetherianRing R]
    {πR : Set K} (C : LogCoordinates R πR) (hfrac : ∀ x : K, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x = a / b) :
    ∀ x : K, IsIntegral R x → x ∈ R := by
  classical
  have hsh : ∀ a ∈ C.Q, -a ∈ C.Q → a = 0 := by
    intro a ha hna
    have hinv : ((∏ i, C.e i ^ (-a) i : Kˣ) : K) = ((∏ i, C.e i ^ a i : Kˣ) : K)⁻¹ := by
      simp [zpow_neg, Finset.prod_inv_distrib]
    have hU : IsUnitIn R ((∏ i, C.e i ^ a i : Kˣ) : K) :=
      ⟨C.mem a ha, Units.ne_zero _, hinv ▸ C.mem (-a) hna⟩
    exact C.inj a ha 0 C.Q.zero_mem _ hU (by simp)
  obtain ⟨lam, hlam0⟩ := exists_addMonoidHom_nat_eq_zero_imp_eq_zero C.Q C.fg hsh
  set χ := LogRegularWeightFiltration.chartMonoidHom C
  have hχ := LogRegularWeightFiltration.chartMonoidHom_mem_maximalIdeal C
  have hF : (weightFiltration χ lam).F 1 = nonUnitMonomialIdeal R C.e C.Q := by
    change weightIdeal _ _ 1 = _
    rw [weightIdeal_one_eq_nonzeroMonomialIdeal _ _ hlam0, nonzeroMonomialIdeal, nonUnitMonomialIdeal]
    congr 1; ext x
    constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨q, q.2, fun h => hq (Subtype.ext h), rfl⟩
    · rintro ⟨a, ha, ha0, hx⟩
      exact ⟨⟨a, ha⟩, fun h => ha0 (congrArg Subtype.val h), Subtype.ext hx⟩
  have hreg := LogRegularWeightFiltration.isRegularLocalRing_quotient_nonUnitMonomialIdeal C
  have hdomb : IsDomain (R ⧸ (weightFiltration χ lam).F 1) := by
    rw [hF]; exact Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _
  have hdivb : IsCompletelyIntegrallyClosedDvd (R ⧸ (weightFiltration χ lam).F 1) := by
    rw [hF]
    have := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain (R ⧸ nonUnitMonomialIdeal R C.e C.Q)
    have := Desingularization.LogResolution.SchemeModels.IsIntegrallyClosedOfIsRegular.isIntegrallyClosed_of_isRegularLocalRing (R ⧸ nonUnitMonomialIdeal R C.e C.Q)
    exact isCompletelyIntegrallyClosedDvd_of_isIntegrallyClosed _
  have hdim : ringKrullDim R = ringKrullDim (R ⧸ (weightFiltration χ lam).F 1) +
      (MonoidAlgebraDimension.spanFinrank C.Q : WithBot ℕ∞) := by
    rw [hF, C.dim, C.dimq, LogRegularWeightFiltration.spanFinrank_monoid_eq_monoidRank]; push_cast; exact add_comm _ _
  obtain ⟨hbij, -, hdomR⟩ := bijective_and_isDomain_of_ringKrullDim_eq χ lam hbb C.fg hlam0 hχ hdim
  have hdivR : IsCompletelyIntegrallyClosedDvd R := isCompletelyIntegrallyClosedDvd_of_bijective χ lam C.fg C.sat hlam0 hχ hbij hdivb
  intro x hx
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x
  obtain ⟨S, hS⟩ := hx.fg_adjoin_singleton
  obtain ⟨d, hdR, hd0, hdS⟩ := exists_common_denominator hfrac S
  have hdy : ∀ y ∈ Submodule.span R (S : Set K), d * y ∈ R := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact hdS y hy
    | zero => simp
    | add y z _ _ h1 h2 => rw [mul_add]; exact R.add_mem h1 h2
    | smul c y _ h1 =>
      rw [Algebra.smul_def, mul_left_comm]
      exact R.mul_mem c.2 h1
  have hpow : ∀ n : ℕ, d * (a / b) ^ n ∈ R := fun n => hdy _ (by
    rw [hS, Subalgebra.mem_toSubmodule]
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) n)
  have hb0' : (⟨b, hb⟩ : R) ≠ 0 := fun h => hb0 (congrArg Subtype.val h)
  have hd0' : (⟨d, hdR⟩ : R) ≠ 0 := fun h => hd0 (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := hdivR ⟨a, ha⟩ ⟨b, hb⟩ ⟨d, hdR⟩ hb0' hd0' (fun n => ⟨⟨_, hpow n⟩, by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow]
    rw [div_pow]
    field_simp⟩)
  have hac : a = b * c := congrArg Subtype.val hc
  rw [hac, mul_div_cancel_left₀ _ hb0]
  exact c.2

end LogRegularNormality
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
