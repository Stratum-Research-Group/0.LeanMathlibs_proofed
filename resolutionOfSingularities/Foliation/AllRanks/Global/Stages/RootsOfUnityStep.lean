import Desingularization.MathlibCompat.RingHom
import Foliation.AllRanks.Global.Stages.KummerStepEtale
import Foliation.AllRanks.Resolution.InvariantChartTheoremsAnyUniverse

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace Foliation.AllRanks.Global.Stages

open Resolution Presentation StageRestriction KummerStep Polynomial

theorem stepOnTrivialChart : StepOnTrivialChart.{u, v} := by
  intro E _ A B _ _ _ ρ n δ cT pi b jB hP hj D0 hD D hS v e he hlt D1 hc
  obtain ⟨hdat, ⟨hr, g, hg, hgeq⟩, hft, hsp, hpi, hcomp, hR, halg, ⟨g0, hg0, het⟩, hloc⟩ := hS
  have hc' : ∀ i f, D1 i (algebraMap D.M (RootAdjoinedRing e (1 : D.M)) f) =
      algebraMap D.M (RootAdjoinedRing e (1 : D.M)) (D.Δ.derivation i f) := hc
  have heval : (X ^ e - Polynomial.C (1 : D.M)).eval₂ D.π 1 = 0 := by simp
  have hπι : ∀ f, AdjoinRoot.lift D.π 1 heval (algebraMap D.M (RootAdjoinedRing e (1 : D.M)) f) = D.π f :=
    fun f => AdjoinRoot.lift_of heval
  have hπs : AdjoinRoot.lift D.π 1 heval (adjoinedRoot e (1 : D.M)) = 1 := AdjoinRoot.lift_root heval
  have hπmk : ∀ p : D.M[X], AdjoinRoot.lift D.π 1 heval (AdjoinRoot.mk _ p) = D.π (p.eval 1) := by
    intro p
    rw [AdjoinRoot.lift_mk]
    conv_lhs => rw [show (1 : E) = D.π 1 from (RingHom.map_one _).symm]
    exact Polynomial.eval₂_hom _ _
  have heu : IsUnit ((e : ℕ) : D.M) := hdat.2.1 e (by omega)
  haveI hEt : Algebra.Etale D.M (RootAdjoinedRing e (1 : D.M)) := etale_adjoinRoot_X_pow_sub_one e he heu
  obtain ⟨D1', _hc1', huniq, hdat1⟩ := AnyUniverse.adjoinUnitRootIsDatum.{v} D.Δ e hdat he 1 isUnit_one
  have hD1 : D1 = D1' := huniq D1 hc
  subst hD1
  refine ⟨AdjoinRoot.lift D.π 1 heval, hπι, hπs, ⟨hdat1, ⟨hr,
    g.map (Localization.awayMap (algebraMap D.M (RootAdjoinedRing e (1 : D.M))) D.rootProduct), ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hg.map _
  · intro i f
    have e1 := congrArg (Localization.awayMap (algebraMap D.M (RootAdjoinedRing e (1 : D.M))) D.rootProduct) (hgeq i f)
    rw [RingHom.map_finsetSum] at e1
    simp only [RingHom.map_mul] at e1
    have hm : ∀ y : D.M, Localization.awayMap (algebraMap D.M (RootAdjoinedRing e (1 : D.M))) D.rootProduct
        (algebraMap D.M (Localization.Away D.rootProduct) y) =
        algebraMap (RootAdjoinedRing e (1 : D.M)) (Localization.Away (algebraMap D.M (RootAdjoinedRing e (1 : D.M)) D.rootProduct))
          (algebraMap D.M (RootAdjoinedRing e (1 : D.M)) y) := fun y => IsLocalization.map_eq _ _
    simp only [hm] at e1
    rw [← hc'] at e1
    exact e1
  · show RingHom.FiniteType ((algebraMap D.M (RootAdjoinedRing e (1 : D.M))).comp D.σ0)
    refine RingHom.FiniteType.comp ?_ hft
    exact RingHom.FiniteType.of_finitePresentation
      (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  · show AdjoinRoot.lift D.π 1 heval (algebraMap D.M (RootAdjoinedRing e (1 : D.M)) D.rootProduct) ≠ 0
    rw [hπι]; exact hsp
  · intro i f hf
    refine derivation_mapsTo_map_ideal (((algebraMap D.M (RootAdjoinedRing e (1 : D.M))).comp D.σ0).comp MvPolynomial.C) pi
      (D1 i) (fun x hx => ?_) f hf
    have h1 : D.Δ.derivation i (D.σ0 (MvPolynomial.C x)) ∈ pi.map (D.σ0.comp MvPolynomial.C) :=
      hpi i _ (Ideal.mem_map_of_mem (D.σ0.comp MvPolynomial.C) hx)
    have h2 := Ideal.mem_map_of_mem (algebraMap D.M (RootAdjoinedRing e (1 : D.M))) h1
    rw [Ideal.map_map] at h2
    show D1 i (algebraMap D.M (RootAdjoinedRing e (1 : D.M)) (D.σ0 (MvPolynomial.C x))) ∈ _
    rw [hc']
    exact h2
  · show (AdjoinRoot.lift D.π 1 heval).comp ((algebraMap D.M (RootAdjoinedRing e (1 : D.M))).comp D.σ0) = _
    rw [← RingHom.comp_assoc, ← hcomp]
    congr 1
    exact RingHom.ext hπι
  · show D.Δ.ideal.map (algebraMap D.M (RootAdjoinedRing e (1 : D.M))) ≤ RingHom.ker (AdjoinRoot.lift D.π 1 heval)
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker, hπι]
    exact hR hx
  · intro m
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective m
    show IsAlgebraic _ (AdjoinRoot.lift D.π 1 heval (AdjoinRoot.mk _ p))
    rw [hπmk]; exact halg _
  · refine ⟨algebraMap D.M (RootAdjoinedRing e (1 : D.M)) g0, ?_, ?_⟩
    · rw [RingHom.mem_ker, hπι]; exact fun h => hg0 (RingHom.mem_ker.mpr h)
    · exact etale_comp_of_etale_away D.σ0 g0 het (RootAdjoinedRing e (1 : D.M))
        (Localization.Away (algebraMap D.M (RootAdjoinedRing e (1 : D.M)) g0))
  · intro y hy
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
    have hy' : D.π (p.eval 1) = 0 := by rw [← hπmk]; exact RingHom.mem_ker.mp hy
    obtain ⟨u', hu', hu'R⟩ := hloc (p.eval 1) (RingHom.mem_ker.mpr hy')
    set c := p.eval 1
    set s := adjoinedRoot e (1 : D.M)
    have hroot : (p - Polynomial.C c).IsRoot 1 := by simp [c]
    have hdec := (Polynomial.mul_divByMonic_eq_iff_isRoot (a := (1 : D.M))).mpr hroot
    have hse : s ^ e = 1 := by
      have h0 := AdjoinRoot.eval₂_root (X ^ e - Polynomial.C (1 : D.M))
      simp only [eval₂_sub, eval₂_X_pow, RingHom.map_one, eval₂_one] at h0
      exact sub_eq_zero.mp h0
    have hU : (∑ i ∈ Finset.range e, s ^ i) * (s - 1) = 0 := by
      rw [geom_sum_mul, hse, sub_self]
    have hmk : AdjoinRoot.mk (X ^ e - Polynomial.C (1 : D.M)) p =
        algebraMap D.M (RootAdjoinedRing e (1 : D.M)) c +
          (s - 1) * AdjoinRoot.mk _ ((p - Polynomial.C c) /ₘ (X - Polynomial.C 1)) := by
      have hp : p = Polynomial.C c + (X - Polynomial.C 1) * ((p - Polynomial.C c) /ₘ (X - Polynomial.C 1)) := by
        rw [hdec]; ring
      conv_lhs => rw [hp]
      rw [RingHom.map_add, RingHom.map_mul, RingHom.map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C, AdjoinRoot.mk_C,
        RingHom.map_one (AdjoinRoot.of _)]
      rfl
    refine ⟨algebraMap D.M (RootAdjoinedRing e (1 : D.M)) u' * ∑ i ∈ Finset.range e, s ^ i, ?_, ?_⟩
    · rw [RingHom.mem_ker, RingHom.map_mul, hπι, RingHom.map_finsetSum]
      simp only [RingHom.map_pow, s, hπs, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      refine mul_ne_zero (fun h => hu' (RingHom.mem_ker.mpr h)) ?_
      have := (heu.map D.π).ne_zero
      rwa [_root_.map_natCast] at this
    · rw [hmk]
      have e2 : algebraMap D.M (RootAdjoinedRing e (1 : D.M)) u' * (∑ i ∈ Finset.range e, s ^ i) *
          (algebraMap D.M (RootAdjoinedRing e (1 : D.M)) c + (s - 1) * AdjoinRoot.mk _ ((p - Polynomial.C c) /ₘ (X - Polynomial.C 1))) =
          algebraMap D.M (RootAdjoinedRing e (1 : D.M)) (u' * c) * (∑ i ∈ Finset.range e, s ^ i) +
          algebraMap D.M (RootAdjoinedRing e (1 : D.M)) u' * ((∑ i ∈ Finset.range e, s ^ i) * (s - 1)) *
            AdjoinRoot.mk _ ((p - Polynomial.C c) /ₘ (X - Polynomial.C 1)) := by
        rw [RingHom.map_mul]; ring
      rw [e2, hU, mul_zero, zero_mul, add_zero]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hu'R)
  · intro q1 hq1 hq1R
    have hcq : D.Δ.ideal ≤ q1.comap (algebraMap D.M (RootAdjoinedRing e (1 : D.M))) := Ideal.map_le_iff_le_comap.mp hq1R
    have hinv := (AnyUniverse.invariantBaseChange.{v} D.Δ (algebraMap D.M (RootAdjoinedRing e (1 : D.M))) D1
      (q1.comap (algebraMap D.M (RootAdjoinedRing e (1 : D.M)))) q1 hdat hdat1 hc (Ideal.comap_isPrime _ q1) hcq hq1 rfl).2.1
    rw [hinv]
    exact hlt _ (Ideal.comap_isPrime _ q1) hcq

end Foliation.AllRanks.Global.Stages
