import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.TubeVariableUnits
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.UntiltNormAdicPower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.WittVectorResidue
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GradedPieceMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedUnitBallRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.CommonNonzeroTilt
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistLiftIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.TrivialSeminormOnPieces
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase weightIdeal)

universe u

namespace WittVectorResidue

theorem prod_zpow_mul_prod_pow_toNat_neg {L : Type u} [Field L] {n : ℕ} (v : Fin n → L) (hv : ∀ i, v i ≠ 0) (w : Fin n → ℤ) :
    (∏ i, v i ^ w i) * ∏ i, v i ^ (-w i).toNat = ∏ i, v i ^ (w i).toNat := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hv i)]
  congr 1
  have := Int.toNat_sub_toNat_neg (w i)
  omega

theorem zpow_mem_of_isUnit {k L : Type u} [CommRing k] [Field L] [Algebra k L] {R : Subalgebra k L} {x : L} (hx : IsUnitIn R x)
    (n : ℤ) : x ^ n ∈ R := by
  rcases n with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast]; exact R.pow_mem hx.1 n
  · rw [zpow_negSucc, ← inv_pow]; exact R.pow_mem hx.2.2 _

section
variable {S : Type*} [CommRing S] (ν : S → ℝ)

theorem apply_pow (hmul : ∀ x y, ν (x * y) = ν x * ν y) (hone : ν 1 = 1) (x : S) (n : ℕ) : ν (x ^ n) = ν x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, hone]
  | succ n ih => rw [pow_succ, hmul, ih, pow_succ]

theorem apply_le_max_of_apply_sub_le (hadd : ∀ x y, ν (x + y) ≤ max (ν x) (ν y)) (hneg : ∀ x, ν (-x) = ν x) {u v : S} {e : ℝ}
    (h : ν (u - v) ≤ e) : ν u ≤ max (ν v) e ∧ ν v ≤ max (ν u) e := by
  constructor
  · calc ν u = ν ((u - v) + v) := by rw [sub_add_cancel]
      _ ≤ max (ν (u - v)) (ν v) := hadd _ _
      _ ≤ max (ν v) e := by rw [max_comm]; exact max_le_max le_rfl h
  · calc ν v = ν (u + -(u - v)) := by congr 1; ring
      _ ≤ max (ν u) (ν (-(u - v))) := hadd _ _
      _ ≤ max (ν u) e := by rw [hneg]; exact max_le_max le_rfl h

theorem apply_prod (hmul : ∀ x y, ν (x * y) = ν x * ν y) (hone : ν 1 = 1) {ι : Type*} (s : Finset ι) (f : ι → S) :
    ν (∏ i ∈ s, f i) = ∏ i ∈ s, ν (f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.prod_empty, Finset.prod_empty, hone]
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha, hmul, ih]

theorem apply_prod_pow (hmul : ∀ x y, ν (x * y) = ν x * ν y) (hone : ν 1 = 1) {n : ℕ} (f : Fin n → S) (e : Fin n → ℕ) :
    ν (∏ i, f i ^ e i) = ∏ i, ν (f i) ^ e i := by
  rw [apply_prod ν hmul hone]
  exact Finset.prod_congr rfl fun i _ => apply_pow ν hmul hone _ _
end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {m : ℕ} {t : Fin m → Λ}

theorem seminorm_ne_zero_of_isUnit (Q : UntiltPoint Vp Λ K t) {x : K} (hx : IsUnitIn Q.R x) : Q.seminorm x ≠ 0 := by
  intro h0
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.seminorm_eq_untiltFieldNorm_eval Q hx.1] at h0
  obtain ⟨-, -, -, -, hN0, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp Q.ξ Q.dist
  have : Q.η ⟨x, hx.1⟩ = 0 := (hN0 _).1 (by exact_mod_cast h0)
  exact (Q.ker _).1 this hx

theorem seminorm_prod_pow (Q : UntiltPoint Vp Λ K t) {n : ℕ} (f : Fin n → K) (hf : ∀ i, f i ∈ Q.R) (e : Fin n → ℕ) :
    Q.seminorm (∏ i, f i ^ e i) = ∏ i, Q.seminorm (f i) ^ e i := by
  classical
  have key : ∀ s : Finset (Fin n), (∏ i ∈ s, f i ^ e i) ∈ Q.R ∧
      Q.seminorm (∏ i ∈ s, f i ^ e i) = ∏ i ∈ s, Q.seminorm (f i) ^ e i := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp only [Finset.prod_empty]; exact ⟨Q.R.one_mem, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.seminorm_one Q⟩
    · intro a s ha ih
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      refine ⟨Q.R.mul_mem (Q.R.pow_mem (hf a) _) ih.1, ?_⟩
      rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.seminorm_mul Q (Q.R.pow_mem (hf a) _) ih.1, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.seminorm_pow Q (hf a), ih.2]
  exact (key Finset.univ).2

theorem le_max_of_mul_le_max {x A B D Y : ℝ} (hY : 0 < Y) (hA : A ≤ D * Y) (h : x * Y ≤ max A (B * Y)) : x ≤ max D B := by
  rcases le_max_iff.1 h with h | h
  · exact le_max_of_le_left (le_of_mul_le_mul_right (h.trans hA) hY)
  · exact le_max_of_le_right (le_of_mul_le_mul_right h hY)
end

end WittVectorResidue

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K']
variable (p : ℕ) [Fact p.Prime] {m : ℕ} {t : Fin m → Λ}

theorem untiltNorm_reading_mod_adicIdeal_pow (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {j : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety (j + 1) K') (V : PointSpace Λ K')
    {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) : PointReadingBound p F₀ N X' V Vp := by
  intro R D Q J jβ τβ _hRV hQ hcQ hdist hJψ hlift hva hg w s a z mm M _hsw ha hs hM
  classical
  obtain ⟨v₀, hv₀, hFF⟩ := D.G.exists_isUnit_baseMap_eq_mul
  have hspan : Ideal.span {jβ (D.cB.C.definingEquation p)} = Ideal.span {J D.G.FFn} := by
    rw [← hJψ, RingHom.comp_apply, hFF, map_mul]
    exact Ideal.span_singleton_mul_left_unit (hv₀.map J) _
  have hun : untiltNorm Vp (jβ (D.cB.C.definingEquation p)) = untiltNorm Vp (J D.G.FFn) := LogCoordinateNorm.untiltNorm_eq_of_span_eq Vp hspan
  obtain ⟨-, hmul, hadd, -, -, hle1, -, -, -, hunit, -⟩ := ChartDistanceProperties.untiltNormIsValuation Vp _ hdist
  set ν : D.S₁ → ℝ := fun x => (untiltNorm Vp (J D.G.FFn) (J x) : ℝ) with hνdef
  have hνmul : ∀ x y, ν (x * y) = ν x * ν y := fun x y => by
    simp only [hνdef, map_mul, hmul, NNReal.coe_mul]
  have hνadd : ∀ x y, ν (x + y) ≤ max (ν x) (ν y) := fun x y => by
    simp only [hνdef, map_add]; exact_mod_cast hadd _ _
  have hν0 : ∀ x, 0 ≤ ν x := fun x => NNReal.coe_nonneg _
  have hνone : ν 1 = 1 := by simp only [hνdef, map_one]; exact_mod_cast hunit 1 isUnit_one
  have hνneg : ∀ x, ν (-x) = ν x := by
    intro x
    have e : ν (-1) * ν (-1) = 1 := by rw [← hνmul, neg_one_mul, neg_neg, hνone]
    have h1 : ν (-1) = 1 := (mul_self_eq_one_iff.1 e).resolve_right (by linarith [hν0 (-1)])
    rw [neg_eq_neg_one_mul, hνmul, h1, one_mul]
  obtain ⟨q, -, hRq⟩ := D.mem
  have hcA : ∀ x : D.c.A, (x : K') ∈ Q.R := fun x =>
    hcQ.1 (hRq.symm.le (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.le_localizationAt _ q x.2))
  have hvU : ∀ i, IsUnitIn Q.R (X'.v i) := fun i => WittVectorResidue.isUnit_var_of_mem_tube X' Q hQ i
  have hv0 : ∀ i, X'.v i ≠ 0 := fun i => (hvU i).2.1
  obtain ⟨f₀, hf₀⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GradedPieceMonomials.exists_eq_algebraMap_mul_prod_var_of_mem_piece X' ha
  have hf₀Q : algebraMap K K' f₀ ∈ Q.R := by
    have e : algebraMap K K' f₀ = ((a : D.c.A) : K') * ∏ i, X'.v i ^ (-w i) := by
      rw [hf₀, mul_assoc, ← Finset.prod_mul_distrib,
        Finset.prod_congr rfl (fun i _ => by rw [← zpow_add₀ (hv0 i), add_neg_cancel, zpow_zero]),
        Finset.prod_const_one, mul_one]
    rw [e]; exact Q.R.mul_mem (hcA _) (Q.R.prod_mem fun i _ => WittVectorResidue.zpow_mem_of_isUnit (hvU i) _)
  have hcB : ∀ x ∈ D.cB.A, algebraMap K K' x ∈ Q.R := fun x hx => (hlift.1 x hx).1
  obtain ⟨aB, bB, hbU, hab⟩ := WittVectorResidue.exists_eq_div_of_mem X' D.cB Q hQ hcB f₀ hf₀Q
  obtain ⟨a'', ha''⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {D.cB.C.definingEquation p}) (D.cB.fch.ι aB)
  obtain ⟨b'', hb''⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {D.cB.C.definingEquation p}) (D.cB.fch.ι bB)
  obtain ⟨ac, hac, hacι⟩ := D.hΦ aB a'' ha''
  obtain ⟨bc, hbc, hbcι⟩ := D.hΦ bB b'' hb''
  choose vc hvc hvcι using D.hv
  have hb0 : algebraMap K K' ((bB : D.cB.A) : K) ≠ 0 := hbU.2.1
  have hK : ((a : D.c.A) : K') * algebraMap K K' ((bB : D.cB.A) : K) * ∏ i, X'.v i ^ (-w i).toNat =
      algebraMap K K' ((aB : D.cB.A) : K) * ∏ i, X'.v i ^ (w i).toNat := by
    calc _ = algebraMap K K' ((aB : D.cB.A) : K) / algebraMap K K' ((bB : D.cB.A) : K) *
          algebraMap K K' ((bB : D.cB.A) : K) * ((∏ i, X'.v i ^ w i) * ∏ i, X'.v i ^ (-w i).toNat) := by
            rw [hf₀, hab, map_div₀]; ring
      _ = _ := by rw [div_mul_cancel₀ _ hb0, WittVectorResidue.prod_zpow_mul_prod_pow_toNat_neg X'.v hv0 w]
  have hA : a * bc * ∏ i, vc i ^ (-w i).toNat = ac * ∏ i, vc i ^ (w i).toNat := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, hac, hbc, hvc]
    exact hK
  have hx : s * D.B.L.Φ b'' * ∏ i, D.B.v i ^ (-w i).toNat - D.B.L.Φ a'' * ∏ i, D.B.v i ^ (w i).toNat ∈
      Ideal.span {D.c.C.definingEquation p} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have h1 : Ideal.Quotient.mk (Ideal.span {D.c.C.definingEquation p}) (s * D.B.L.Φ b'' * ∏ i, D.B.v i ^ (-w i).toNat) =
        D.c.fch.ι (a * bc * ∏ i, vc i ^ (-w i).toNat) := by
      simp only [map_mul, map_prod, map_pow, hs, hbcι, hvcι]
    have h2 : Ideal.Quotient.mk (Ideal.span {D.c.C.definingEquation p}) (D.B.L.Φ a'' * ∏ i, D.B.v i ^ (w i).toNat) =
        D.c.fch.ι (ac * ∏ i, vc i ^ (w i).toNat) := by
      simp only [map_mul, map_prod, map_pow, hacι, hvcι]
    rw [map_sub, h1, h2, hA, sub_self]
  obtain ⟨cx, hcx⟩ := Ideal.mem_span_singleton'.1 hx
  have htx : D.G.tS (s * D.B.L.Φ b'' * ∏ i, D.B.v i ^ (-w i).toNat) =
      D.G.tS (D.B.L.Φ a'' * ∏ i, D.B.v i ^ (w i).toNat) := by
    have := congrArg D.G.tS hcx
    rw [map_mul, D.G.lift_equation, mul_zero, map_sub] at this
    exact sub_eq_zero.1 this.symm
  set Y : D.S₁ := D.G.ψ b'' * ∏ i, D.G.ι₁ (D.B.v i) ^ (-w i).toNat with hYdef
  set X : D.S₁ := D.G.ψ a'' * ∏ i, D.G.ι₁ (D.B.v i) ^ (w i).toNat with hXdef
  have hrel : D.G.tS s * D.G.φ (Ideal.Quotient.mk (Ideal.span {D.G.FFn}) Y) =
      D.G.φ (Ideal.Quotient.mk (Ideal.span {D.G.FFn}) X) := by
    simp only [hYdef, hXdef, map_mul, map_prod, map_pow] at htx ⊢
    simp only [D.G.htΦ, D.G.htv] at htx
    linear_combination htx
  have hνψ : ∀ (sB : D.cB.S) (x : D.cB.A), Ideal.Quotient.mk _ sB = D.cB.fch.ι x →
      ν (D.G.ψ sB) = Q.seminorm (algebraMap K K' ((x : D.cB.A) : K)) := by
    intro sB x hxs
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.seminorm_algebraMap_eq_untiltNorm_of_isChartLift hlift x sB hxs, hun]
    show (untiltNorm Vp (J D.G.FFn) (J (D.G.ψ sB)) : ℝ) = _
    rw [← RingHom.comp_apply J D.G.ψ, hJψ]
  have hνv : ∀ i, ν (D.G.ι₁ (D.B.v i)) = Q.seminorm (X'.v i) := hva
  have hνY : ν Y = Q.seminorm (algebraMap K K' ((bB : D.cB.A) : K)) * ∏ i, Q.seminorm (X'.v i) ^ (-w i).toNat := by
    rw [hYdef, hνmul, WittVectorResidue.apply_prod_pow ν hνmul hνone, hνψ b'' bB hb'']
    simp only [hνv]
  have hνX : ν X = Q.seminorm (algebraMap K K' ((aB : D.cB.A) : K)) * ∏ i, Q.seminorm (X'.v i) ^ (w i).toNat := by
    rw [hXdef, hνmul, WittVectorResidue.apply_prod_pow ν hνmul hνone, hνψ a'' aB ha'']
    simp only [hνv]
  have hQa : ν X = Q.seminorm ((a : D.c.A) : K') * ν Y := by
    have e := congrArg Q.seminorm hK
    have hbQ : algebraMap K K' ((bB : D.cB.A) : K) ∈ Q.R := hcB _ bB.2
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.seminorm_mul Q (Q.R.mul_mem (hcA a) hbQ) (Q.R.prod_mem fun i _ => Q.R.pow_mem (hvU i).1 _),
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.seminorm_mul Q (hcA a) hbQ, WittVectorResidue.seminorm_prod_pow Q _ (fun i => (hvU i).1),
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.seminorm_mul Q (hcB _ aB.2) (Q.R.prod_mem fun i _ => Q.R.pow_mem (hvU i).1 _),
      WittVectorResidue.seminorm_prod_pow Q _ (fun i => (hvU i).1)] at e
    rw [hνX, hνY, ← e]; ring
  have hYpos : 0 < ν Y := by
    rw [hνY]
    refine mul_pos (lt_of_le_of_ne (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.seminorm_nonneg Q) (WittVectorResidue.seminorm_ne_zero_of_isUnit Q hbU).symm)
      (Finset.prod_pos fun i _ => pow_pos (lt_of_le_of_ne (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.seminorm_nonneg Q)
        (WittVectorResidue.seminorm_ne_zero_of_isUnit Q (hvU i)).symm) _)
  have hνg : ν D.G.g = 1 := by simp only [hνdef]; exact_mod_cast hg
  have hνgp : ∀ k : ℕ, ν (D.G.g ^ k) = 1 := fun k => by rw [WittVectorResidue.apply_pow ν hνmul hνone, hνg, one_pow]
  have hν1 : ∀ x, ν x ≤ 1 := fun x => by simp only [hνdef]; exact_mod_cast hle1 _
  have haR : ((a : D.c.A) : K') ∈ R := hRq.symm.le (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.le_localizationAt _ q a.2)
  have hQa1 : Q.seminorm ((a : D.c.A) : K') ≤ 1 := (hcQ.2 _ haR).1
  set c := ν (D.G.ι₁ D.c.C.monomial) with hcdef
  have hc0 : 0 ≤ c := hν0 _
  have hc1' : c ≤ 1 := hν1 _
  show Q.seminorm ((a : D.c.A) : K') ≤ max (ν z) (c ^ M) ∧ ν z ≤ max (Q.seminorm ((a : D.c.A) : K')) (c ^ M)
  rcases hc1'.lt_or_eq with hc1 | hc1
  swap
  · rw [hc1, one_pow]
    exact ⟨le_max_of_le_right hQa1, le_max_of_le_right (hν1 z)⟩
  obtain ⟨M', hMM', hM'⟩ : ∃ M', M ≤ M' ∧ c ^ M' ≤ c ^ M * ν Y := by
    by_cases hpos : 0 < c ^ M * ν Y
    · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos hc1
      refine ⟨n + M, by omega, ?_⟩
      rw [pow_add]
      exact (mul_le_of_le_one_right (pow_nonneg hc0 _) (pow_le_one₀ hc0 hc1.le)).trans hn.le
    · refine ⟨M, le_rfl, ?_⟩
      have h0 : c ^ M * ν Y = 0 := le_antisymm (not_lt.1 hpos) (mul_nonneg (pow_nonneg hc0 _) hYpos.le)
      have h0' : c ^ M = 0 := (mul_eq_zero.1 h0).resolve_right hYpos.ne'
      rw [h0', zero_mul]
  obtain ⟨r₀, k, hrk⟩ := D.G.loc.surj M' (D.G.tS s)
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r₀
  have h1 : D.G.φ (Ideal.Quotient.mk (Ideal.span {D.G.FFn}) (r * Y - X * D.G.g ^ k)) ∈
      (adicIdeal p D.G.toNaturalPolydiscAlgebra).map D.G.φ ^ M' := by
    have e : D.G.φ (Ideal.Quotient.mk (Ideal.span {D.G.FFn}) (r * Y - X * D.G.g ^ k)) =
        -((D.G.tS s * D.G.φ (Ideal.Quotient.mk (Ideal.span {D.G.FFn}) D.G.g) ^ k -
          D.G.φ (Ideal.Quotient.mk (Ideal.span {D.G.FFn}) r)) * D.G.φ (Ideal.Quotient.mk (Ideal.span {D.G.FFn}) Y)) := by
      simp only [map_sub, map_mul, map_pow]
      rw [← hrel]; ring
    rw [e]; exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ hrk)
  have h2 : D.G.φ (Ideal.Quotient.mk (Ideal.span {D.G.FFn}) (z * D.G.g ^ k - r * D.G.g ^ mm)) ∈
      (adicIdeal p D.G.toNaturalPolydiscAlgebra).map D.G.φ ^ M := by
    have e : D.G.φ (Ideal.Quotient.mk (Ideal.span {D.G.FFn}) (z * D.G.g ^ k - r * D.G.g ^ mm)) =
        (D.G.tS s * D.G.φ (Ideal.Quotient.mk (Ideal.span {D.G.FFn}) D.G.g) ^ k -
          D.G.φ (Ideal.Quotient.mk (Ideal.span {D.G.FFn}) r)) *
            D.G.φ (Ideal.Quotient.mk (Ideal.span {D.G.FFn}) D.G.g) ^ mm -
        (D.G.tS s * D.G.φ (Ideal.Quotient.mk (Ideal.span {D.G.FFn}) D.G.g) ^ mm -
          D.G.φ (Ideal.Quotient.mk (Ideal.span {D.G.FFn}) z)) *
            D.G.φ (Ideal.Quotient.mk (Ideal.span {D.G.FFn}) D.G.g) ^ k := by
      simp only [map_sub, map_mul, map_pow]; ring
    rw [e]
    exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right hMM' hrk)) (Ideal.mul_mem_right _ _ hM)
  have hr1 : ν (r * Y - X * D.G.g ^ k) ≤ c ^ M' := WittVectorResidue.untiltNorm_le_pow_of_mem_adicIdeal_pow Vp D.G J hdist hg M' _ h1
  have hr2 : ν (z * D.G.g ^ k - r * D.G.g ^ mm) ≤ c ^ M := WittVectorResidue.untiltNorm_le_pow_of_mem_adicIdeal_pow Vp D.G J hdist hg M _ h2
  obtain ⟨hzr, hrz⟩ := WittVectorResidue.apply_le_max_of_apply_sub_le ν hνadd hνneg hr2
  rw [hνmul z, hνmul r, hνgp k, hνgp mm, mul_one, mul_one] at hzr hrz
  obtain ⟨hrY, hXr⟩ := WittVectorResidue.apply_le_max_of_apply_sub_le ν hνadd hνneg hr1
  rw [hνmul r Y, hνmul X, hνgp k, mul_one, hQa] at hrY hXr
  have hra : ν r ≤ max (c ^ M) (Q.seminorm ((a : D.c.A) : K')) :=
    WittVectorResidue.le_max_of_mul_le_max hYpos hM' (by rw [max_comm]; exact hrY)
  have har : Q.seminorm ((a : D.c.A) : K') ≤ max (c ^ M) (ν r) :=
    WittVectorResidue.le_max_of_mul_le_max hYpos hM' (by rw [max_comm]; exact hXr)
  constructor
  · calc Q.seminorm ((a : D.c.A) : K') ≤ max (c ^ M) (ν r) := har
      _ ≤ max (c ^ M) (max (ν z) (c ^ M)) := max_le_max le_rfl hrz
      _ = max (ν z) (c ^ M) := by rw [max_comm (ν z), ← max_assoc, max_self, max_comm]
  · calc ν z ≤ max (ν r) (c ^ M) := hzr
      _ ≤ max (max (c ^ M) (Q.seminorm ((a : D.c.A) : K'))) (c ^ M) := max_le_max hra le_rfl
      _ = max (Q.seminorm ((a : D.c.A) : K')) (c ^ M) := by rw [max_comm (c ^ M), max_assoc, max_self]

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators
