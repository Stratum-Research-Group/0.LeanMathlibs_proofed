import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltPointLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftExistenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.NaturalLifts
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.NaturalLiftsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdicCompleteSpanTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdicFormallyEtaleLiftSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrinciple
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormalForm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WittVectorAdicComplete
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartPoints.NaturalChartPoints
section

section

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartPoints.isUnit_of_isUnit_mk (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ϖ : O} (hϖ : V.v ϖ < 1) (x : WittVector p O)
    (h : IsUnit (Ideal.Quotient.mk (Ideal.span {ϖ}) (WittVector.constantCoeff x))) : IsUnit x := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (h.unit⁻¹ : (O ⧸ Ideal.span {ϖ})ˣ).val
  have h1 : Ideal.Quotient.mk (Ideal.span {ϖ}) (WittVector.constantCoeff x * y) = Ideal.Quotient.mk _ 1 := by
    rw [map_mul, hy, map_one]; exact h.mul_val_inv
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 h1)
  have hv : V.v (WittVector.constantCoeff x * y) = 1 := by
    have e : WittVector.constantCoeff x * y = 1 + z * ϖ := by rw [hz]; ring
    have hlt : V.v (z * ϖ) < V.v 1 := by
      rw [map_one, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (V.le_one z)) hϖ
    rw [e, add_comm, Valuation.map_add_eq_of_lt_right _ hlt, map_one]
  have hx1 : V.v (WittVector.constantCoeff x) = 1 := by
    rw [map_mul] at hv
    apply le_antisymm (V.le_one _)
    calc (1 : ℝ≥0) = V.v (WittVector.constantCoeff x) * V.v y := hv.symm
      _ ≤ V.v (WittVector.constantCoeff x) * 1 := by gcongr; exact V.le_one y
      _ = V.v (WittVector.constantCoeff x) := mul_one _
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormalForm.isUnit_iff_isUnit_coeff_zero]
  rw [WittVector.constantCoeff_apply] at hx1
  exact isUnit_of_dvd_one (V.dvd_of_le 1 _ (by rw [hx1, map_one]))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartPoints.untiltNorm_eq_zero_of_mem (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ x : WittVector p O} (h : x ∈ Ideal.span {ξ}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x = 0 := by
  apply le_antisymm _ zero_le
  refine csInf_le (OrderBot.bddBelow _) ⟨0, ?_, map_zero _⟩
  show x ∈ Ideal.span ({WittVector.teichmuller p 0, ξ} : Set (WittVector p O))
  exact Ideal.span_mono (by simp) h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartPoints.valuation_constantCoeff_lt_one (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ x : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (h : x ∈ Ideal.span {ξ}) :
    V.v (WittVector.constantCoeff x) < 1 := by
  obtain ⟨a, w, ha, -, rfl⟩ := hξ
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 h
  have hp : WittVector.constantCoeff (p : WittVector p O) = 0 := by
    rw [map_natCast]; exact CharP.cast_eq_zero O p
  have e : WittVector.constantCoeff (c * (WittVector.teichmuller p a + (p : WittVector p O) * w)) =
      WittVector.constantCoeff c * a := by
    rw [map_mul, map_add, map_mul WittVector.constantCoeff (p : WittVector p O) w, hp, zero_mul, add_zero,
      WittVector.constantCoeff_apply (WittVector.teichmuller p a), WittVector.teichmuller_coeff_zero]
  rw [e, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (V.le_one _)) ha

end

open NNReal

universe u w w'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.points_of_natural_of_base_invariant {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n nB l r' : ℕ) (S : Type w) [CommRing S] (SB : Type w') [CommRing SB] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.PointsOfNaturalOfBaseInvariant V n nB l r' S SB := by
  intro hAC C CB B N S₁ _ G τL hN hTau hFix hPts _ j τ₀ ξ ξe β ρ ρB hj hAdm _ hβ hRed hOm jβ hjβ _
  have hvW : V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C ξ) = V.v (∏ i, τ₀ i ^ C.α i) := by
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial, map_prod, map_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ C.xs
    · rw [hAdm i hi]
    · rw [C.α_zero i hi, pow_zero, pow_zero]
  have hW1 : V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C ξ) < 1 := hvW ▸ hj.2.2
  let θb : WittVector p O →+* O ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C ξ)} := (Ideal.Quotient.mk _).comp WittVector.constantCoeff
  have hθb : ∀ x, θb x = Ideal.Quotient.mk _ (WittVector.constantCoeff x) := fun _ => rfl
  have hθx : θb (j (∏ i, C.coord i ^ C.α i)) = 0 := by
    obtain ⟨W, hW⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.exists_units_map_prod_coord_pow_eq V C 1 j τ₀ hj
    have e1 : (∏ i, C.coord i ^ (1 * C.α i)) = ∏ i, C.coord i ^ C.α i := by simp
    rw [e1, pow_one] at hW
    rw [hW, map_mul, hθb (WittVector.teichmuller p _), WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero, Ideal.Quotient.eq_zero_iff_mem.2, zero_mul]
    exact Ideal.mem_span_singleton.2 (V.dvd_of_le _ _ (le_of_eq hvW.symm))
  have hθT : θb (j (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.baseMonomialPow p B N)) = 0 := by
    have e1 : (∏ i, CB.coord i ^ (N * CB.α i)) = (∏ i, CB.coord i ^ CB.α i) ^ N := by
      rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun i _ => ?_; rw [← pow_mul, mul_comm]
    show θb (j (B.L.Φ _)) = 0
    rw [e1, map_pow, B.L.hπ, map_pow, map_mul, map_pow, map_mul, hθx, zero_mul, zero_pow (by omega)]
  have hS1 : ∀ x : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C, algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p C r') x =
      algebraMap _ _ (MvPolynomial.C x : MvPolynomial (Fin n ⊕ Fin r') (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C)) := fun x => by
    rw [IsScalarTower.algebraMap_apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C) (MvPolynomial (Fin n ⊕ Fin r') (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p C r')]; rfl
  let f₁ : MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C) →+* Localization.Away τL.h :=
    (algebraMap (MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p C r')) (Localization.Away τL.h)).comp
      (MvPolynomial.map (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p C r')))
  have hf₁ : IsUnit (f₁ G.h₀) := by
    exact IsLocalization.map_units (Localization.Away τL.h)
      (⟨MvPolynomial.map _ G.h₀, by rw [← hTau.1]; exact Submonoid.mem_powers _⟩ : Submonoid.powers τL.h)
  let κ : Localization.Away G.h₀ →+* Localization.Away τL.h := IsLocalization.Away.lift G.h₀ hf₁
  have hκ : ∀ z, κ (algebraMap _ _ z) = f₁ z := fun z => IsLocalization.Away.lift_eq G.h₀ hf₁ z
  have hTS := hTau.2 (Localization.Away τL.h) (RingHom.id _) κ (fun z => (hκ z).symm)
  let q : S₁ →+* Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) G.g) :=
    (algebraMap (S₁ ⧸ Ideal.span {G.FFn}) _).comp (Ideal.Quotient.mk (Ideal.span {G.FFn}))
  let μ : Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) G.g) →+* Localization.Away G.h₀ :=
    G.modπ.toRingHom.comp (Ideal.Quotient.mk _)
  let χ' := (ρB.comp κ).comp μ
  have hχ'def : ∀ x, χ' x = ρB (κ (G.modπ (Ideal.Quotient.mk _ x))) := fun _ => rfl
  have hqdef : ∀ z, q z = algebraMap (S₁ ⧸ Ideal.span {G.FFn}) _ (Ideal.Quotient.mk (Ideal.span {G.FFn}) z) :=
    fun _ => rfl
  have hf₁def : ∀ z, f₁ z = algebraMap (MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p C r')) (Localization.Away τL.h)
      (MvPolynomial.map (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p C r')) z) := fun _ => rfl
  have hχι : ∀ s, χ' (q (G.ι₁ s)) = θb (j s) := by
    intro s
    rw [hχ'def, hqdef, G.hmod_s, hκ, hf₁def, MvPolynomial.map_C, hOm.1, hS1, hRed.1, hθb]
  have hχb : ∀ i, χ' (q (G.bv i)) = Ideal.Quotient.mk _ (β i) := by
    intro i
    rw [hχ'def, hqdef, G.hmod_b, hκ, hf₁def, MvPolynomial.map_X, hOm.2]
  obtain ⟨J, hJι, hJb, hJd, hJψ⟩ := hPts hAC hN j τ₀ β hj (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V n S C j τ₀ hj) hβ
  have hJι' : ∀ s, J (G.ι₁ s) = j s := fun s => RingHom.congr_fun hJι s
  have hagree : ∀ z, θb (J z) = χ' (q z) := by
    intro z
    have hpoly : (θb.comp J).comp (MvPolynomial.eval₂Hom G.ι₁ G.bv) =
        (χ'.comp q).comp (MvPolynomial.eval₂Hom G.ι₁ G.bv) := by
      apply MvPolynomial.ringHom_ext
      · intro s
        simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
        rw [hJι', hχι]
      · intro i
        simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
        rw [hJb, hχb, hθb, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
    obtain ⟨y, hy⟩ := G.c3 z
    have hker : Ideal.span (Set.range fun i => G.ι₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.baseMonomialPow p B N) * G.bv i) ≤
        RingHom.ker (θb.comp J) ⊓ RingHom.ker (χ'.comp q) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨?_, ?_⟩
      · show θb (J (_ * _)) = 0
        rw [map_mul, hJι', map_mul, hθT, zero_mul]
      · show χ' (q (_ * _)) = 0
        rw [map_mul, map_mul, hχι, hθT, zero_mul]
    have h1 := (Ideal.mem_inf.1 (hker hy)).1
    have h2 := (Ideal.mem_inf.1 (hker hy)).2
    rw [RingHom.mem_ker] at h1 h2
    have e := RingHom.congr_fun hpoly y
    simp only [RingHom.comp_apply, map_sub] at h1 h2 e
    linear_combination h1 - h2 + e
  have hJg : IsUnit (J G.g) := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartPoints.isUnit_of_isUnit_mk V hW1
    rw [← hθb, hagree, hqdef]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) G.g))
      (Ideal.Quotient.mk (Ideal.span {G.FFn}) G.g)).map χ'
  set ξ'' := J G.FFn with hξ''
  let η₁ : S₁ ⧸ Ideal.span {G.FFn} →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ'' :=
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp J) (fun a ha => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [RingHom.comp_apply, map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  have hη₁u : IsUnit (η₁ (Ideal.Quotient.mk _ G.g)) := hJg.map (Ideal.Quotient.mk (Ideal.span {ξ''}))
  let η' := IsLocalization.Away.lift (R := S₁ ⧸ Ideal.span {G.FFn})
    (S := Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) G.g)) (g := η₁)
    (Ideal.Quotient.mk (Ideal.span {G.FFn}) G.g) hη₁u
  have hη' : ∀ z, η' (q z) = Ideal.Quotient.mk _ (J z) := fun z => by
    rw [hqdef, IsLocalization.Away.lift_eq]; rfl
  have hθξ : θb ξ'' = 0 := by
    rw [hξ'', hagree, hqdef, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero, map_zero]
  let θb' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ'' →+* O ⧸ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C ξ} := Ideal.Quotient.lift _ θb (fun a ha => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [map_mul, hθξ, mul_zero])
  have hθb' : ∀ x, θb' (Ideal.Quotient.mk _ x) = θb x := fun _ => rfl
  have hχ'η : χ' = θb'.comp η' := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (Ideal.Quotient.mk (Ideal.span {G.FFn}) G.g))
    apply Ideal.Quotient.ringHom_ext
    refine RingHom.ext fun z => ?_
    have e1 : χ' (q z) = θb' (η' (q z)) := by rw [hη', hθb', hagree]
    exact e1
  have hU : ∀ i, ∃ U : WittVector p O, Ideal.Quotient.mk (Ideal.span {ξ''}) U = η' (G.u i) :=
    fun i => Ideal.Quotient.mk_surjective _
  choose U hUe using hU
  have hUθ : ∀ i, χ' (G.u i) = θb (U i) := fun i => by
    rw [hχ'η, RingHom.comp_apply, ← hUe, hθb']
  have hUunit : ∀ i ∈ C.xs, IsUnit (U i) := fun i hi => by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartPoints.isUnit_of_isUnit_mk V hW1
    rw [← hθb, ← hUθ]
    exact ((G.hu i hi).1).map χ'
  let η := η'.comp G.tS
  have hηdef : ∀ s, η s = η' (G.tS s) := fun _ => rfl
  have hηt : ∀ i ∈ C.xs, η (C.coord i) = Ideal.Quotient.mk _ (j (C.coord i) * U i) := fun i hi => by
    rw [hηdef, (G.hu i hi).2, map_mul, ← hqdef, hη', hJι', ← hUe, map_mul]
  obtain ⟨a, w, ha, -, hξeq⟩ := id hJd
  have hhalf : (0 : ℝ≥0) < max (V.v a) (1 / 2) := lt_max_of_lt_right (by norm_num)
  obtain ⟨ϖ', hϖ'⟩ := V.exists_val (max (V.v a) (1 / 2)) hhalf (max_le (V.le_one a) (by norm_num))
  have hϖ'0 : ϖ' ≠ 0 := by
    rintro rfl
    rw [map_zero] at hϖ'
    exact absurd hϖ'.symm (ne_of_gt hhalf)
  have hϖ'1 : V.v ϖ' < 1 := by rw [hϖ']; exact max_lt ha (by norm_num)
  obtain ⟨c', hc'⟩ := V.dvd_of_le a ϖ' (by rw [hϖ']; exact le_max_left _ _)
  have hξJ : ξ'' ∈ Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ'} : Set (WittVector p O)) := by
    rw [hξeq, hc', map_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  have hτ : ∀ i, ∃ x : WittVector p O, Ideal.Quotient.mk (Ideal.span {ξ''}) x = η (C.coord i) ∧
      (i ∈ C.xs → x = j (C.coord i) * U i) := by
    intro i
    by_cases hi : i ∈ C.xs
    · exact ⟨_, (hηt i hi).symm, fun _ => rfl⟩
    · obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (η (C.coord i))
      exact ⟨x, hx, fun h => absurd h hi⟩
  choose X hXη hXt using hτ
  let _ := C.τ.toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) S := C.etale
  let φ : MvPolynomial (Fin n) ℤ →+* WittVector p O := MvPolynomial.eval₂Hom (Int.castRingHom _) X
  have hφX : ∀ i, φ (MvPolynomial.X i) = X i := fun i => MvPolynomial.eval₂Hom_X' _ _ _
  have hηφ : ∀ q', η (algebraMap (MvPolynomial (Fin n) ℤ) S q') = Ideal.Quotient.mk _ (φ q') := by
    intro q'
    have : η.comp C.τ = (Ideal.Quotient.mk (Ideal.span {ξ''})).comp φ := by
      apply MvPolynomial.ringHom_ext
      · intro r
        exact RingHom.congr_fun (RingHom.ext_int ((η.comp C.τ).comp MvPolynomial.C)
          (((Ideal.Quotient.mk _).comp φ).comp MvPolynomial.C)) r
      · intro i
        change η (C.coord i) = Ideal.Quotient.mk _ (φ (MvPolynomial.X i))
        rw [hφX, hXη]
    exact RingHom.congr_fun this q'
  obtain ⟨jQ, hjQφ, hjQη⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FormallyEtaleAdicLift.exists_lift_of_formallyEtale_of_isAdicComplete _
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FormallyEtaleAdicLift.isAdicComplete_span_p_teichmuller V (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.wittIsAdicComplete V) ϖ' hϖ'0 hϖ'1) ξ'' hξJ φ η hηφ
  have hjQt : ∀ i, jQ (C.coord i) = X i := fun i => by rw [← hφX]; exact hjQφ _
  have hLQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C jQ τ₀ := by
    refine ⟨fun i hi => ?_, hj.2⟩
    obtain ⟨w₀, hw₀, he⟩ := hj.1 i hi
    exact ⟨w₀ * U i, hw₀.mul (hUunit i hi), by rw [hjQt, hXt i hi, he, mul_assoc]⟩
  have hUN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have hJ1 : ∀ sB, jQ (B.L.Φ sB) - J (G.ψ sB) ∈ Ideal.span {ξ''} := fun sB => by
    rw [← Ideal.Quotient.eq, hjQη, hηdef, G.htΦ, ← hqdef, hη']
  have hEU := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartMapEqOfCoordsEq V nB SB CB ξ'' ((Ideal.Quotient.mk _).comp jβ)
    ((Ideal.Quotient.mk _).comp (J.comp G.ψ)) hJd
    (fun i => by
      change Ideal.Quotient.mk _ (jβ (CB.coord i)) = Ideal.Quotient.mk _ ((J.comp G.ψ) (CB.coord i))
      rw [hjβ.2 i, hJψ.2 i])
    (fun s => by
      rw [RingHom.comp_apply, RingHom.comp_apply, ← map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormKernel.untiltRingNorm_mk V hUN hJd]
      apply _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormKernel.untiltNorm_lt_one_of_v_coeff_zero_lt_one V hUN hJd
      rw [← WittVector.constantCoeff_apply]
      have e : jβ s - (J.comp G.ψ) s = (jβ s - (j.comp B.L.Φ) s) - ((J.comp G.ψ) s - (j.comp B.L.Φ) s) := by ring
      rw [e, map_sub]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hjβ.1 s) (hJψ.1 s)))
  have hJ2 : ∀ sB, jβ sB - J (G.ψ sB) ∈ Ideal.span {ξ''} := fun sB =>
    Ideal.Quotient.eq.1 (RingHom.congr_fun hEU sB)
  have hJ3 : ∀ a, jQ (B.v a) - j (B.v a) ∈ Ideal.span {ξ''} := fun a => by
    rw [← Ideal.Quotient.eq, hjQη, hηdef, G.htv, ← hqdef, hη', hJι']
  have hFFQ : jQ (C.equation p) ∈ Ideal.span {ξ''} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hjQη, hηdef, G.liftHom_equation, map_zero]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hFFQ
  have hcu := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isUnitOfDistinguishedDvd V ξ'' (jQ (C.equation p)) c hJd (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V n S C jQ τ₀ hLQ) (by rw [← hc, mul_comm])
  have hΦFF : (jQ.comp B.L.Φ) (CB.equation p) = ξ'' * (c * jQ B.L.v) := by
    rw [RingHom.comp_apply, B.L.map_relation, map_mul, ← hc]; ring
  have hsub : ∀ x, x ∈ Ideal.span {ξ''} → x ∈ Ideal.span {(jQ.comp B.L.Φ) (CB.equation p)} := fun x hx => by
    rw [hΦFF, Ideal.span_singleton_mul_right_unit (hcu.mul (B.L.v_unit.map jQ))]; exact hx
  refine ⟨jQ, τ₀, hLQ, ⟨fun sB => ?_, ?_, fun a => ?_⟩, hAdm, fun s => ?_, fun i hi => ?_, fun e => ?_⟩
  · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartPoints.valuation_constantCoeff_lt_one V hJd
    have h := Ideal.sub_mem _ (hJ1 sB) (hJ2 sB)
    rw [show jQ (B.L.Φ sB) - J (G.ψ sB) - (jβ sB - J (G.ψ sB)) = (jQ.comp B.L.Φ) sB - jβ sB by
      rw [RingHom.comp_apply]; ring] at h
    exact h
  · refine Finset.sup_le fun i _ => ?_
    have hm : (jQ.comp B.L.Φ) (CB.coord i) - jβ (CB.coord i) ∈ Ideal.span {ξ''} := by
      have h := Ideal.sub_mem _ (hJ1 (CB.coord i)) (hJ2 (CB.coord i))
      rw [show jQ (B.L.Φ (CB.coord i)) - J (G.ψ (CB.coord i)) - (jβ (CB.coord i) - J (G.ψ (CB.coord i))) =
        (jQ.comp B.L.Φ) (CB.coord i) - jβ (CB.coord i) by rw [RingHom.comp_apply]; ring] at h
      exact h
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartPoints.untiltNorm_eq_zero_of_mem V (hsub _ hm), zero_div]
    exact zero_le
  · show _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V _ (jQ (B.v a) - j (B.v a)) ≤ _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartPoints.untiltNorm_eq_zero_of_mem V (hsub _ (hJ3 a))]
    exact zero_le
  · have e := hTS.1 s
    rw [RingHom.id_apply] at e
    rw [RingHom.comp_apply]
    change ρB (τL.tau (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ofChartRing C s)) = _
    rw [e, ← hχ'def, hχ'η, RingHom.comp_apply, ← hηdef, ← hjQη, hθb', hθb]
  · obtain ⟨l₀, hl₀, hρl₀⟩ := hRed.2.1 i hi
    have e := hTS.2 i hi
    rw [RingHom.id_apply, RingHom.id_apply] at e
    have e2 := congrArg ρB e
    rw [map_mul, ← hχ'def, hUθ, hθb] at e2
    have e3 : ρB (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.toBasicOpen τL (algebraMap _ _ (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin r') (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C)))) =
        ρ (algebraMap _ _ (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin r') (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C))) := hOm.1 _
    rw [e3, hρl₀] at e2
    have htu : IsUnit (WittVector.constantCoeff (U i)) := (hUunit i hi).map _
    obtain ⟨t, ht⟩ := htu.exists_right_inv
    refine ⟨l₀ * t, ?_, ?_⟩
    · rw [hjQt, hXt i hi, map_mul]
      calc l₀ * t * (WittVector.constantCoeff (j (C.coord i)) * WittVector.constantCoeff (U i))
          = l₀ * WittVector.constantCoeff (j (C.coord i)) * (WittVector.constantCoeff (U i) * t) := by ring
        _ = ξ i := by rw [ht, mul_one, hl₀]
    · have hm : Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C ξ}) (WittVector.constantCoeff (U i)) *
          Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C ξ}) t = 1 := by rw [← map_mul, ht, map_one]
      rw [RingHom.comp_apply]
      calc _ = _ * 1 := (mul_one _).symm
        _ = _ * ((Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C ξ})) (WittVector.constantCoeff (U i)) *
            (Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C ξ})) t) := congrArg _ hm.symm
        _ = _ := (mul_assoc _ _ _).symm
        _ = (Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C ξ})) l₀ * (Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.logMonomial C ξ})) t :=
            congrArg (· * _) e2
        _ = _ := (map_mul _ _ _).symm
  · rw [RingHom.comp_apply, hFix.2.1 e]
    exact (hOm.1 _).trans (hRed.2.2 e)

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartPoints.NaturalChartPoints
