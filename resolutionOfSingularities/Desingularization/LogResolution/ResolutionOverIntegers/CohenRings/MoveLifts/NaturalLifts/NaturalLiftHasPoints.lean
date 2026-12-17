import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.NaturalLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MoveLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.WittChartLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FormalExpansionMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.NearnessViaTeichmullerSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.PAdicPBasisLifting
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdicCompleteSpanTeichmuller
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Frobenius
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.TeichmullerExpansion

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem exists_eq_teichmuller_add_mul_p (u : WittVector p O) :
    ∃ (u₀ : O) (z : WittVector p O), u = WittVector.teichmuller p u₀ + z * (p : WittVector p O) := by
  obtain ⟨z, hz⟩ := (WittVector.frobenius_bijective p O).2 (WittVector.mk p fun n => u.coeff (n + 1))
  refine ⟨u.coeff 0, z, ?_⟩
  conv_lhs => rw [Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.WittVectorTeichmullerExpansion.eq_teichmuller_add_verschiebung u]
  rw [← hz, WittVector.verschiebung_frobenius]

theorem isDistinguished_mul_of_isUnit (V : PerfectCompleteValuation p O) {u ξ : WittVector p O} (hu : IsUnit u) (hξ : IsDistinguished V ξ) :
    IsDistinguished V (u * ξ) := by
  obtain ⟨a, w, ha, hw, rfl⟩ := hξ
  obtain ⟨u₀, z, hu'⟩ := exists_eq_teichmuller_add_mul_p u
  have huw := hu.mul hw
  have hunit : IsUnit (z * WittVector.teichmuller p a + u * w) := by
    have e : z * WittVector.teichmuller p a + u * w =
        (u * w) * (1 + WittVector.teichmuller p a * (z * (huw.unit⁻¹ : (WittVector p O)ˣ))) := by
      have h1 : (u * w) * ((huw.unit⁻¹ : (WittVector p O)ˣ) : WittVector p O) = 1 := huw.mul_val_inv
      linear_combination (-(WittVector.teichmuller p a * z)) * h1
    rw [e]
    exact huw.mul (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.isUnit_one_add_teichmuller_mul V a ha _)
  refine ⟨u₀ * a, z * WittVector.teichmuller p a + u * w, ?_, hunit, ?_⟩
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (V.le_one _)) ha
  · rw [map_mul]
    rw [hu']
    ring

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.TeichmullerExpansion

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

universe u w w'

section
variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {n nB l : ℕ} {S : Type w} [CommRing S] {SB : Type w'} [CommRing SB]
  {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB} {B : BaseLogLift p CB l C} {N : ℕ} {S₁ : Type w} [CommRing S₁]

theorem isAdicClosed_self {D : Type*} [CommRing D] (dd : Ideal D) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.IsAdicClosed dd dd :=
  le_antisymm (iInf_le_of_le 1 (by rw [pow_one, sup_idem])) (le_iInf fun _ => le_sup_left)

theorem exists_lift_eval₂Hom_of_span_le_ker (G : NaturalPolydiscAlgebra p B N S₁) {D : Type*} [CommRing D] (dd : Ideal D)
    (φ : MvPolynomial (Fin nB) S →+* D)
    (hφ : Ideal.span {(p : MvPolynomial (Fin nB) S), MvPolynomial.C C.monomial} ≤ RingHom.ker ((Ideal.Quotient.mk dd).comp φ)) :
    ∃ φ0 : S₁ →+* D ⧸ dd, ∀ y, φ0 (MvPolynomial.eval₂Hom G.ι₁ G.bv y) = Ideal.Quotient.mk dd (φ y) := by
  let e₁ : MvPolynomial (Fin nB) S →+* S₁ := MvPolynomial.eval₂Hom G.ι₁ G.bv
  let cc : Ideal (MvPolynomial (Fin nB) S) := Ideal.span {(p : MvPolynomial (Fin nB) S), MvPolynomial.C C.monomial}
  let cc₁ : Ideal S₁ := Ideal.span {(p : S₁), G.ι₁ C.monomial}
  have hle : cc ≤ cc₁.comap e₁ := by
    rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, Ideal.mem_comap, map_natCast]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · rw [SetLike.mem_coe, Ideal.mem_comap]
      simp only [e₁, MvPolynomial.eval₂Hom_C]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  let q : MvPolynomial (Fin nB) S ⧸ cc →+* S₁ ⧸ cc₁ := Ideal.quotientMap cc₁ e₁ hle
  have hinj : Function.Injective q := by
    refine Ideal.quotientMap_injective' fun y hy => ?_
    have := G.c3inj 1 y (by rw [pow_one]; exact hy)
    rwa [pow_one] at this
  have hsurj : Function.Surjective q := by
    intro z
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨y, hy⟩ := G.c3 1 z
    refine ⟨Ideal.Quotient.mk cc y, ?_⟩
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq, ← neg_sub]
    exact cc₁.neg_mem (by rw [pow_one] at hy; exact hy)
  let eq := RingEquiv.ofBijective q ⟨hinj, hsurj⟩
  let φb : MvPolynomial (Fin nB) S ⧸ cc →+* D ⧸ dd := Ideal.Quotient.lift cc ((Ideal.Quotient.mk dd).comp φ) fun y hy => hφ hy
  refine ⟨(φb.comp eq.symm.toRingHom).comp (Ideal.Quotient.mk cc₁), fun y => ?_⟩
  have h : eq.symm (Ideal.Quotient.mk cc₁ (e₁ y)) = Ideal.Quotient.mk cc y := by
    rw [RingEquiv.symm_apply_eq]
    show Ideal.Quotient.mk cc₁ (e₁ y) = q (Ideal.Quotient.mk cc y)
    rw [Ideal.quotientMap_mk]
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [h]
  exact Ideal.Quotient.lift_mk _ _ _

end

theorem hasPointLifts {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : PerfectCompleteValuation p O) {n nB l : ℕ} {S : Type w} [CommRing S] {SB : Type w'} [CommRing SB]
    (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (B : BaseLogLift p CB l C) (N : ℕ) (S₁ : Type w) [CommRing S₁]
    (G : NaturalPolydiscChart p B N S₁) : HasPointLifts V G := by
  intro _ hN j τ₀ β hj _ _
  obtain ⟨Wa, hWa⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftExists.exists_unit_map_monomial_pow_eq_teichmuller_mul V C 1 j τ₀ hj
  set a := (∏ i, τ₀ i ^ C.α i) ^ 1 with ha
  have hane : a ≠ 0 := fun h => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftExists.v_prod_pow_exponent_pow_ne_zero V C j τ₀ hj 1 (by rw [← ha, h, map_zero])
  have halt : V.v a < 1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftExists.v_prod_pow_exponent_pow_lt_one V C j τ₀ hj 1 le_rfl
  let dd : Ideal (WittVector p O) := Ideal.span {(p : WittVector p O), WittVector.teichmuller p a}
  have hfg : dd.FG := Submodule.fg_span (Set.toFinite _)
  have hcomp : IsAdicComplete dd (WittVector p O) := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FormallyEtaleAdicLift.isAdicComplete_span_p_teichmuller V (wittIsAdicComplete V) a hane halt
  have hpN : ∃ M : ℕ, (p : WittVector p O) ^ M ∈ dd := ⟨1, by rw [pow_one]; exact Ideal.subset_span (by simp)⟩
  have hcl := isAdicClosed_self dd
  have hxα : j C.monomial ∈ dd := by
    have e : j C.monomial = WittVector.teichmuller p a * (Wa : WittVector p O) := by
      rw [← hWa]; unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial; simp only [one_mul]
    rw [e]
    exact dd.mul_mem_right _ (Ideal.subset_span (by simp))
  let φ : MvPolynomial (Fin nB) S →+* WittVector p O :=
    MvPolynomial.eval₂Hom j (fun b => WittVector.teichmuller p (β b))
  have hφ : Ideal.span {(p : MvPolynomial (Fin nB) S), MvPolynomial.C C.monomial} ≤
      RingHom.ker ((Ideal.Quotient.mk dd).comp φ) := by
    rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, map_natCast, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (by simp)
    · rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      simp only [φ, MvPolynomial.eval₂Hom_C]
      exact hxα
  obtain ⟨φ0, hφ0⟩ := exists_lift_eval₂Hom_of_span_le_ker (C := C) G.toNaturalPolydiscAlgebra dd φ hφ
  have hφ0s : ∀ s, φ0 (G.ι₁ s) = Ideal.Quotient.mk dd (j s) := fun s => by
    have := hφ0 (MvPolynomial.C s)
    simpa [φ] using this
  have hφ0b : ∀ b, φ0 (G.bv b) = Ideal.Quotient.mk dd (WittVector.teichmuller p (β b)) := fun b => by
    have := hφ0 (MvPolynomial.X b)
    simpa [φ] using this
  let t₁ : Fin (n + nB) → S₁ := Fin.append (fun i => G.ι₁ (C.coord i)) G.bv
  let aa : Fin (n + nB) → WittVector p O := Fin.append (fun i => j (C.coord i)) (fun b => WittVector.teichmuller p (β b))
  have hpair : ∀ k, Ideal.Quotient.mk dd (aa k) = φ0 (t₁ k) := by
    intro k
    refine Fin.addCases (fun i => ?_) (fun b => ?_) k
    · simp only [aa, t₁, Fin.append_left]; exact (hφ0s _).symm
    · simp only [aa, t₁, Fin.append_right]; exact (hφ0b _).symm
  have hbij := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisExpansionLifting.formallyEtaleAdicLifting.{u, w} p hp.out S₁ (n + nB) t₁ G.fpair (WittVector p O) dd hfg hcomp hpN
    dd le_rfl hcl
  obtain ⟨J, hJ⟩ := hbij.2 ⟨(φ0, aa), hpair⟩
  have hJ1 : (Ideal.Quotient.mk dd).comp J = φ0 := congrArg (fun q => q.1.1) hJ
  have hJ2 : ∀ k, J (t₁ k) = aa k := fun k => congrArg (fun q => q.1.2 k) hJ
  have hJb : ∀ b, J (G.bv b) = WittVector.teichmuller p (β b) := fun b => by
    have := hJ2 (Fin.natAdd n b)
    simpa [aa, t₁, Fin.append_right] using this
  have hTc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FormalEtaleTarget p dd dd := ⟨hfg, hcomp, hpN, le_rfl, hcl⟩
  obtain ⟨η, -, huniq⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartLiftsUniquely n S C (WittVector p O) dd dd hTc (j.comp C.τ)
    ((Ideal.Quotient.mk dd).comp j) rfl
  have hJι : J.comp G.ι₁ = j := by
    have h1 : J.comp G.ι₁ = η := huniq _ ⟨?_, ?_⟩
    · have h2 : j = η := huniq _ ⟨rfl, rfl⟩
      rw [h1, h2]
    · apply MvPolynomial.ringHom_ext
      · intro r
        exact RingHom.congr_fun (RingHom.ext_int (((J.comp G.ι₁).comp C.τ).comp MvPolynomial.C)
          ((j.comp C.τ).comp MvPolynomial.C)) r
      · intro i
        have := hJ2 (Fin.castAdd nB i)
        simp only [aa, t₁, Fin.append_left] at this
        exact this
    · ext s
      simp only [RingHom.comp_apply]
      rw [← RingHom.comp_apply (Ideal.Quotient.mk dd) J, hJ1, hφ0s]
  have hJs : ∀ s, J (G.ι₁ s) = j s := fun s => RingHom.congr_fun hJι s
  obtain ⟨J', hJ'⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) n S C j).1
  obtain ⟨JB, hJB⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) nB SB CB (j.comp B.L.Φ)).1
  obtain ⟨⟨τB, hB, -⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.logLiftFormalExpansionFunctorial V nB SB n S CB C B.L j τ₀ J' JB hj hJ' hJB
  obtain ⟨W, hW⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftExists.exists_unit_map_monomial_pow_eq_teichmuller_mul V CB N (j.comp B.L.Φ) τB hB
  set c := (∏ i, τB i ^ CB.α i) ^ N with hc
  have hlt : V.v c < 1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftExists.v_prod_pow_exponent_pow_lt_one V CB _ τB hB N hN
  let I : Ideal (WittVector p O) := Ideal.span {WittVector.teichmuller p c}
  have hT : j (baseMonomialPow p B N) ∈ I := Ideal.mem_span_singleton.mpr ⟨(W : WittVector p O), hW⟩
  have hmemI : ∀ sB, J (G.ψ sB) - j (B.L.Φ sB) ∈ I := fun sB => by
    have hle : Ideal.span (Set.range fun i => G.ι₁ (baseMonomialPow p B N) * G.bv i) ≤ I.comap J := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, map_mul, hJs, hJb]
      exact I.mul_mem_right _ hT
    have h := hle (G.hψΦ sB)
    rw [Ideal.mem_comap, map_sub, hJs] at h
    exact h
  have hnear : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V CB (j.comp B.L.Φ) (J.comp G.ψ) := by
    refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isNear_of_sub_mem_span c hlt fun s => ?_
    refine Ideal.span_le.2 ?_ (hmemI s)
    rw [Set.singleton_subset_iff]
    exact Ideal.subset_span (by simp)
  have hmt : ∀ i, (J.comp G.ψ) (CB.coord i) = (j.comp B.L.Φ) (CB.coord i) + (j.comp B.L.Φ) (CB.logFactor i) *
      (j.comp B.L.Φ) (∏ l, CB.coord l ^ (N * CB.α l)) * WittVector.teichmuller p (β i) := fun i => by
    simp only [RingHom.comp_apply]
    rw [G.hψ i, map_add, map_mul, map_mul, hJs, hJs, hJs, hJb]
  have hlift : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB (J.comp G.ψ) τB := by
    refine ⟨fun i hi => ?_, hB.2.1, hB.2.2⟩
    obtain ⟨w, hw, he⟩ := hB.1 i hi
    refine ⟨w * (1 + WittVector.teichmuller p c * ((W : WittVector p O) * WittVector.teichmuller p (β i))),
      hw.mul (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.isUnit_one_add_teichmuller_mul V _ hlt _), ?_⟩
    rw [hmt i, hW]
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor
    rw [if_pos hi, he]
    ring
  have hD := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V nB SB CB (J.comp G.ψ) τB hlift
  obtain ⟨v₀, hv₀, hFF⟩ := G.exists_isUnit_baseMap_eq_mul
  have hD' : IsDistinguished V (J v₀ * J G.FFn) := by
    rw [← map_mul, ← hFF]
    exact hD
  have hFFn : IsDistinguished V (J G.FFn) := by
    have hu := hv₀.map J
    have h := TeichmullerExpansion.isDistinguished_mul_of_isUnit V (hu.unit⁻¹).isUnit hD'
    rwa [← mul_assoc, IsUnit.val_inv_mul, one_mul] at h
  exact ⟨J, hJι, hJb, hFFn, hnear, hmt⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
