import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedMoveUnitTwist
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPointExistenceHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormLaurent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointLaurentModel
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase boundaryTube IsBase)
universe u

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → k}

theorem seminorm_sum_monomial_eq_untiltNorm (hCy : UntiltFieldIsValued V) (Q : UntiltPoint V k K' t) {l : ℕ} (v : Fin l → K') (u : Fin l → O)
    (hv : ∀ i, IsTiltAt Q (v i) (u i)) {ι : Type*} (s : Finset ι) (y : ι → K') (x : ι → WittVector p O)
    (e : ι → Fin l → ℕ)
    (hy : ∀ d ∈ s, ∃ h : y d ∈ Q.R,
      Q.η ⟨_, h⟩ = algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ (x d))) :
    (∑ d ∈ s, y d * ∏ i, v i ^ e d i) ∈ Q.R ∧
    Q.seminorm (∑ d ∈ s, y d * ∏ i, v i ^ e d i) =
      (untiltNorm V Q.ξ (∑ d ∈ s, x d * ∏ i, WittVector.teichmuller p (u i) ^ e d i) : ℝ) := by
  classical
  have hvm : ∀ i, v i ∈ Q.R := fun i => (hv i).1
  have hym : ∀ d ∈ s, y d ∈ Q.R := fun d hd => (hy d hd).1
  let G : Q.R := ∑ d ∈ s.attach, (⟨y d.1, hym d.1 d.2⟩ : Q.R) * ∏ i, (⟨v i, hvm i⟩ : Q.R) ^ e d.1 i
  have hG : (G : K') = ∑ d ∈ s, y d * ∏ i, v i ^ e d i := by
    simp only [G]
    push_cast
    exact Finset.sum_attach s (fun d => y d * ∏ i, v i ^ e d i)
  have hηG : Q.η G = algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ)
      (Ideal.Quotient.mk _ (∑ d ∈ s, x d * ∏ i, WittVector.teichmuller p (u i) ^ e d i)) := by
    simp only [G, map_sum, map_mul, map_prod, map_pow]
    refine Eq.trans ?_ (Finset.sum_attach s _)
    refine Finset.sum_congr rfl fun d _ => ?_
    obtain ⟨h1, h2⟩ := hy d.1 d.2
    have h2' : Q.η ⟨y d.1, hym d.1 d.2⟩ =
        algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ (x d.1)) := h2
    rw [h2']
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    obtain ⟨h3, h4⟩ := hv i
    have h4' : Q.η ⟨v i, hvm i⟩ = algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ)
        (Ideal.Quotient.mk _ (WittVector.teichmuller p (u i))) := h4
    rw [h4']
  obtain ⟨h1, -, -, -, -, h6, -⟩ := hCy Q.ξ Q.dist
  refine ⟨hG ▸ G.2, ?_⟩
  rw [← hG]
  have : Q.seminorm (G : K') = (untiltFieldNorm V Q.ξ (Q.η G) : ℝ) := by
    simp only [UntiltPoint.seminorm, dif_pos G.2]
  rw [this, hηG, h6, h1]
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem sum_teichmuller_monomial_shift_eq {l : ℕ} (s : Finset (Fin l → ℤ)) (M : Fin l → ℕ) (hM : ∀ d ∈ s, ∀ i, 0 ≤ d i + (M i : ℤ))
    (x : (Fin l → ℤ) → WittVector p O) (w : Fin l → O) (γ : Fin l → Oˣ) :
    let e : (Fin l → ℤ) → Fin l → ℕ := fun d i => (d i + (M i : ℤ)).toNat
    let E : (Fin l → ℤ) → (Fin l →₀ ℤ) := fun d => Finsupp.equivFunOnFinite.symm (fun i => d i + (M i : ℤ))
    ∀ hE : Function.Injective E,
    ∑ d ∈ s, x d * ∏ i, WittVector.teichmuller p (w i * (γ i : O)) ^ e d i =
      ∑ J ∈ s.map ⟨E, hE⟩, (fun J => x (Function.invFun E J) * ∏ i, WittVector.teichmuller p (w i) ^
        e (Function.invFun E J) i) J * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent.teichmullerMonomial γ J := by
  intro e E hE
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Function.Embedding.coeFn_mk, Function.leftInverse_invFun hE d]
  have huJ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent.teichmullerMonomial γ (E d) = ∏ i, WittVector.teichmuller p (γ i : O) ^ e d i := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent.teichmullerMonomial
    rw [Units.coe_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 : (E d) i = ((e d i : ℕ) : ℤ) := by
      simp only [E, e, Finsupp.coe_equivFunOnFinite_symm]
      exact (Int.toNat_of_nonneg (hM d hd i)).symm
    rw [h1, zpow_natCast, Units.val_pow_eq_pow_val, Units.coe_map]
  rw [huJ, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_mul, mul_pow]
end

variable (k : Type u) [CommRing k]

structure LaurentHypotheses [IsLocalRing k] : Prop where
  base : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k
  ptf : ValuativePointProperties k
  refl : OpenMoveRefl k
  xeq : SpaceEquivariant k
  breg : ExistsBaseSubringRegularOnClosedMoves k
  twist : ExistsUnitTwistOfClosedMove k

variable {k}

theorem gaussPointLaurentMonomialLe_of_laurentHypotheses [IsLocalRing k] (H : LaurentHypotheses k) : GaussPointOnModel.GaussPointLaurentMonomialLe k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mB sB tB φB hBlowupModel hac hCy F₀ N l X' hb hbig P hP g hg s h d hd
  classical
  let M : Fin l → ℕ := fun i => s.sup fun d' => (-(d' i)).toNat
  have hM : ∀ d' ∈ s, ∀ i, 0 ≤ d' i + (M i : ℤ) := fun d' hd' i => by
    have h1 : (-(d' i)).toNat ≤ M i := Finset.le_sup (f := fun d' : Fin l → ℤ => (-(d' i)).toNat) hd'
    have h2 : -(d' i) ≤ ((-(d' i)).toNat : ℤ) := Int.self_le_toNat _
    omega
  let e : (Fin l → ℤ) → Fin l → ℕ := fun d' i => (d' i + (M i : ℤ)).toNat
  have he : ∀ d' ∈ s, ∀ i, ((e d' i : ℕ) : ℤ) = d' i + M i := fun d' hd' i =>
    Int.toNat_of_nonneg (hM d' hd' i)
  obtain ⟨R₀, hfrac, hreg⟩ := H.breg K K' p O V κ red eB mB sB tB φB hBlowupModel hac hCy F₀ N l X' hb hbig P hP
  choose a ha bd hbd hbd0 hab using hfrac
  let b : K := ∏ d' ∈ s, bd (h d')
  let y : (Fin l → ℤ) → K := fun d' => b * h d'
  have hyR : ∀ d' ∈ s, y d' ∈ R₀ := fun d' hd' => by
    have e1 : y d' = a (h d') * ∏ d'' ∈ s.erase d', bd (h d'') := by
      have hh' : h d' * bd (h d') = a (h d') := (eq_div_iff (hbd0 _)).1 (hab (h d'))
      simp only [y, b]
      rw [← Finset.mul_prod_erase s (fun d'' => bd (h d'')) hd', ← hh']
      ring
    rw [e1]
    exact R₀.mul_mem (ha _) (R₀.prod_mem fun d'' _ => hbd _)
  have hb0 : b ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => hbd0 _
  have hv0 : ∀ i, X'.v i ≠ 0 := fun i => X'.indep.ne_zero i
  let T : (Fin l → ℤ) → K' := fun d' => algebraMap K K' (y d') * ∏ i, X'.v i ^ e d' i
  let G : K' := ∑ d' ∈ s, T d'
  have memR : ∀ Q, IsMove (some N) X' P Q false → ∀ R ∈ X'.F.X, IsCenter Q R → G ∈ R ∧ T d ∈ R := by
    intro Q hQ R hR hc
    have hT : ∀ d' ∈ s, T d' ∈ R := fun d' hd' =>
      R.mul_mem (hreg _ (hyR d' hd') Q hQ R hR hc) (R.prod_mem fun i _ => R.pow_mem (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentSeminorm.var_mem_of_mem_space H.base X' hR i) _)
    exact ⟨R.sum_mem hT, hT d hd⟩
  let c : K' := algebraMap K K' b * ∏ i, X'.v i ^ M i
  have hc0 : c ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hb0)
    (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hv0 i))
  have hTc : ∀ d' ∈ s, T d' = c * (algebraMap K K' (h d') * ∏ i, X'.v i ^ d' i) := fun d' hd' => by
    have hp' : ∏ i, X'.v i ^ e d' i = (∏ i, X'.v i ^ M i) * ∏ i, X'.v i ^ d' i := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← zpow_natCast, he d' hd' i, zpow_add₀ (hv0 i), zpow_natCast, mul_comm]
    simp only [T, c, y]
    rw [hp', map_mul]
    ring
  have hgR : ∀ x, x ∈ g.R := fun x => by rw [hg.1]; trivial
  have key : g.v (T d) ≤ g.v G := by
    have hMoveSelf : IsMove (some N) X' P P true := H.refl K K' p O V κ red eB mB sB tB φB hBlowupModel hac hCy F₀ N l X' hb hbig P hP
    have hE := H.xeq K K' p O V κ red eB mB sB tB φB hBlowupModel hac hCy F₀ N l X' hb hbig
    obtain ⟨R₀', hR₀', hc₀⟩ := hP.2.2.1
    rw [hg.2 P (isMove_closed_of_isMove_open hMoveSelf) R₀' hR₀' hc₀ (T d) (memR P (isMove_closed_of_isMove_open hMoveSelf) R₀' hR₀' hc₀).2]
    unfold supOpenMoves
    refine csSup_le ⟨_, P, hMoveSelf, rfl⟩ ?_
    rintro t ⟨Q₁, hQ₁, rfl⟩
    have hQ₁c := isMove_closed_of_isMove_open hQ₁
    have htilt : ∀ i, ∃ w : O, IsTiltAt Q₁ (X'.v i) w := fun i => by
      obtain ⟨vb, c', -, h2, -⟩ := hQ₁c.2.2.2 i
      exact ⟨_, h2⟩
    choose w hw using htilt
    obtain ⟨R₁, hR₁, hc₁⟩ := hQ₁c.2.1.2.2.1
    obtain ⟨_, _, _, _, _, _, h7⟩ := hCy Q₁.ξ Q₁.dist
    have hrep : ∀ d', ∃ x : WittVector p O, d' ∈ s → ∃ hh : algebraMap K K' (y d') ∈ Q₁.R,
        Q₁.η ⟨_, hh⟩ = algebraMap (UntiltRing V Q₁.ξ) (UntiltField V Q₁.ξ) (Ideal.Quotient.mk _ x) := fun d' => by
      by_cases hd' : d' ∈ s
      · have hm := hreg _ (hyR d' hd') Q₁ hQ₁c R₁ hR₁ hc₁
        have hle := (hc₁.2 _ hm).1
        have hmQ : algebraMap K K' (y d') ∈ Q₁.R := hc₁.1 hm
        have hv : Q₁.seminorm (algebraMap K K' (y d')) = (untiltFieldNorm V Q₁.ξ (Q₁.η ⟨_, hmQ⟩) : ℝ) := by
          simp [UntiltPoint.seminorm, hmQ]
        rw [hv] at hle
        obtain ⟨z, hz⟩ := (h7 (Q₁.η ⟨_, hmQ⟩)).1 (by exact_mod_cast hle)
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
        exact ⟨x, fun _ => ⟨hmQ, hz.symm⟩⟩
      · exact ⟨0, fun h' => absurd h' hd'⟩
    choose x hx using hrep
    let E : (Fin l → ℤ) → (Fin l →₀ ℤ) := fun d' => Finsupp.equivFunOnFinite.symm (fun i => d' i + (M i : ℤ))
    have hEi : Function.Injective E := fun d₁ d₂ h12 => by
      funext i
      have := congrArg (fun J : Fin l →₀ ℤ => J i) h12
      simp only [E, Finsupp.coe_equivFunOnFinite_symm] at this
      omega
    obtain ⟨γ, hγ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent.exists_untiltNorm_sum_mul_teichmullerMonomial_eq (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) Q₁.dist (s.map ⟨E, hEi⟩)
      (fun J => x (Function.invFun E J) * ∏ i, WittVector.teichmuller p (w i) ^ e (Function.invFun E J) i)
    obtain ⟨Q', hQ', hw', hξ, hK⟩ := H.twist K K' p O V κ red eB mB sB tB φB hBlowupModel hac hCy F₀ N l X' hb hbig P hP Q₁ hQ₁c w γ hw
    have hG' := seminorm_sum_monomial_eq_untiltNorm hCy Q' X'.v (fun i => w i * γ i) hw' s (fun d' => algebraMap K K' (y d')) x e
      (fun d' hd' => by
        obtain ⟨hh, hh2⟩ := hx d' hd'
        exact hK (y d') (x d') hh hh2)
    have hT1 := seminorm_sum_monomial_eq_untiltNorm hCy Q₁ X'.v w hw {d} (fun d' => algebraMap K K' (y d')) x e
      (fun d' hd' => by rw [Finset.mem_singleton] at hd'; subst hd'; exact hx d' hd)
    simp only [Finset.sum_singleton] at hT1
    have hsh := sum_teichmuller_monomial_shift_eq s M hM x w γ hEi
    have h1 : Q₁.seminorm (T d) ≤ Q'.seminorm G := by
      change Q₁.seminorm (algebraMap K K' (y d) * ∏ i, X'.v i ^ e d i) ≤
        Q'.seminorm (∑ d' ∈ s, algebraMap K K' (y d') * ∏ i, X'.v i ^ e d' i)
      rw [hT1.2, hG'.2, hξ, hsh, hγ]
      have hmem : E d ∈ s.map ⟨E, hEi⟩ := Finset.mem_map_of_mem _ hd
      have := Finset.le_sup (f := fun J => untiltNorm V Q₁.ξ (x (Function.invFun E J) *
        ∏ i, WittVector.teichmuller p (w i) ^ e (Function.invFun E J) i)) hmem
      simp only [Function.leftInverse_invFun hEi d] at this
      exact_mod_cast this
    obtain ⟨R', hR', hc'⟩ := hQ'.2.1.2.2.1
    have hGR' := (memR Q' hQ' R' hR' hc').1
    refine h1.trans ?_
    rw [hg.2 Q' hQ' R' hR' hc' G hGR']
    unfold supOpenMoves
    refine le_csSup ⟨1, ?_⟩ ⟨Q', H.refl K K' p O V κ red eB mB sB tB φB hBlowupModel hac hCy F₀ N l X' hb hbig Q' hQ'.2.1, rfl⟩
    rintro t ⟨Q'', hQ'', rfl⟩
    exact ((GaussPointExistence.isCenter_of_openMove (fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k t) H.ptf hCy hE hQ'.2.1 hR' hc' hQ'').2 G hGR').1
  have hGc : G = c * ∑ d' ∈ s, algebraMap K K' (h d') * ∏ i, X'.v i ^ d' i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl hTc
  rw [hGc, hTc d hd, g.mul c (hgR _) _ (hgR _), g.mul c (hgR _) _ (hgR _)] at key
  exact le_of_mul_le_mul_left key (lt_of_le_of_ne (g.nonneg c) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence.toFun_ne_zero_of_point_eq_top hg.1 hc0).symm)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointLaurentModel
